import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17aeee2a4)) (leaf 0x1ea2d452835)) (.fork (leaf 0xee17c2c857) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61bc3582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x107145) (leaf 0x1e634c59873)) (.fork (leaf 0x15629c51883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xc21742d855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x6704e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xb215c2a819) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10d1c7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2444688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x188f0a2ac)) (leaf 0x1722d454839)) (.fork (leaf 0xee17c2b817) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x13a2644a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x108159) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc33857) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b45588d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xee19c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0x131832))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x181efc2a8)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe15c29817) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13a2544681d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba354698c5)) (.fork (leaf 0x20220438841) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5582f) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x110a1f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31843) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c457831) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc217c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15623445883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf617c2d81b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da374668cb)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762dc598a3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e6f52a6)) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215c23817) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a631c61883)) (.fork (leaf 0xba16c2a81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x17a2844e88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e636c698c3)) (.fork (leaf 0x2022043f841) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21842c857) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846f8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762b45582b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232463889)) (.fork (leaf 0x1021842e859) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457891) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18c7112ae)) (leaf 0x10e1b9)) (.fork (leaf 0x1ae15c23817) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10e1c5)) (.fork (leaf 0xc217c2d857) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3943a86d0ce19832c4504a)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c48821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba15426845)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 101 [102, 103, 109, 117, 69, 37] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x185703604)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ae15c29847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a625c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f1a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1aa34c4a855)) (.fork (leaf 0x18622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233c66851)) (.fork (leaf 0x108175) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23646a899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2bf)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be35c69857)) (.fork (leaf 0x19626c45883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b616c2981b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2744d895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x1da2b45282d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc3686b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1538f6)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae17c2c857) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19631461883)) (.fork (leaf 0xba16c2a84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2844e895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x7506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232463889)) (.fork (leaf 0x1021842f85d) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1578fe)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61742d853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1762744d81b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023e478881)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xce18c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x184f022aa)) (leaf 0x1722dc5a839)) (.fork (leaf 0xee15c29847) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334628c3)) (.fork (leaf 0xc21742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1aa34c62895)) (.fork (leaf 0x12622c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344678cd)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1622b4558a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d236464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bb)) (leaf 0x1762cc5589b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c436851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf616c2981b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744d895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0x12b826))) (.fork (.fork (leaf 0xde14427847) (leaf 0x87)) (.fork (leaf 0x17a2b45288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3346588d)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4780f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1548f8)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x17a2844e81d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235469895)) (.fork (leaf 0x2022043c841) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc558a7) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2b3)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae324638c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b235c69857)) (.fork (leaf 0x11e23445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf617c2d853) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce19c23827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844e899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be36c6985b)) (.fork (leaf 0x13e23c4580f) (leaf 0x106605408))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c27847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1568fc)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ae15c29817) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1121ed)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1622b41882d)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xb215c2a849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128820))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce33c63847)) (.fork (leaf 0xbe15c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1da2f45682d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a23346284d)) (.fork (leaf 0xf61b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11018f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec59893) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x153876)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe1642b817) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3446688d)) (.fork (leaf 0xf61ac3182b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x109145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742d81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2844e895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43d875) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x112a23)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19231c62889)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4781f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15787e)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10e1dd)) (.fork (leaf 0x16a2744a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de37c688cf)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca33462845)) (.fork (leaf 0xfa1742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214427849) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf617c2e85b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f470881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646a859)) (.fork (leaf 0x15e27c4888f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ae17c2b853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16625449883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1da1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742a84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2744a81d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba35469855)) (.fork (leaf 0x20220430841) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d88b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10f1ab) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d234464889)) (.fork (leaf 0xd619c31823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2b9)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be3646b857)) (.fork (leaf 0x19623445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15e27c4780f) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x154878)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16228448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a632c61883)) (.fork (leaf 0xba16c2681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1422744681d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043e841) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1021842c851) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0x130830))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c457831) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18ff1862e)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19e324638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1922a444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61742d81b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea394628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233448851)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c470881)) (.fork (leaf 0x1622b45282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x10d1cb)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844e899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15687c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a626c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1111a5) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa334648c5)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0x14624c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1b21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x10e1ed)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646a859)) (.fork (leaf 0x10e18d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c456831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae34c63857)) (.fork (leaf 0x1962ac45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5702e)) (.fork (leaf 0x1da2f45688d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da344668c5)) (.fork (leaf 0xf61b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0x10d18f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec598a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17def42a6)) (leaf 0x1722dc53837)) (.fork (leaf 0xee1642b847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0xfa1742d855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232463889)) (.fork (leaf 0x1021842f821) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18bf102ae)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x10815d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234466851)) (.fork (leaf 0xee19c2b837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce19c31847) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x20230440841)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1857032aa)) (leaf 0x1722dc54839)) (.fork (leaf 0xae14c23817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625c49883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10616d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa34c62855)) (.fork (leaf 0x14622c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c66891)) (.fork (leaf 0x103175) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023f4768bd)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10a163) (leaf 0xd259d338))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c456831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bd)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee3646b857)) (.fork (leaf 0x19623c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x4f01e)) (.fork (leaf 0x17a2b45282d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3346584d)) (.fork (leaf 0x107169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1816fb2a8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae1642b817) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a88d) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235469855)) (.fork (leaf 0x20220438861) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b5)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce324638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x13623445883) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62d459893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1887092ac)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe15c23817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be344678c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1762744d88b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e3346584b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0x15e2444788b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1101b1) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf21642b855) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c63857)) (.fork (leaf 0x13a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2744d81d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61bc35863) (leaf 0x12589a))) (.fork (.fork (leaf 0x105145) (leaf 0x1e638c698b3)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54e0a98b7882b7194430f415982b605643bf4361831e0b7c46c888f12290d7e5bd852b05f10d6e5bf89111882243a0dcd00b037240320a9c15102a61dfa1abc7fd0ff6062a19dcb2d15020cac5c98ac90fa62bda196c98706590ce65bf89551592244a199c8530caa1a7a197ca070649052e0a58780865b26140c541f383e62dea195c95312aa2e4a14cce1f05323882194cb81128a31044a1432790a60c32192ca1f17060c8e1e0847e864330845bf870b0316236444a8910863f26240c5431d8fea2e1a18dc1b90aed087e10f8b86863315245c3430d940e198c34f430786720ccc0c4430396f605ec292821085b70d1416d4301832a1fb4384870485ff05bc14342fd888210f40c642fb95d60be60f68b7a85df00245728b3516bd0bae5c38b15165a0b92174c81b05bd0b9e4a38c3d12950b965858b8685c7296452d818a85bf255c4a8818e85bb2ce45c342db867a062216cc1270252063216bcbe310050b564a48b8085a30f341e58188858b0e5c1ce818c858740ac81d4215842a3a0215ec2151cfd0ae610a8e7c856f085473d42b3842a39e20e8c1d11b210aa60e88d8e853707446c6429783a2362a14ac1d11b1107660ec8d8284f307646bf427783b235f2139c1d91af509c60ec8d7883b7076c6af426783b63572131c1db1ab509860ed8d5884bf076c6ab425b8016353a12cc1e519f1095e0f28cf684ab079467a424383ca33ca120c1d719a507760ee8cc2847b077466041df83be32d20f3c1df1965074e65281e703a6325a118c1e71925087e59c88bb152d087605684bd0231086e1eb818884333a6474d8217917a0c645c042159cea000473b421183d22dea015c1190056047a107cb7f06d2010c1b841e19996333404dc09b1705076e6a981951aa907666ba8d7702fb05f45bd41d59ac22f3c6b141d19b0a06bc6c341cf8cca2df20e6cd3f1a7a2f24689410b81f634a2005c00b1a7234a40de800b03c6079469c810b19d233e4685800b03ca075c69c810b1a76347c6908d131a0e33dc1078ce4837b33f45e38cfe821734a466d8bbd19b9002e108810b03ca33ec0f18ced03c233640ee8cc9039e07340e881d503b206f40059039206e3162005c00b18cd06f60de8c7483b3076463f41d583aa32320e8c1d1193907360e68cac839f076c65d410b83ca078c0eb81dd03be343c6888cfd19fe33e46748ceb19b633546618cb5042a074c0e78c95192e3244642810b190508566528c9f020508460f281e303ae348c6928d130412342c67c8ceb041f334c6658bb5199908266898cfd178a33fa0f3c1e71902064464141e7839e32120f2ccef035a33c20f1c1d703c2335a0ebc1e303ca075c0e981cf194e32a46508c95192e32446428107190507960ef8cb683c7077466241e183c2077c0ed8cb883c3077466341df995e000c65841dd997a064c65f41db839a075c65541cd83a2073464d41d183aa074464541d583b2075463e41d983b2076c81b903518ad076e0058c6483b306f463941d7839a074c64c41cd83a2073464441d183aa074463d41d583aa075c81a903318a9075e0058c6283ab06f463841d3839a073c64341cd83a2073463c41d183a2074c819903118a5074e0058c6083a306f463741cf839a31dc0e781d1205e40b462741d1801631720e7c1bd18d507360e681cf206240bc62841cf8016317a0e6cc6d037b2dcc634400b96de316a004c009180e002a0ddc009180a002a0dcc0091806002a0dbc0091802002a0d8c00917fa002a003c00917ce002a002c0051746001a0d7c0051742001a0d6c005173e001a001c005173a001a000c0011736000a0cac0011732000a0c9c001172e000a0c8c001172a000a0c7cb7516e22e3a0c6cb7316de2e320c5cb7116ea2e2a0c4cb6f16e62e220c3cb5d001506165a5800a83072d240054181919e001a0bfc887000505b643f800a82d721f4005415f8e76001a0adc739000d056639b800682af1ccc00341558e62001a0a9c72f000d05463968006829f1c04001414d8dfa000a0a5c6fb000505263278006828f192c00341458c8e001a0a1c615000505063058006827f182400341378c06001a08bc5ff000d044e2dd8002822316d4001410d8b62000a085c5af0005041e2d68002820b001c2d5800481fb001c2d4800481e7001c2d3800481e3001c2d1800481df000c2cf800081db000c2ce800081d7000c2cc800081d3000c2cb800081cf000c2ca800081cb161400440e18a72002206fc5370011036e196800481af0ca400240c3864e0012060c325000902fe1918004817b0c8400240bb863e001205cc2e3000102de16f8008816b064c00240b3831a0012058c18b000902660c48004810f061c0024083830a0012040c183000901fe0ac800080fb055c000407b82a6000203cc0c3000901de060800480eb02fc0024073817a0012038c0b9000901be05b800480db02d4002406b81660012034c0b10009019e040800480cb01fc002405380fa0012021c07b000900ee03c8004805f01dc002402d80ea0012015c071000900a60148000804f009c0004025804a0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12ee5838b86896b2c2c5c344af96062e1a256c83f16f9125e5868b8684c72c245c34255960a2e1a0efc1930c3d06f641d8b7c809720dc5be4049809601245bf85d716f1033613180cd1a8e073469e8d3f1a921b746948d2d1a2e077c67e81cf19fd033624b82551a5206f424b80cd03be346468082430896078411e81e708da08c46478ba9192106f66898d17037a077a066ccfd019a33fa254cb7d10a600a20e0c1c116f10d461a483510311129e06a80d3031112965bd81a702ea08421bbc5d106ed128e5bd816f03ee07ca250c2cd00b604621c6cb8107120e3418580650319127e5c28bf50a0911b62368ca284ab0954698445f88be400224cc45f1ffd125e12a8d3283c30784667444b8896337a24acb7f008a019c1b54493815a0b3413e449192262dfa1cfceef073e3bc20f6c193079a07b2247ce1f102a3882246c02b0319120e5bf836901860daa23cc005031911c672d81e51cb1116e7168e2f1c3e38847098be51c150ebe77789591de10e3e425883885a714b45758b8083e307c45bd425b83ca2dec29880610421095e05682418ace09f2104c28b050907961698b7a83c7059c07241db88b62e0a0ecc38f1701075e0c885bc82cf059c38a8b7883ab04745dd812283a310fc21d8b9081ef3bbc1d78ef08017075423881d103b207746b981db04ae090400581d703c607946a78d3d1aa233f410480f719fe34fc33a8ccc81ef334c675825b19fa34f466d80f684b733e46728cf71a1a347c0858d3484830904683825b039a346a12bc25b039a095c68f8d3700163542238c1a51b3d07566da8db308e236840ea8da288e307746b782790552099e0d28d9c83bb099c23882551a6e077412b8d2088e3353412a8d311a52352c69f8bcb1a7909560ee8d1d1a3608240efc1d31a0507760e982411a11074e12a847108f207740ef846d03a511e60f08cd088e3112c670446d993e018c650446b9cce001c73444679d4e001475444659d6a119475a83431d6d11965bf84651d6a0d3c75b44659702237c75b44639eee13047ba446188c23f545688fd288c32dfc2308fd315a63f52230cb791fa6144c7ea445f9ffa10147fd445da03606ec80e4259a046002481242578482343412c844b03c633a2120c25708ba0784120445d889633920d2cd93034a364c5be87491b2906965bc8d95034a2e12228c0951705113e5bd81fb00aa0be2225ccdb015e3372224cd3d1a7e1bd4222c6ef031d07b6047808483d32e0c1e182f307f9020e5bd81e9010607b221cc18f035a0632215cb7f140e2dfc2e888e11221109631488028847194c2e285bc877b0ef44ac8b7e8843107c40e832a883f207c41182de883b0efc1da818c88372dfc02283bf06d5106604383d3814a063210dc3d30435105e21680bf0865104e3c18b7888231d245be4405964215345c343ef8dae063a1f6c221044606221efc857057e2de21edc5070a162e42128cbb704a10e1e5bc819d06f72de40b281f7038d0d96146816504a50d86111808486770a34110816104a5018e0318b7a866714242868b90864b25944b5818e863f0a34142408784fa0a0c04382a3851e06320c2c6f10de62e4a0aacaab154e2a94554818f0dd61bb45c941439f722ab47dd40e5849a2ecc1284043944e28dc5c940399c3e0a8c710403796f62e041c0852b06be0e240f480bd006b020c0c6403393160c7a014cb7d0e8a1fec41c402380462e1c2bf8b84804f23840c54025a00615a48024023970a02b45bd8411096e00d45bc803716fe00cc021803b0072000c00c80270052008c012819107022df4429865507b60f7c17d836115922b540728b7f15aa2b2446c8a59116e050c503832482870ddc1f6815507dd03961ab883d10720dec43388750eae1d743a281f305f2104c0c5817d01ca147419983770c42050c36d86b10d5e0fb45c9840506760ca42bf8185031d0d865bf8b7916f60e045be885307b60bec1ef865506ca2de44298b7f14b222dc1c383610daa0ddc503832486cb0d5c41e883906f61d140f9818b02fa104c199837706b6188435886af06ca063c5c1832902b20f0410b88bb085a15a45268a9e8827281c1924411804a008c01784b702422ee408e43e98a460fa20aac155152d102e5be886b0fea20f2204c85310710bee5bd82fb0a5e101e5e881ee880b22c41b18aaf15662e4a1b0c36116fd100e1968b0288030b7c48943ff871a2e021f8cdd11bcd0a4e70f82931c410fbe5bf86d507da063c16f88b1122e060455043ed8db21b6c1bc43eb947227d21f4c31707290f9e5bd81f317a60be20a7ca9b187a2a7a0a5c14f02950f963a283e38e161c121f0cfe7036e3fa21efcb7b07be2f440f7852b17090f7e1af8b8487bb3d042218f4287b72dec0bd81ef0a4a2e121eac85316f90f265dc811c87233c4c794438b9f0206c47c14375a00e0dd20c2ca791612061439e438782b2054c54e415582aa2a8219dc3770db61b641b6833a87072df4331883c87032e04295838c837306e480843758372403a19dc33b06e90dfe5538aa517250dee43b8b7c86f32cd45968b9286ef214c32a86a086eb214c32a836d0d42051436c86db031e2e4c4588b2d15662a821b6cb3510ea2d7a19dc36d17260cec55a8a9e86db0d8c54b8ab5166a2e4a0abcb790f06055c3c0415982b22de21b2c8b103020d8e54c8c4d1539)) (q (ReplayFast.packedGroup 6 0xd1c0c445db80aa07aa2ecce8311463a122ebcc0d09dd0b86170818a8b973ce47a745c39d060bdc74245bf913a12fa0edc1db0319130e6ff8e12827f130c09f84f28b7b173436b86a48b772dfc2e88acf098516e631d81de8b6f159c0bd84928b3b23f44828a7684d716542ce426584ca09ac10842f785ee2e0a2dac9fb14160dfa27cc2d30a5613e22d9c899018d16c60a084c88b5f2dfc287804706d116b61408bd1050516ae16781f08097012c61584f68b53171c0eb43df87be13da2d3c28d02de162a2d2c20f05f9168e0d0818887af1d1c3a2818a819f17240eb408b87ae033c04545a1851e0294140459f8e8a0db22ceca7714ea2274388818e830329d40c08a6e8b37293c528818a8b33225427d42078ac615a425742018402081c17e459783120fb40ae459595522aac0c74593833a2de420884088b23079427b458f96f207ec02281c28b1b2edc1fd458b850a2efc143440796f6101c17c45898a96101412a42cf858e0b3c5c8458785e60bb22c2c867108a13da2c1c1f703f60bf22c0c19f009506fe0df8bd703810c7e0fb81fb0319022e055808b063d15de15f840a8aeb00f40d484d686a70d4c1aa81888ae7295452b818a8ae3295445a84fa8adf15bc24e8b828adf28245bf456d9e9e3d441ee8f351e2e3c8228acf1d1e6d144e78e8f308a1b3bd4785447184323b7a236cec91dbd11ae7648ee488cb11ac23244679c4a38e2230ce251c7d117e14a8e0e88bb37ec707444b9bf63852138c2711bcd06960d28dc28873369c6e14423834a36f2159cda71b7909ce11e84711ded08f610c84671dc1086610c823d04e60acc745421984323b2a11ec423047a1454728442387ca144c71d43e5871e1434713438f852a11b47084295852a11846fe429584e211746f4427184e20a546e94271834a09c46df41a584be06946d4430796fa06740d5838f16f100c6007800d03220174183803084f30efc4ad8963076a10e20adc9870c46064c3f7863b02b506560ca8a570ff60f920e9c1d304f1079e0e98d2d03ce112c6a2425f83a6097c2118d2e87c30f8422f45178a2e117a2b5cfb71f8915667da8fc48aaf3edc7e145559f6a3f0a2a9cf971f5115367cb8fa68a933d9415c45439e7e3d522a0cf3d1ea914ee79f8f528a733cf47a945379e263caa29aceeb1e0114ce7768f008a5f3bb4781452d85363b5210ace450429149e72382148a433874718451f9c3a38ca28dcdf31c0d002e0058dde8553002c6ee42799a5a097a0e9c27903a6341213ccd011a310966809825884cf404c80b40cd819a371a118c0cd1b89002e066800b1b9107761188daa819b146c13382a904f203340ee8d708a3708c46d84519846236b212cd01504b106e680481b888bf3fdc22f44999fe612621f0cfd107c1145e7e783e0857b3f3415e44639f960af215ccf7305710ade7b882b687173dbc1c584631ef50e2e1c58f8688e33b74233c2191d8d0a6e74a829a852f3a4414b42779d1a09da232ce8904e50866159846508ce3a1c10c8e9c88cf119c755446588ca3ae210ace570429098672a82608487394c121446b9c9e08f2159c515056611ac72684711cb911ae2358e6a8a2b38dc289ce230a1b3834236cdf908c3379422ecdcf052b36ec138c1a51b49097e6a181e6834b112c0d2829504e235946a0825e834b06946cb444b9a56108e6808d1483c332440f042c3991e078212cc2c304b21174810425984b240a2161c2c30846117480f442384b2409a1f0c3e11fca11847ed43e187c23fba15ec2bd1fc611847ec42bd87c23fb215cc2b908c63dfa15cc38b1f150ade15b84631ef90ade1c58f8885370a6c15b82191d490ade2338eb2853711947604297852e0a6c10c8ea28537119c758429788ca3afa13bc277052e0864750429788ce3aba13bc4651d7909ce139827704323a7a13bc4671d5909ce2328eba842b085413984711cc909ce2358e7284c30af413084711cc509862358e7084870ae412184711cc1090e2358e6e847b0adc11e84711cbd08f62358e6c846308c414d80cd1ad609da118c1a51b35079e0f3829704e609846b341e7834a36620f0c2430896078411e81e7046211b21b2cfdd05a63f7a1b0c193014e0d820aec195034e05d40ae40c78002239445b888c810b064c06380a701090946146816504a20d921f1c19108450db60ca83e2863f064c1b0418582de0c7a0aacaa5154e06140aa400980120db2282c43317de10d20e2c437177610c20e1cb7903862f340e2414b82962de21e4c3c90241140e41d8b7c818b06b406245018f122de21fac3f5170513ee000888c89f3250c5c044f7907a2df227ac83916f90bbe51b82ee85db00041764003800618420d8c1b1149513ce48c8b7e89df245c5bf42e785ce2e02276c94d170113964a28b8089bf06540ae43f387e62e0a1fbc3f717050fe61fc8b8287fb0ff45c143fb87f62e0a26ec19301090da61b48b7e89af064401841ef83de2dea1b3c36716fd0cc60028330832f06bc0cb41b7836e14ea0f5c1eb16f507260e48b7889ab070c5bc41bf837e2de2267c1c516f1071e0e38b78899b14145c242e1832a1c12003c00705c10dc61b88b7e86df0dbc5bf436b86d62dfa265c78516f113263bf8b78898f243c5bf44c58f022de2261c91116fd06ee0dd8b58897f24545bf439387262e021c4c3891701) (q (ReplayFast.packedGroup 6 0x36e46e046cd9e0e0f6478246cb8cbe16a2170c57305c11b265368c4914dd14f620283f889bf101429e84b489a7088426984de8497025c15d824b17c20922184c30905d919ae5388c3914e9199e333866b031501e65c0806109720e2203ac1fd03f22e42036c07500f201b406242bd896e00aa105cfbd0579080e101820b05f914865c183fb176e0ff228fc5210a3e387c7108e1717ca382a316cb1f14dd051635081450d3d170e008801504360c44259842c8b57073c27a4553970607445c8854f07ed15365bd843f0876160c2d5448d843612dc20b848c85730ae42a9427785721532121c24304ed08c61188dd8819b03346ed45538c5a154a1c5c62d1f490a6e1c58f471ebd0a5e14b85c305363b5a318c2971da518be14b8ed087170e2c31742b79ec60ada15fc2bf10c22de203dc07d00f514060d385008b67293c2d945858b0a2df22b8c9850ae115d61a285748bdf0d242f7433d867a134431841af92b610744b181ae8cc32624330461b8c362dea025c04b16f910e61b284388be70f042f946c79672125a362cb3d04c51b0e26884d303111afe3f582548bdf13442f746bd9ec20ada35dc5d10ba60da2090c11f175a0482232c4650a991ad67628ecc875b0ea41d68b908d63047c5d7812280db01a4036824e8d573d2c306c62f1eba0e2a0dec853037901e60398079049d01d60388075049d17de3518c090d4915ae69f8d3d02650ee67cd8f9f1f6615ac16181b90bee0dd424c860d08c506f60de8c3309e90eb677783ad1de10ea67788eef07520ee434ecb81075e2dfa1deceef17ee3bc21d6c3bd075a2e02013c8e3004d1a6e5be8863109213da0e4cb7903922eac0e3434f890a2e0a1a1c34f06862e0446f8b7e8d33036c0c6460b9c2638a214ccb790ba2182a01cc03905322e42151c28d0545096e4bf8983031505e60bc825a807b00f41b44697970207645f583fe8d2717140eb4691940e174435043678ade281c1b3461f9c3e187c7104495890612540c6468f9e9e3efc7b08fb1056e1a363168fa28d1714ac10841bb909e2b2c0dd4689812e2e0a343c2f503191a165f483f88d0704645e0811a8d032df433986788cff10cc5f5843085ef0bdc4518b7e8077071c01d803488132df41eb84088cf303ac073867916f919f603083808cf702b4219403796f600dc5c08b7b00b214ac1ff806706bd015e02b83c883832de428781c08cf3212c1eb84f48c9f193c5bd467794e2308453b46758fea2cec58741c1808e0702338c055031919b645c84fa8cd32c7c587466586fe053a330ca5502b919761428bb9050119665bd81ef175a07c201bc061006d19465bf849b0b5d0576470859880f701ec0ae464f80aa19361668210864f1744193464b89ee07940f9464982ce133a26ac84b10a21352323c0ad023519161c181e505f1190e5c1864187f20ff404782f3031118fe08e806b023118d631a802b082e063231eced917023be477d83af1d8a11b231ccb3b095d18d609380a3023d1636056842c83d30f0c179858d03d10fbe36a83ee8c672dfc17a83708c630f0c18a85868bf319ac3a385eb019d0d9e5bf836717e20dba2eccb8307e62fe41fa454997060f142a583f4835f06bc0c7432397ea0c8a28cca11143a2e4a232c5f90a910e2e2fc838a86cb0d9428c42198b8611920f0c3650b86078410c8ee484ef170c13b43e586ca07841f28e3e852f170c14b452d8b8614b2118c365046107761b281dc834b07841b281a4819b0d94066423d86ca170c0f0823c88e307841b285c308e1117e1b281e108bd0e3e1b281e1071d09ce0f083650b8609cc785442383c20d94211451b83c20d941f28e3884e30d940f0827084bf0d940f0825e839b0d940f081cc852b0d940f082951c29145e005851a85870b0c28b43e185860f8215ec2c30579118e16184628aa717642a9454d8bb2153215bc5f9056d0ae62fc8f67057118be2ec8f928c5b17647ca462b8cb6197c0c54627943a06ea26fc17909bd18960c4821b062a10b201dc1c10076071a310c2931c59187e4128821031d18760c7859511622a72280c52502ee0842209cb790a023084209461b83d62f6c0f942799dde09e47784619970e1fd459e84ae8c2f34fc36e8d3c83cf2e0c78c83dd03cd18562b3817b04fd184e2ca8a4d029d18465be87f516fa102c4358c2b106d183e526859514e918360a18fbe8c172174262460983c20d941388db88c0f0e641cd8b908c0b239c2eeca3113e917062ee85c103ad180e5c2850f033a1332300c17b03e117fe1cf8ee31d863b32191c489064517f60dc849906ea17da2fac8d911ba062a154c4b3078210b2005c365055217f46db85fb0bea002a2fec231001517ee2f08da08bb33e345298f8e86cb35840b38d6285870d945c241e18bb207842e982c28bb32de42ec81e10baa0b0a2eccb7f058601340f045c38b8617645bf45f99ed612747b445f7a03209622fac1dd01990c3e187843d038917ce18b84b3086d16f636b85cd0b7a17c660986a080a3008c02884d68bdf0c4c176449d9706287c24e8b7e8b7f2dfc16f85bf031d17b65bf82df031e227427945d78bae13ca1d2c3a5031917a66e5820d1b99079e79081d39e6a3d2a0e6c1d3039a079a2f3cecd1dc5178e6e587d51b9917866e581ff1b99114e7a084531e85177e0568118869b37dc6ff4347869a) (ReplayFast.packedGroup 6 0x4e40c642d385a62e123c8cefd0a6d123e2e9848f076d1e3e1d78ec48f1b07dc0e4478997023b641d7850c8ef703dc0d686d88eef2e0476d839f0ee91dce25b8322811302240c44259896e032c38c41b98372096209dc13b1a7d1c96202824c848711843bd82428da3085c45d86d087d719bc1f542b79e960ada263c1e7056d08ae3188ee6810b08ac042415d8b3605740c541a183421c92192c325098d124e0c5859b0e1a29ba114c5630452124a139cb7f067e09ca210cb3908411ce616680ad096e021a369c1cd056518de31b86d28e6f3b9c39acefd0a351b963bb8fbe8c3f1d9c39d86e508da187c2e947339d86149a33aca4d0ce9150e2d785428e5737dc6ff844b0ee507065bc82bb048e0702329cf3b1e9d048625b80ad024117e625384a08a4f11ac3b3873b075e3b6c23643b79bee0e3c14985d287630a441db83b0854f0a9c1528606893323743298498852f149c14b4215842a0a5a296c5270a59099e10a852c837306e413345378e6a14da2d7c7351e4d146e39a8f24846308c439c40cd819a1ce2130ce4304c114066eb8736807b00f45bf43618e562e1a0f4c1e91705080e0e7820280ff23742fc407b80fe01ea1a0c50116f50c163f88a510e4e167a02bc12900ad0bb618282ec83370d040cd409d811e0d82044c09d0111086628d82188337066c2d746e3812a031221bc1330e650f9621b86e287630ec4151424387ca090a3c3c3f10895074e0e982b6899f071c5d284ce8e773bec39d44378ef638a2037c06f086d1e161e0848508fd04f669f81391a7904ee69e813b02791dee2478e0a85431dec10c429d853a0a8238ac4b70e291e0e25b867a88cf0b3408c40398752086401c84668f0302b416686828eff0e2c7d8477d809a1a7a3bdc75708cd1de67628b7f17023b6c1cf850c87733bbc77886e507711dde7d882b70d191d8610b842c8c7b368c5bc8b7b1b7217843b043bd8e760ef431e47759dc61d9a3b9c2931c510b1e1e081d1086d082616382088ee33904130476f9f722ab47dd406f80de1a6603386988edb375439b476b872e18ca3b4c4771ead1d9e77c873a843b0b3410e43b187620a423b0c2b307e1001e16380068ebf3c8479a4331872e0cc23aecbe104fd1d6e110849382ea124a126c24d179a093a3acc3f11c011d5e1f8845c8eab0f043a9c2fd07a51d467678ee28e9f3be439d8f208e9b001422443d3886e10cc18583d289bb38f41214089811213722a1cf390a8615b423286bd0aaa1a347d88fbf08c60f8209ec13d17210dbe5bf837117560dba333c5cd092115d605181208193016c0648574883f199c0c585eb03ad0ba620f82e88e9702b43414749873e3b0a286c46d0a191d0e2d384188e8302840c64447814604c422380c4810f105c04342a185420632226c453031a3d042268f428e7f06b418f420b9f7e3eb410583e08e7b03c407987110c1d1c960b184d2855b387c1568e208e031c840a746cf835a063a366c72706d9013e011804e88e311c428644998bd616a21dcc95b031d0dd624c8374804b00941dc46098e4a1c04304450d8d9a14320f0c7250e021b3c0f043e58e021c941f245378d9a14da1c8c6cd0721069638081a488e31c04392847088bf1c04392845e871f1c04392838e88471c04211451b8e021c9428d42718e021c9413841cd8e0207321f8c72507e10a5639287010529145e392851680171c940058df31c1106e601281b886eb00941ba473b8d9a3c3a39cc7251bdd1cde3928dea8e6b1b34788442191762a82174c42105d20caa027c04f09ad1cce050811a806300fc06a80308bfb073c27b45af807e1baa139cb7f091616ba11ec7250d9a1c0411e850d0e5209ca1f0c02507c217f2398c4050e5a1762397c2fd17051cb604b8b8288c3118412146bf970e2c7c35f472b84c6312c36b47299db20ef476d445b9c32116a33ec67d1701080e0f284f68403080410181d085631a8c60586a6855b0ac4156818c8e4b37841138de28c43382c70b86208e4701141b5471f8272046a38ec68d1f61168e47288e7031500f624d803c8347068c2d1425184a2094a2e9c467043101362e9804d16f1094e151818d012a094a33bcaa90ced1c6e21a8bbf086d1c665fa847e8e2f12e438ac0cb08fd13ee0c5825b09f50d3e1ec8981069e11fa382cb810a560d2c1c4470385460a1a12fc25f0e0333f40e78cfe8dc7380470986e28dff18bc77346fd8fce1fa40c542a7858a0a9c303425f84be073430b8d288093012402384ee8b1b159c2c646fb8882028c282441d9dde107477846f9815a10b2217c2431c5238f20d7ceef035e3bc21e1c3c3031110b62168bf9085d1bde0f3860c8de70bf4187843301460632039c3f500e60ff2121c6cf04850866367821884c31b3c13045278d9e149a10ac6cf042908f6367823c88e31b3c23842738d9e09ca378cb83031a0bf417a83fa8ddb195c50389f48863159c05284308dd7035402d84d682bf19ac0c0815f031d01be21b806f08591ba65c38981095d0d36716845b091e0d32373cdcb0fb23732372ceef12c63bc2371c2931c5114462888ad116fd0e9654b8c49153103de7778ef101ee0e92370c005031d1b7e52b836c85230a441458b908d63028435846db97020e4c5d781d88db33bbc1928ef08daf0f6425746d1815a12dc21646cf9c960afc72440cd819a)))) (q (q (ReplayFast.packedGroup 6 0x260408888bb146213e419f857f093e294c201858f16720f44202854708ee15bc14a82a3049a114418f818d02de1962026cb7f009a15bc2e2869516f213d4287819d044e120c1b581c30afe15ec2be83b1063e0f4422887248ebb2e0c1e087de82332dec16680ad096e11f408c427d8eba09f22a3c2270a8d100e59c8403186212ba30fc7670c3e256c77748278ce62df2412c60d10430f747a546058c0a2df22a3c547095d18164c08673140e1812067c747019d1b8e05286e2903f04cc06245618ad215841d2481b96f20f5c262400995ca002240cc57f170d205e31182b08013290c004460196f6149430044bf96fe12fc2794719839e12dc38c46a78d4e0ac440ac04d16fd11fe25b847e8f47158c103872f80662e1a319c01d002e0f64397867e87e313d427b8b7b03ca01841088411033e2de2118c8dd0b5107761188dcb019a07746d18da117ba373204fc7a316f5004e009809e8487090c1f841398dba04e202fc05f16f50a563198b7e84e309c414a46eb816a1baa3d6c7ad16f91f7e3ef8b828f8b2ce43e247898f122e120d3c1a716f51cae3958b7a8f571eac5bd4599949e1662336ca4f0cd90e4e1c98b80895b12b45be44a5894a2dea0ecc1d916f51e4e3c98b7c8a07140c5be47958f2a2df23ccc7991701204e5c384b5188e09521e8cb0d170d02161e8808487cb024c1f246038c062e120edc1db1e811b1e04a868488071b1c5c340ef81d603bc5c38b39080520462bf8b84901f006c00b85e8901b008400e85e890130fb4381480797060bd421e8520857b0b3415e47c180661f0221acb83087a148405d8434900315942af80748fff0bf438d47f997020cac02182e6857b02b415e41bf837e2de2383c7070cd509ae5268b1f04d51cce3998b7e8fdf1fbc5c14797949a1b1a207c797170d017625c805c881b1034207827e84173e6c105400392ae000a243c487090201d22aec55d04fd114e14681f7032d076e7a1845303b5183e387860e84173e7c10547f78fd62c7c25a463397060bd431987f381b61482105cfab0286082a3f8c4850fdf0bcc1fa407997020d2c03c470980b20be203cc52b00f10a665bc870905311fb625c80610c7d1fa60c484d10fcf0bc418444bf981612fa3f2c70b02fa0a043f1c1ff0cb10246048831e8fc30bcc2f747a789721e9a3d1c40703e201643d146a385ee0fea0f5cbd703d5173642686a10d461734314859488ff073c331847e8fbf02543eec44107f11c5e24487168d8b1b145c3469980e61a641fe41818e262c7c0c0460b96fa1fac340860a8fb72e1c4c086c58d8a312c30c408d8fd62c7c25d4085811a02123ecc713163e29d2153c2c5054e1f5e04a824c8fa710142a584b48cdb225433644b1970e1f9459d82e4825b04b4258811e864f026c04b83268fa302b42d647cf85ea0dca334c7eb0cd11ac616686b0877722ec5c043b3816a084201ac06700690ec6146828f07620ecc1dd818c8d0f15bc5c182fd0d0a0ff422886868f9b0e8414847cb96f60674292830f089e05c65bd831f031a05c432c47c982f60b34144462d8e2618b2063c2e3031600cc06347c782de07d23d5c1f70f55180e29583370c051eae0b781f08efb2dfc1fa836901361df2177c86d05dd1e2e5bd819d0a561caa3c4c5250c05039615d82a300da0594072407796f614ac03084a480d701dc03584328d0b2e0c34283f6869b37fc3108e190699184e00e801701460bf42194205840a2dea2c6c2bf044e13d21f2c4410146049c062405d8312129c02e863e852b097c1b28dc10eda380414a83e507e10c5618a858c8aeb3efc1f0c46307c10a062e88acf0f1505460b7828d050209fc113859081e303c455581510c25027e1f682a3013d05460a88a7084870e3c1214467824e15d210cce0b0431029e0538466899f133c5bc46eb83120d4c37546399d861e222ccc8b70b3117a66e58dcd16f617a43d540b1970e1fd431c4081810202c432c47c58ad202b420b411d80c20b3425e811c8f872e1c59c86e88e5707ec02c840687e3097c1b28dc10eda0acc1f8872b1bee0e3c14984608f830d5c10347bf804e1bb23dec07f03151e4e42987928f77198c2c942af83ca0aba0ecc16f03b11ee6113840887270e5c1c947b7872214e2153c397073a0a9a3d1c16f0319027e04f85ac874f0a8c1d3829083eb067418f81f485570f5c3d142a785560a9a1c9c30b0725129616684a48f6b05f41d247b3842e22ec03c47b18966018405682cd094e0492036c2a300da063209cc43702710c965bf815706491eb642987ac8f5f18ac20446c5970e1fd4362405f816a062402f83028f5b18ac27a47ab840a06323d4c1e50a0517062e0818e8f4f129c23f450390a6195428147a5831a0b1402c8394834f0b3418140b58352069a04cc099016a19622ebc5d716fd0abe0be821085570abc155818c8f471c2c26247a18bf61db23cdc061059a1e6a3cfcfc708c50766102861a81872dfc01385ba812302ec06181d880db024403646fd82f609f2305c84b0dfa13d226ecdff0c1613723cec0bb01860e52358c1270d611b6e05d80c30db51e6e25e874a8f3301641ce8696834f069c0c444ad8fd6212c256479784c6313412a463581960b3405684b70c6912b627a8c1f09591e5642687938cc613d2130ce2904c118f622e825f0c791cde31787368273) (ReplayFast.packedGroup 6 0x208c5c980430361069639281a48a373bfc28d45af9dfe16ba29bceff0a6d18c677e85ae8a5f18c429748278c623ba2317c62f0a5d07760ee8e048017077400540cd819a380a363c0cd1c091826066800a88971824225445d8c12117221cc6091c01097e12f843886cb097c1b241cd839a10e2032c4a700c911863638b8284e309c423040f181e603c227dc5a309f51c6633187188027005c009424384e2090a33cc67916f9116652884588d171a2c5bd47b58f6a2dea3cbc797170d0d161a28b868fef15fc5c243bf877e2dea305c9810c151f463fb8b868ed71dac5bf41bb965206ea376c0e90dd91df62b487d0813b034c04e46a58d4a2dea18cc319170d0cc618583308bbb236c2ee46798cbe19e2180cb7910960c023bac51f0ee908563b882148eeb1df410a4725839a0d9231cce0b05261c92264c4c916f118960d086248bdb2934262406b814601ac08d45d7805a06321c7c1cf081108661c78218879b18e45bf409d879a0272053c4b9014d123e3ba8b808433123c10c40a780c2029a23cc56b027a11e4224453f85be14fc2f640498bae012210ec061043913b65c0832b008613b2410c1e50095176e5c183c1100d08365bd820d0bb507ae5bd853102f61c1c166806103d5176e5bd82cd0bb51ffe25983228fdf3c645c185151041150e5c08b7f075e3b64761862f1dce3bf429b8f2d1d9a3b8c3b385428fbb2e1c3ddcb7d0caa18423bbc5d102891b8e20883028b3317845bd43bd8eee0ef43b343c9851e1104371408991b626242cc406584360222016c02d00ca0f2239dcb7b00ea067432c446d8ece1cec394846c8e0f2dec03085310c99008e01181888b7f2e1c4c386c4811b2ce404644cb96fe2b3c2df44c98992132a22ccaab0e0d115622c845500e91ed6030835e8d4b0674010801d003214940b845f18afe2e120decb7d0cc606f2241c5f10d4903ae5bc80eb01ce2b3c2e4881a835f34fc69e856b0dde06ba08fc4b7023d0e8e5298a70870307ac10842358d1a08d2105cfab0aaa082a094c58b054603d61d187cc808304a402080f4817b2e0403c834b0972018405e838087132dfc023850f09160cfc241434997020c441a483888efb0d343b8431997fe0c62345c19d0d150f4e17e87530ad20f4a38dc5bd04d51b1e17e86c703190f561ea8b7a87a70f4c38d8bbf042e0c2c3da87028a672de42e284128a5f14bc29987291dcd1dd6030852b07110ace12f82b28bdb17b45bf4667970a143c26645ed85be199c2f6464d96f605ec32647559b821db21a2ca4d0f8500f65bf834500791d3658f8a4d09890cc6010801b06610c6e5c88aad06350fae46d83ea8e4b385c716461d97023b641d78774878b1c4430e436187b20f141b046958dce1a5238fc3c10ffd1b560b481f28d9f21643134633880a1cb41fa460b814a18ca2b1c2c507290cc617e82f5066113162b4856309690f560b781f70d9d09ae13586d507a911462f2845087ab213430542f187aa2de20b1c16702c61312176c2d10fdd096e17882ec804f062c013825a8d730f5c38784c48d6f22740c746ad970e1fec3e146a785a60842230c45f05261182342c2f506dd1946251818c85ff0a3417f461f89661d5226fc56909bd182e31482b08bef015438f45d98ad6178c3a685e88b73261c2dc409f8402027a2c4cb7b03f61c2214ccb790e8a0a621eac5d109890efe166817b0c350dee3dd8b7c86cf2e0c04987dc86031c4c40d41bf9312262c5be83d70c15054617b8595149a29c2057c17d02ea06240c983d703160b8c18040738ece187c778405b96f62dfc110822305b608945be866f149a016c0c48b83090a0bcc168807300b608841688b7f04460624179848516fa19bc3088227009600045268b7b044a1f0c0f48807088202bc5be866f0446088402d81890002262c3dc40af8b12081c3f7809b0e5a214c20481df015e1adc35c86ad02a2170c2fb86a7031a27ac1b383bf05cd01ce5bc850f033a19442c78295037e10143f78073045a0dec0c641bf96f22dfc5c184850a42089c12a89e90bb2160c0e382bf045e1df202dcb7b16fa19bc5bf805b07b2262c4c487b9037d016e5268221044608941138b7d04aa101405884af07aa2dec02d43d596f62df4337856916fe2e0c242875d0782201c342803f00462de40c683d502a202b2342cb7f03520b6c23e84d6837f2e0c0d48b790a1e00fc2c781bf05fa15d65bc850f03ee070a11acfb10aae15d20dfc235037e08bc1168684846b08cc11a8684899330ac264420b9f62082a2ecc233046a1762312c5670c4913ce5bd81a900b6069a024cb79009213cc28881be8d7f2e1c52686be8ddb039c01380ce806f00dc5c046cf96f607c45d881f28d2b178c36785e889f7062c45a84fa8cdb12dc3c246699472236c37646058c0a2e1a316c5730d7d096e12d866c8c1f0f1412a46058ae62c7c409456f959e18b22a3c4910a7f30e4277449f8a3a14a45c8445192ae0b9a0dbc0bd036d107e05687028807101429f84b486d734fc09c8d3c83af0f045c1404d930228c44738827009a27d208cc60f031d01365268b7b104e18145bf88e706d62e1419f80e901ce2ce44c080eb16fa19a408c804d083d04664c08b3916fa2dec33488270c0a2dfc473836b170a0cfc08c8063009a075a1b5cb7d0c0a2dfc4738b850e8e2de42878b7b033a)) (q (ReplayFast.packedGroup 6 0x79425b8b85015e2de42bf8b870a1e067458f86bf149a04441ec88130ad21f140358647094600ba06ccb850d861e22057c10700862e140f2884d00c619e406c80dd09ea1c4c58f81170c460b5c40180af100a0442057c0ed163e12dc05685df0bda09f420080d50eb602bc11c823b04361fc45c14117963e0cfc25b83d70c5a18142b9800107b212d45c185690cda129c03d857b0afa186c100867a820f2e142bf8b8681c7129c33640dd896e073c2ef40d98afe2e12021c0dd008603645bc40dd8afe2e1206ccb87163e198c0df840e818b055c0f6407180e22de205dc08f01690246198869480e73b145bf8d291b422de43b380731dde3bc40d7845f076a256c34a40718e260bc2021cb830782010a034c5550e6a1a3a021c46900850126567859880872e145c180630122041c2808117018a2dfc2e8807100d2010c2c18405170e281c331840f006626244c58a5b096a061c0dd870d0a4219ac17b81550b9a124c48188f5048a091c0244043880a2e1c06e8b7f140e079442682f907ce07cc169817d081e00cc52d8b85096a049c0c38b8103761c34071804280d301c40628b7f0122041c5c18663109a01a40918583063e0ff405d8b87163e03642b48b390389048e5c281e500c603740f9817d07ce0be41698071170e02440628b7f0ba2281c08b8501020e21340938b8103762c7c52686bf01b200cc0c3870d01c6010a088cb87149a1f42021c1c310061444174815f14ea2a9402140e38c52188c2ca859b078a19aa034cb83088201a41fc40718afe2e12034c09b03ca018c1b3806900e20ac435784b7023503760cf8794818b2e1406e8b87018a152c5c140c5818a2e0c07182f503f607dc23040e3970603142c1852081bb2e0c06285830122045c0838b1f0afe103c019870d0a420bd439f8150818b2e140ce850f012214043ca8763038502465c18663109a018c11f8b87018a2dfc50380dd0f2a0444071858307f20fec20282f7037603645c28569030e103c5268033029a19ac0aa86a90c52165409b84ef0686236c5c0852b0c160242071cb850f2a04440628b7f140e08fc5c380e302d6079403181271702236c58f81bb01b2061c0c1832b0a8d03163ca8111018a08fc5c380e30cc6079458f80d90d7e20140df8b85100e08e420e8184818b08fc5c380e31706198c4268b1f024607ec0fb85830f2a044406c86f1014a061c2b4811107f60bdc5c38b1f02d62ce433f840f149a2e04019814d14e216d40624123847e2e1c58f80e302d62e0c33181e5109a018c3ca819f0222103c4c581bf00660b8c0a68b8505ca049c0c38b8109460c341fd82f714e216d420e80c481b32e1c3e88263131615ca062cb8307f60bd40f280630de20a740d680a5046e165406286a10bca0364091430d883a0bf211fc57f170908de40f80a283ab29442cf4127833a0d7a071cb8501c62e1c426841916fe03745c181270b060fe411d823f149a07545268b3b0fea1f4a0eac7d10ef9049e0718b87109a10645bf8a070f2a04440cf81e500c60d7c5c088db163e1afc019814d08b2109409340e3846e2e1206eca070cc60794031809b061a1aa406e80e30d5e075211bc41916fe2e0c42682370b06152c25883f8846f10645bf8795033e2e0c33181e5109a018c30d835f07ce0be45c082d30a5214742588b830a961f7c2bc8b7f11b605f4503854907f20bdc06b81d106b616ec27782b515a22484492803b074a15844fa823715fa0c62258c09b012e0c3220ccb850f2a198c0f280630be2067c5c386bf149a2c7c0df87d10962128c403841d030a08ec23041278a7e2dfa091c0a1024e048a0c2c569030a10621f5ca0700660faa2b8c8d90ae117764c085dc8bff0b3437e45d78c7e175a150ce0b05260a8228dc7350bfe146a26ec29309b91a3e79c868f07c120ee7098839852610ba11acf390a763d3c23286bd0469205e6fb843c8fdf1fbc306474b896e1d2a3a0c3bd0e6518b63168b868db315ac2f4469d909a205a200c5ad16f5009615c86f700490a7e5c0834b006d08a6162829f0c0d02160428229031107b65bf8777080102a605481ec8bbb281c2ee43c79d9e11aa1e1c3c707850c260c482d1061115c644a85708b1f1d0438141ab83562dea20ecb79033a143c2c743b98db20ee45bf839f170103de07b841d0d3918665c389850c3120de3c8882d0a6d20d632a859316f5115e5c18075090e115c1fc46f9862e159c25e86f88faf1b4c3ab428f851e1f5a419c6950ead20be39a851b105b1ca477140578972015a14fc0a50abe0a7c14142f196f22b3c178402f863e063401781c2902b0f045c145d5815a16dc5f086148a03175440a425f84be14046dc82b287030e045bd4811949a20445c3482b913a19da3f6c4b917022dec3f68036813f027c5bd443d8f0e0a4c217430b8eda17ec0e640258716009200dc4b300360c2c38f409f888210f404f433589660cd43c248298eae17ec22e4125859a02b406581248c8f0b34323482383f607dc30f47cd96f6080432c45c98b922df2180cb79159e0c021d3c3a707560a8a1d3c7cd074d207636386208eeb0acc3ab45c987ae06f2180c5c9060116665bf85d1140e12420fac52503e9085670582931c2609820e6c1cd0a0236e436941b188721d642cc8da08293145c3ba41478c121b1c28f86210429010e40e81470292) (q (ReplayFast.packedGroup 6 0x20cc2e940539d9a1872017cd290da636e2005c00b004a2e142bf8274804b0b342ea400b805e2e14038833f021a1fac6898365109a03747628b831e320f04242847f0b2636e46e08271004a102c7cd8b1f0bda3f1c27b81e507820f7419f8f571c6a3cb425b857f0cda02b43098ff10afa15ec084843304021ed43258ed902de03dc00540259c6a03747628d1306ca182408687eb109a00bc5c28071067e2e0c1e0848508fe36e46e082710d8e147c13384f50b260f7478c8fab1eae3cb469484b70afe3fc47cd8a4d163e050c13a81111c1620742b487c50ee2014c309862f17023b642f483910a7201a47e38235004a04dc3b28d3f1a7a066439e8181088901a67cd8b8307ba3cb478c83650c1236e46e082710d8e147c133881d0ee2050c7d58da30566045c7e38234804b382c6948b8307ba3c647628f2d1b420acc0348ecd00d63b8c79c80731e9e009206ec0711f5604343f5802f109a38d45c280dd0caa102c41a84f703ca2e0c78c8a4d163e17b40a3856f028a08ea0a3c1431f360f7468983651b723704138881d0ee2051c5c28f571e5a2de46d185e1037e0acc08b8fc7046a15fc7f84145921216f209bc3651b8209c4211819f02fd03760178b8500e20cfc08687eb1a260d9442684b717063c641e084850afe1e1423f8ff10bfa164c6dc8dc104e23e6c13a8a4d163e050c08884c5166a1f1430980530bd204dc2b78acf0fb2242406e41379c6a0d9440e8771028e0f747d58f571e5a368c1598fc7022e08d2038c2d50caa043452681451d862dfc3f5802f1eae213471a858509ee21d40388acf0fb2057c09b871a80e32e0c68983651b7237041388147103a1dc43178b1f0fd617b432a884d0b222e1403881431f363cb45bc8da30bc20acc08b8ecd104e20dc1988465037e18741a181e70d7a1834346820b0afe3fc216ace35028a344c1b28d29021a2c7c5268b7f05aa20ac567873d0892069413881471d8620743b8862f005e2e0c1e080ad096e2e14426807102863e6c7d587eb1eae17b430984171b72014c2f48423022e3f1c2a1857f1fe10b560a2810d163e1fac2f68e351a260d946d1825f028e3b0c40e87710c5e02b401784b7170a2dfc426807102863e6c7d58f571e5a15fc2be857b1fe21afc1ec843317063c641ee8201072214e4232855505aa2e0476c83af0dfe1cd479c8f4f0d7a1a347d88fbf1f8e0f8216ac2cd170a1ed20dfc3c109661e2c1ea8752828b09d42bf8b84821b2e142bf8b86805f198c1b38b87005e06fc35f402f86ce2e1c3f58b83109a0e0c01781e50f2a2e141bd835f16f2044435f8b35165a0dfc3f5874d163e29345c08663109a281c46d81bb01ba19ac388870d006604340a2848305be05b416a437f97061fac3a68b8516fe143c1ec8b81096e11ec24289f113da1b443e2861305ce13e420d87ab03190b563fc8adf015a0b52012c6bd00490d9e2bf8b8486bf198c1b3837f170e06fc35f40538a56018425e82cd01060d7c32380530ea50dfe2bf8b8486cf2e14295884d16f206741b38b870fd60e0c0f28b830b120f543a6861e86cf15fc5c2426b8bc61b9c13543439e5a15b418c8f3886633cb42a085391e720f7478b806a863318c441685ae833334fc37a8d3c8087066402142358a5e0c0c1c88234861b0f840f386e481a702b425b85f88153034c054430b89161c52181ced9170208ac14e40a5814a110433f42e189120f0441181fb03ee137c1b382e085ab0b9c16a84c10ec10be61e7860e85e33b3c77183bc85d31e3c23842e3878212dc37942e18036063216bc021003e03da082c0fd020a0ee200cc017003203da158cb8309120ac2046cb87149a0232158cb83012e1a8c2b7429d8e6a1e3c035427b87ae0b840be827c84eb2e1c59d811084e31e8412f426b8dc217a20c3c305030d06ee50281ba848f20845bc424584ea09ec1c0423f96f236842f187d6838b15fc0e284f684732e1c526823884772b3c1354239865a0232038c1ab033a01c211bc46d1e41086e6e0830a83e7298453384be838b1fac5c341c380c6070c0e78655096e06ba0e1c1c3170e1fac017884d09ed070e2bf8b84835f0b342ef41179c16045a0cfc4390bf61d62034c25f1c1601a40bf418780662c7c33a41838f8e0632017cb85005e1fac2bf8b8682ff384c41c40a7894e029c0c440dd81ba17320b5c7670b5d057e4268b1b0c4d054650889530921053633185dc81bb05b406e413794220dfa099cb8106961fb2093c22b0a35048e2f1844880d73b3403540698eb2176421c400b9b72002c0ee851f04ce14d41c8853908ca207418187711f561bfc0a18068822f1d6441d41078eb21e1a076cd290d8103765528aa702aa14640dd40af82f614c41c040a3814604cc08d402f805e1b02035c827105d010e0fb86d4805f00bc7618db9001634a43928dc10616077428f8043096e3f1c5c28f5703ca018c0578b791b4617840ce86d30eb2116c29680ed170e3fc47cd8b1f01ba032c71a8d130ee218bc5c183c1020e3eac0a18a4d02221f144098569167601ac705831f09460dac09382710a85037603184b701b9041e0ce81a681db15fc5c240dd83ca177a057c02f16fe12dc0f2884d00c602bc5c38713163e2b3c31380dd03ca073c2ef40dd8d7e293408886c90fb2061c0bf81550bbe1d2c34e838e815f15fc5c2402f80c6) (ReplayFast.packedGroup 6 0x98a1f5c3cb0bdd0f9e37b83c487c31af415c83c58efe0702178cd29101e0bc21decd3d0ad604f407c86508773203c406871e80732dec38380611f56101c2aa81fd030206e40bf84631f7e1dfc3558f351e421d9c01c874083cf1cd40f3423187ae08c40c543b587ae062c2fa86ca874f3c8478c43a38afe2e120e9cf2d07ba074a10ec1cf0cae08721cbc00b16f50e3e28a882487170f74329434187ba14ea192c16508a50aae555870083df2dec0fd805903dd030e5bc885316fe281c56785d10556030a190cb7f16f22b3c1ad8321112a206a0a0cb7b16fe2de4567867d053e10442098157064a050435b42eb855618aa161c017003e16845e88742847f066c03240058ba605dc002823e80e3005c038426b8ffa261c25741779bee382c14982c28247344c1b3856b1bee344c6d0825f1bfe2de421e826b0245040e2be84b707821494253820302ee0d043e681030a0909ae07e826a847f3684689823f05d5048e6fb8d131b42097c6ff8b7906ce048c21e42c38586174a1c4c07f0caa12a41f54383931619a2001c5e5000503165bf8b790ba20312183c2a3060d0dfe1bb86dd079107d609381f483932df430885770fea21ac2c081c886eb344c1b281cd1b710d9e6fb8da102be0d7e149842e86bb2ce437486ad0ffa0cca00dcb81069612cc29587050d2e10a4213801b0b590cce51a89810f7d0c066fb878706010c8e1ae83fe863303340cf41c7857e214c0e342a5854a07420facecd0b963b8c35e87670ebe07d2186c2f701360fda183c18d05fa207a0fac53b0d5611940fa43018526098211dc23b1e410be60aa814e83eb3e7c0fa42f1827a0862174ca4d016108d67cd823483eb06ec0e0c1c103e908f676c8b8105d208f2175c44908b90b861388b8283bb077431042359e5a0f7411a40939706024c22083fa83cf14ec3b3846503cd0a6e1e6829a85bf12dc23341e78aaa3c840c0865303cd08ee1788052846b14e411d41e783721af40f341a59d863cb45c080531d9a0ac441b8343034a08d216ac2010e120bf20e6c1cd04bd0b0e3ab86d910510ac63188319075e1ad214dc51303bd08ee232823a80af032c02b427b894a0d4401b427187ba096629d8653046b09dc11a41f5830207d20e6c5fb0ea9051e0e685fb028d079e38e81e68477172c11ac5550d7a0604105c71d03eb06e40f3cfbf08c605fa0efcf4b053507061c5855683770e2c7d941b78d1a155a0d2cf390a81067e304851e830f145c28f41819fe20b0a0bfcff106e9054604d81de81a7004406940f588a22e02073c15116fd02be0578b7a8043039c180401b81ea0e9a009c021003500360068012805f197c017415f82be112a0b3c6730dd9049e093830282bf097c21c4125896e049209bc1371709051e0d2876c828b0e4429d405396fe3b0c0294137801615fc5c387eb163e2044409412d82fa1f8a095c3970f9d047e337886b0095045e5c387eb0c0904365bc85cf0b61042656984cc818315fc08840b396fe1214342408589361bc2039c0c1036d01c602a81f4805f1d1c349400b9706002c0598b7f09362e14017833d015a0b340428073149a2c7c3f582f904b21a040c38071022d02ce0428acf00e600bc3fb8a4d02222a143ec408580162e0c24483c1170a2de40ce8073163e00bc292857f17ea044454280b300e61fac0428b85005e15fc0888a85149a2c7c005866b02ce04242bd8b8316f206740bd85670a4a0b842f984cf0a121532084cb81021219bc2c2814682132e0c24483c104b102ce5bf82730a1e011c33382f709ce0e8c32481f70b0610c424a408597060f045c28b79033a00bc2b3800b02120b34056857d019612dc0fb812d023e1414042812b087e185419980b3099d04261e08634805f01cc52687eb17062c7c17c81090016043424d802f095a1d1c3a28b850afe1afc0198258821304dc03987eb163e29345c182f9001604345bc8b8507122de4023819d038210740844137801604345c1849b170a01cc58f87eb149a0be412c8137005e01cc3f5866f0b0a2e040178073028a051a09bc073163e1fac2f68b83149a04340058b79008e2e14287819d005e04dc17084d50b2206fa086c10d00e62e0c0058a4d163e00bc5bf815f170201fc3f58b850afe12b417c86bf0e8a00cc244825882bf2e0c017810d16fe002c5c2813700e6293458f8b850a562e0c3f5800b10420c1c17c857d0af6027c15841378cde04da086c10d17062e141e0800b0912096209bc1cf0ffd04365bf802f00e61fac3378585026e057c0868b7882bf05140a3c8db147200240dd8a4d163e1fac35f811105d60cac17385eb00661c343358aa514f62a0427641458afe2e1209bcb79170204365c28073163e1fac5c185ed033a06fc166402f970a002c01780cb096e0c8c5c1402f805e02b41668073021a045e3f58681030e1d3438986bf1316262413d410d8afe2e12017cb8316f201cc3f58a4d163e2e140ce800b05f200bc023849b0382107440381098aea1182017cf9b07ba34a43928da3039a1b1c5bc85e1005e1d6422d86090a3e38d43b882970286002c3cd8ed917023eac7968b7f1d860ebc31786ff0f2214e478c80dd1e723d3c13b8555021215fc5c241099fe209d408b8ecd0c3a3f1c18640dd9d862dfc5c08ed9075e1cda042c57f04e901ce5c2857f170d01c6064808480d3))))) (q (q (q (ReplayFast.packedGroup 6 0x2a45c083af1db23b0c68983650036368c12f86c7033e37dc1a6852d0a6a2de45bd8e350ee21bfc3c885390bc2013c6ff8f571b720acc21e8ecd00a60d0c37b83a302863eac7e383e0816f3f1c7ab8f1901ba08d2054c01b16fa2de41a5857b07462e1c01c804f167629341e087f50afa100c01a404f803604345bc80a90af612dc1e086fb0ace0684056857d062a02dc312830f0f06129c0d1804f031a0a8c0b9816505120b240e8821309e2065a0a8cb1715961b3a091cfc71f36047201cc10d16fa00e40058b7a80733b0c68983650036368c12f86c7033e20742968e0b021a0e8c6fb82931bfe0854709862f1c6a10bc01c8b7b0b6e3d5c7d58ec31d9a209c0a18fc71f36069201cc57b0afa0e8c5bf801b16f204340a1834b1a26368c12f8365103a37dc6ff82150526382c7098e35085e3b0c76688270d8e067c296862f106e0cc47968f5716f636e43c58077033a178429582cd102a0acc39c875705421eac3da855f08d6149c22683430d7a0ae401c8815096e1c7c24383110f4d00e678b8fc7007104767cf81bb02860702088c16f064904365be83a3022209d41d18b8716fa04443628f191a260d9400d8da304be1b1c0cf8ec31c6a099c5bc8b7b0bc236e4159875908b61dc43178391135a3d0c59e87f50af615f45fa8b7f102e3b34413810d149a100c5c38a4d02863eac3628f191f8e0f6459e8f57006a2e0476c83af1dc63e6c0f3410d80362de41d18b7d02221b145c183d917ea2dec292819d02f60684279810d013a193c36181890fce0a8a088cd1306ca006c6d1825f0d8e067c7618e3504ce20743b8862f07462df408e8f1907222e0c5c38b3902220a4c7058df71bfe384c217806b1d9a050c7d58b791eae2dfc5bd8db90bc20acc15085271e423f1c7cd8270823b2dec2db410d815a159c3e440e1871e103a05bc1a1013a0d4a02ec1811f36082a01acb7b00c212e42958b83033a1e2c166828f080e09143458037030607e40fe817d04ba1e7422a814f07fa120418d401b96fa006c5bd8b7f07462e1c01a8b8100f20c445c184b3013a017201acb8116f601e41888061170612cc295834b059a027403b87b10b4e02d4253838d004304cc197837e8037344c1b28b7b1b720734363819f1d8638d41338b7d0036002c6fb834d0ee218bc7ab83a317063c641c880b701ba04341d18b8716fa38d400d8f2d16f6002c68983651b7207346fb8dff016e3d5c5c183dd0d8e0d343b88f1901ba172c35e819f1d86099c31783910a720ae401a8ed9004217845bf83af0d4a3f1c7cd87bb1a521dbc0fa8817084604f4070410d9f8e050c7d5823481c3159c17140b796f600845be801b00162e0c5bd80610a56067416680130f16128c20381b50366094a010c3a3170e2df471a801b1e5a2dec0058d1306ca36e40e68df71bfe00847ab8b8307ba1b1c1a687711e3203742e586bd033e3b0c133862f072214e415c803502862dfc7e38ed91b420acc1d787bb00df34a40918f9b03e900d65bd8f571c1616dc1498e131f5610bc0a180531f8e0f9a010cdb91a26368415984b700363cb41b28b7b039a1b1c0cf8ec31c6a099c5be800b1bee0d343b8862f1e320e445c183dd0a7237fc5bf88530ba20e8c5c3834b0a56018405b87f5006a00845268b3b055601bc50e8a1109ee1a6c2c9886d055e199205bc4b717060f041ee8f1916f6002c6fb8f2d1eae3b0c5bf8e0b0b6e0b3414980131c263eac2d38143085e3f1c766806b0b961af415c83c50dee149c150880f0bc61b9c2f483d3035a24d4265406f96fe2b3c2e8835b0d421ddc0f6889d126a24bc0c78aa114ce043201ac85316fe17440e7865b0cbe0cbc19040218f7615ec1a584b716f601841f483c10df60c5c2be87f50a56214c27b82cd0b260fc40bc87b5010601bc07080350ab613841d087e71722129c05b811c80370e8c5c38b7d16fe006c5c0857100420c143158298825b2dec4298b870b7e0a641eb862b0fca0652046c62b16fe174403f81508043006c5c08b831e32344c1b28b7b1b720734363819f1d8638d41338ed916fe0ebc29a839107462e1c2b88b7d10a607742db87711f5603740a188bb1f8e00840ce827b0fd61c4c0e1808d130e26e41da83d70652075414082d3025909ee2db8fab1c160f747ab8df7052637fc709842f00a63c847cd825880430e8c5be8b8116fe3f1c78c8d1306ca0734363819f1d86099c76c83af0a6a0e445c181dd0ee203740a18e0b07ba2b3c7ab80211bee37fc709835f00a63c847cd825880372df41d1840b0035094607782ea80bb2dec05a80610a560b3403b827b0f76017200dcb7b16fa01845bf83a30b6e15f4128801b0b6e0e8c5c38b39149a2df413581f2803715ec00d4151970628fc5c3818b065a18ec2dc8151097627042028443061a0fe424e835a881f0e2c1a086bd0572050c1e2440b970e0c1452686190c560a62128cb7b059a06745c38b39149a0d2c29580610f161ed43d98b830d1606d40d9817d032a2a5c11880bd01820942118cb87167229342b889410c5609ac1184021970e00844c2808c83e72dfc2b88a4d159e214c2e8881b0e1618ac11885f5128224ac0f9842085d716fc42982eb053110065bd82cd013a01dc02f4299970e1fd42df8408847320d438340218532008411c43fb83be0f121fbcb7f159e225421542639896) (ReplayFast.packedGroup 6 0x38d413380cd0c721dc431783910a720a4c00d8223044a382c25b81431f563d5c5bd8db900c20b340e68dff1c2610bc766806b0b963f1c1f086f70e6602bc5bd852b0782203c40683b90ea60c4413483b2815f0a841598da1033a02863458269037d023640b85e106cd01ce5bd852b044609bc13682a90b860e1405a826480df2e14037802117022e0c37c406f804212dc5c183c10df600d471a8d1306ca37dc066807316f636e40e6834d0ee2008440c801b0a8a009478c8b7f075e0c6476182671db214d41c88b8307ba050c7ab8f2d16f236843dd82b31f8e01ba039c02117061be2038c5e10ee9008600d8b85044e00842bf834480432e142bf8b8516fa01c45bd80730bc22dfc5c083af1db2344c1b28df706323b0c71a82670a6a03346dc81cd069a1dc437f87911bfe2e1c2b880211eae006c113808d1f56050c7e38f1901ba16fc05083050f5d02866d182b3102e014c7908f9b05c102365be807116f601cc0ce85e116fe2e041d78ed91a260d946fb83191d8638d41338535019a36e40e6834d0ee21bfc3c88dff170e15c40108f57003614945fa86c5025a0f647e38da317063c6415980dd102e0d040298f2107161af415c8f9b023a0e3c1e6808d00422df43628b8316f601cc0ce852507b22fd400d817b0cb207ec111822104ca13cc361818902021f9c1e48170811b34a417882190ad6088c11084f30fd205c2039cb7f00e22e045be8b870ae200845bc85d1159e0baa038c02100362dec0308071170a14ac0ce826480e32e1c526802116fa006c1138b7f16f21744567825080432e0c5bd807300363f1c71a8d1306ca37dc06686390ee20a4c7058db9039a37fc709842f1d863b3441380210632099c3178837170e3d5c5268b39011a2e1411387d300e102367d5814300a63c647908ec31d9a209c5c082b11f360b82039cd1306ca37dc18c8ec31c6a099c06686390ee218bc1498e0b16f636e40e68dff1c2610bc7668827106e00845c0805305623f1c00d8f5716fa089c6d082b31e323c840468d2900e600945bd40739f5601cc00283cc80e32dec0bd82cd04422f84111835309e615f41f682d10d861f9c352819d0af601c40c68601014202542ae845680432e0c78c8b7b00362df47618e350526382c6fb8d1306ca36e40e68dff1c2610bc76680cd0c721dc4413831904ce18bc41b822104460d1c5c2852b00c20b345c38b7f00d600842f080af0f16067434587ab167205f452687b303b62a6c1d28aab0ef602c479087330ece0a8477182b31db6368c5c38195046102c60a18fab1f8e3d5c7cd825880432dec00d8b7d0442088c1a38b850a56018425c82cd16fe2de40108b7d16f22e1c0588b7f16f2214c2e88b7b170a14ac03084b9003608841118347059a089c279823908021b8c1df82d10d860c4c20985ab040a096c2eb8394816307cc5268b3904d500861a480b5094e008401b408d91762e1c59c8a4d16fe15c45bc85d110a62b3c1e0808d0e8a052c36f40a9970e098c257408787ba0ada00dc01b170901ce78c80e0809f0ba45c340499e463cb403585cb01d100d65bd82cd0ace1f2a00dcd1306ca2dec6dc81cd0d8e067c5be801b0cc60e8c5c38b7f1d8600d45c08ed9075e236c0a68f2d001637dc6ff834d02a2050c52680890a5a14d402487f5167602c4177837b05ca2e0c78c898b13da2c441ee8391018614e42f08e350d3617243b8832b1b46037417382b30b96018c7cd881704ee014c79081d3036e01740d38faa80932e0c76180351db22dec5be83a3170e006c5bf8b81029a002c68983651b7207343638df7069a37fc10a86ff0526382c7098a4d0112012471a842f1d9a014c1a183af033e14b429a879106620b342d385b71f5617840a18f2d07820f742bd807307462e1c5be8b7f170205341ee8e3502863cb468983891e32368c7e38f210566013a039cd29010e157c7e3807308460e9c78c804e810f15ec0568b7b059a06742be87390f0616b4227843b0a3a0a42039c4b70afa15ac09e813b0e3e06340fe851d0a1201ca027cf3503a60a8415c829b078901265be83a3170e006c5bf814d11b6198c5038b79009e214c5678691170603141e084b7059a02b43a287470bee1f04043403596f62df400d866307462e1c5bf8035109a1fac005837b029a012423e8117038900d65bd8b7d00360e8c5c38a4d01521fd43ed8b3b01620dec17286d7170626244c58405018615ec086857b069615f401a411783ca04ca02ec1431f8e0172086cb7b00c212cc1a5852b062e15f41f4810d0b1207bc1d582cb09d60b1a086c6a50df62dec29586f3031a13ac2ad83a10e75030e5bf8b79018617444298acf14d6206a054c34b16f614ac5be801b07462e1c5bf80a9033a1cac25e8061059a101c08b8981029a1e5c5c1810d006d045e0fe81f9102a15f439c855f170615ec0098b91063e04c41e4410d880a0a3a074c4c70a26145415c83fa81530d2c5bd852b16fa006c33183a316fe281c5bc88530d221ddc5c184bd00c20b3403b80a916f60b345bc885316fe17445c38a4d140e05341ae8437028102a600980ad0b4e04e408d87b10692013e5bc83f716fe2b3c5be88530ba2198c1d18b87140e236c0f683830d7101265c3800b02b60ccc0748116807301245bf401b97060e8c5c38b7d0072006c59d80c08037043479683dd16fe)) (q (ReplayFast.packedGroup 6 0x83c1c4847d0919008e01186ea805b2dec166800b16fa04e45c38a4d001e198c254802d006a089c2d38565170a006c2878b83015a214c19f84b70782121404e857b0336201c022832707121a442fb8306808b169c5c1810d0b1605d40c481e905e6169201acb7d0f261d1c3d1402d96f60b34056827d02de1d6c5c2801b0a1e2e0c09c8b8700162df4007833f096e0f04242809d033610b430984170312063405c8045041e0dcc1c4847d0059003e5bd82cd17062e1400d841d16f212140cd85db001e089c2d3841f05fa06340ba81e900c9003e00d8b7b16f2066c5c18b850af612141e0857d033a10742878139170e293401a838703ee0ad40074035970612141e0807d05fa137c3c1400f82de2e0c5c2801b059a07c42d3851d044208bc0e88640801700d45be8b7b0016012442982cd170a15f409c8b870fea075c59d8a4d0286344c1b28df7019a006c19f8f571c6a3cb425a87bb1b722e0c78c8405162e34a4007810107ba1214336805d069a052423f85fd0af63eac3b8859310da202c17c8d3f08463e6c038852f0f6e11942aa80dd037205fc073871d0d7a172c181852b00ee027c320404980362dec5bc819b170a107405684b7006a2df409c8b870fea075c59d8a4d067e12d45c18405090a027403e847f0c4a04440248aad1016053a024cb8500362de4287841d170612143e983df070e01f201acb7d16f6002c0a18d1306ca37dc18c80cd00362e1419f8f571c6a3cb4705863905261dc414b8b8307ba0f04242847f059a012442980a5098610bc2978f190f6e00d429580c502de169c11383f0818b2df45bd800b1e3238d41498e0b1bee0294261842f1a260d9406686390ee22e0c1ee8f2d1eae00947d5801b0286121409c8319052e14bc3db80351f3611942aa80dd037205fc073871d0d7a172c14e80e100c2176c25b82cd06d603145c28b7b1eae2df400581431c6a344c1b28df7019a18e43b88b8300360cfc242866d0526382c05284c3085e0f747968319052e14bc78c87b7006a14ac2ed84b701f60f2403b87a50622038a062cd2902ee108c6dc40359e3200947d5813906063e6c01a40a59a2604046dc4049970a006c5c1857b02722e1c5bd8025096e0b3424283c1149a2de420e819d0092004c29580610546060c2208095014a14f422384c51002089c17d811e8093006c689836516fa2dec0058df7019a18e418c8e350ee20a5c1498e0b1b46097c261842f0a5e2e0c76c822b018a2de40128fab02720f740a18f571e5a3e6c232855501ba06e40bf80e70e3a1af42e580c30ba60122034c74f05ae0414069806882831dfc2ac80dd028206e201ac03508ca1af42aa871d01ba06e4073817e828305fc0a180e68277174c08d41398afe2e1201bc01b170a2e0419b87f506f60b3401b41318e3a039a096c1071071034e16b80190559031679683dd018a0e7c06940878a2a0e2c043411f8b4e0f4a08ec16f05fe09f411385ec818b3b645c080c501a61e3c2f340c39db22e043a880c282370f1c11b41179db208ea061c16b0f1e030a086c2a307621c8a081c24304323b3c0f0410186ca07345bd40e996f61c9410d40e79f7e1e7a070cecf104d03767e3818081a71e4429c40c58a6e14e2061c46d0b5d023616a8b7a80e301c404640b784d62e1a058c11f16f9003e00780d28087010c5bd400d803e0032038c071036102be0388db9084606c45bd87870bf6057a051c17d0d4d00166898da10566382c6fb8004814315c43de407d8bb6118203ccb87130a29541e8407385e60faa038c14716f501be361866680bb006c19f8b7b090a0f0419e866d0e3215ec2c9810280a712f403083370ac500865bc8b7b0d4a10740c6401b80422e1c112801a8043014c59c8b7d004203045c2405380422df40058b7a80932dec6dc807080732df41cb40359e5a0f742e54021970a00842bf8b8680432e145be807316f6006c5bf802117060f7478c8b81075e3b647968d1306ca37dc18c80cd1d8636e40e68dff069a14b429a83910a723f1c01c85e1006a3eac0a18a4d00922cec155806f1b460acc18080dd0b9638d440b80531e42074c15c85550a8a0172037c06f0cc62dfc46d8a070ba2214c56781ec809301cc5c0806f16fe02240a1802117060f747968f19075e3b647618d1306ca37dc18c80cd16f607341a6852d0a6a0e4429c8dff16fa054433188db140e006c1138e0b042a08941498e131c6a10bc0298049079a0a841598da30ba2214c567833900961024073869102da262c1bc80a8806b00845c18b7d00720f0425b86fb006900e60398b7b00de006c113837b16fe198c5c088db140e2de42e88853159e0fdc01c82cd018a07b40ac83d702a61c3c4c584c913ea1f54491891f0c020d8a039cb8516f601cc5bc806f0036089c1bd802117062dec03082cd014101ce5be8b7b00de006c113837b0a56198c03084bd16fe281c2e8885307ee0b34204804b0d420fc40c9898b0d6601f41a880a3006e236c01c892713e901be5c2802117062dec0378b81078214ac259801b044601e403082cd062202d414f821104d2184a037cb850afe00840398f1900de2dfc71a8d1306ca37dc0668b7b1b7207341a68771075e3b6418c8ec304ce14d41c88b8302863eac05b407380422e0c5c2801b00e600845c183dd1e5a3c6468983651bee0c64761806f170a) (q (ReplayFast.packedGroup 6 0x404485b303122dfc290820f00f610ec28382090aa502161ab85eb005d00fe5c18489010e2df4036805b0ff6089c00b8b79010a00cc03f8b7f0bb60a8c01f408580da00f45c1848900b6089c0438b7d002e2de405c806d010e2e0c2a8854f0782025c244805b044e15f4045847b000202242d9818916fe148403d85db010a10ec1008209054605842a9819707b6037c1b840b986ae01fc5bf85db054600fa055c3f505ee031c2f5802e807f16b4056403d97060f04244808716fa01b402d87fb0ffa089c2bf8191007e15cc1ab8033015610142a7855107a202242d98b7f0a4200f42ed843b0a0e0b3c0c240ab9706025c2d983f480b701b4526857f010e2df4036801716f2010441080ab0b4e0a340b780ad04fe15a4103805b13121ee2055c57f0f862e0c1e0848908e602b421a82d9024a0f2433840a581960b64090408780da15fc5be87f5002e2de459d80a91312262c1eb81bc80db15fc5c3405789122e0a028c2270fea0d5c2d3818d01122e0c5bf84890bb5011e1ab8b868083198c5be401796fa2dec00b857f170d00fe0688050802f2e0c00b8477008e00fc15d80970912032c25b80ad008210d405682cd00920aec04b82a307ca06340b2811d080a0922023c03f17061fd459d847700ca012415d8b83012e1224065804107f20bf40b2824a803f02943d94017802e08941138344802f005c2bf88bb007e2e1c1a28981009a1fec3fe835702ba16cc1394017807e005c5c0852b00ae032c05e8061059a1ac40c14017803e00fc02482bb002e2e04036803f008e122c287834b0576021c0958b82810f067418f81cb02ca1e2c0c6406d96fe02ac5268981167228d42bf86ad00b61efa00fc4050afe00760438b86802f005c00e801f00d902ae2bf8b86807f006c0058043067e15fc5c38a4d167226045bd8b7d068a0f445c18227080a1214147803f015614ac0ce89810a1e01340a683570ed616cc18f836f06fa101a055c52b067e12e405e867d00c20b341ce8182807f15fc5c38a4d00162ce44c08b7d07a210145c18043068a089c3ed828f003612145bd850f067e2e04026814d06ae00042d9820f06d200fc05583c1170502ae14a818d02de0b340568808810b02145c140a58a560eea04fc53d01ae18ca04dc981170d021e4c087968103293433b407197061214406880f078201f2037cb87092e0954113805d8ad22cec161405b970e262c3fe84ae80a72e1c526803309121f0424b85b30e61013e5bd8b85009e1fd402e805300b50176005857f0689016e03084bd0f01013e25c805b039e2e141a5857f009e2e1402d81cf0ffd013e00d800b069e013a02dcb850fea2cec1a5805b069601742bf84b9069614ac03087f50b26013c2df8985069e1024040808316f2080c0fb850f038d017600583c10615016e00d857f0e2e0f64054405380a6195400d861116f205940fb81c880a71fd4024809700a621ac337805b16760174032ca4d0fa50176146824902ca02c45bc4053970a1224024809710d61fd459d87ff0782073c2be857b00b6012c5bc838702ca293428487d300a60fe202dc2bf09ed014e152824880a30d540d48050809304dc5be404583b2104a021cb7d00862e1c0058b3901822e12021c57f170900e607e80f300160fbc31b4037824e1ca439a40358ea200b608d87490e9d008e5c18f190e9e021a00cc019170900860558240801f1b4c096400b970a006c09c8b8700162e0419b84bd17062dec2958799091e0e4c188800f16762df43fa8361149a1f4c230801d00422e0c09c8b8700362df40078b3b0fea0d845c2800b17022dec29583370f3212f41c98a4d0fa61184247831100c2143c0ce81f702ca071c322833501c6080c021402196f2214c01b833501c6073c0b483f0801f002c5c0801b170a12f419b8b7b0cfa04e45c38a4d001e008410e82cd091e14ac1c980610f322e0c2548023044e0dec01a80830c3d008e16687430b4e159420a818d08c20f2409785510451003e005801b17022dec25e8b85066e123c1888b790a561e641c98061059a003c0c14021815a2dec166800b1702006c5c284bd066e19f41cd8399091e0c445c1833501c615f42bd80d502ea0a441f6828680330cdc291806e801f02b4166819b07da20240ba823e80172e1400d8b7d02722e1c005800f009e262c4c485c916f2143c3fa8b7b06f610745268b3b096a2c5c2028b830dae0bbc33184850af627a43ae807d0bb600841c381f70aea0afc15a85010d421a7c17c809b02fa14f432c843b087e127a007cb7b059a002c5be8139170e00e4526800f0cc612a40228035044e169c0128db917060f747968f191a260d946fb80cd0c720c6471a8771052e0a4c705802d1b42097c261842f0a5e1edc7d5809d00b6203c00c813d0092017400b8b85003614ac02980770622008a02ec0e101863b6408b85cb1e6a074c15c814103be144c11e850d1a520e24762405b80362e0c24285db07822dec166800b16fa04e45c38a4d001e198c2548045006a089c2d387fd015a0bf4381818d0a4207a40ba82f700ca064406340499c6a344c40782a1056636e2022cb7b059a02b413e816f0eb62e0c09c8b8700162df40078b8500360cfc2be84b70782121404e8613082e10cc0c6843b087e0154011801105e60114283850b07b60a4409a82830c8e0e2402d404596fa) (ReplayFast.packedGroup 6 0x2bc14982611c6a10bc762806b013237dc0c382970a5e038c51f88bb00362e0c2428b85067e143c0738b7b09ca106c00380ef09b2138c00680d880eb2e04295806117022dec20381f900ea181c25583fe817f16542ce401981722e143c58b7b033a039c00d80ef00321364271800d822200340c640079db22e142be804301720a4c0578e35085e006c19f8b7b0bc23c645c18db90c2e37dc68980e9006a030415083a9075a108c03a82b5000e042c33640998016010c6fb80cd030e02e431c80af0526098414b8e35085e14bc071801b170a0cfc0738b7b00da1e2430180ef017e3b640748aad155603040888278811f2e14073804301720a4c0578e35085e033431c826100163c64047801b170612142ed8b7b170a14ac5c18043051e067418f840700c1023e181808f1dde026476c80c101d21af47cd8df7030e0a5c29780e308ca2df403680fb016e006c19f865516f617840ce8db91c16185c68980ef024614943c484e30fde041411e84231b460a84052850d01423b12060c04301720a4c0578e35085e01b400580fb16fa02dc32a8f191c1637dc68980c081332e0c021828f00362e145c0878b090a03dc5bd8b85170214ac0ce8111013103de2ed818c80330064077408f970a15ec0058b830172010c1478df7019a061c31c80af0526098414b8e35085e14bc03680fb16fa02dc00d8b850caa039c78c8e0b1a2604e42be83b1049a023c07b8b7b00da002c0888aad022a0b4c26d80be822b2e145bd819d03ee1eac203811481ef03dc1538ed90606038c09d801b170a0cfc5bd80d9033504ee07780c101d104e65c18043051e2e145bd819d00362e0429582c50f560b32060c0350e9e174c2f3863d01823b12092c06d001603ec03c80470249030605280a081772e0c5c2800b003a01340608405008e0bdc1fa8001017504de5bd82cc80d337dc034803481f703ec16e406f81f601ba040c0fb0101013e07d804e803b03ec00e413581f60072063c0fb018d048e07d812281af03ec06b411d81f604745c340a181f6028203cc0fb00f104c607d8151170d02a607d80a8816f03ec05b40d581f60352062c0fb018904be07d8618825b03ec1a2405f81f6017a061c0fb018504ae07d87da801303ec004404d81f60132044c0fb0111049607d8812824303ec1e840c181f6030205fc0fb017d047e07d86e8823303ec36b40ab81f602aa052c0fb014900a607d8028821f03ec397404781f6011a049c0fb0125026e07d809a810f03ec043408581f6021207fc0fb063901ee07d807a81f303ec10f406d81f601b2079c0fb0969017607d805c817303ec0058b83078203c400d848500da0b745c28b7b100e2df418e886b018613dc3ee88350fbe02e2078c65516f902e615f841d01e20632051c0fb001622ec03682dd017e028c54d40af815e010c6fb80b91b4603cc07d8d290fba382a079c0f9098502e605c80431bee344c12f8b7b1b72178407940f986ea2dea05cc0fb015e34a40218df71a262de46d0825f09861f7470540af808637dc6898db9015e04042618e0b009703ec5bd82cd170a2df418e801b033234fc69e86ef0b2a002c19f801f00da0b740548619017203ec5c28b7d00da002c30c831d00361c84393880b08f218ac27b804b0b260afc07840b9953614940bd810f01f62e1400d833f001603e407f80b8821f069c1c081ab16f20db43d641098212058a086c63d0275041e1a480b4820b2dec69485ff021e193206ecdf71c160a4c06e40e987162e0a007cdb901d22de46d1800e81fb36e415981eb1b4103ee2bf8b84801f2dec6dc85e1001d03ce159810681e32de40b2878c81df3e6c35e827700b73eac7cd814300b5039e00b8f5681c73c645c183dd0289037e70584dc81bb130c06e40db8442036a059cb7f17060bd43f980b281bb38d421740db85da0fb2037c2fd031a14f403740cf82f613a4142405197020cdc02840078516001a02dc5550262033c02d80dc81af04645c340058086001206ac0c70309027e396809e80cb152c0328b8681a7294436640d1879e034202fc05f0d59022604480ee805b00b408b4035806a045a068c2f70a41033e06781b8819b010c6fb8d1306ca0332067c05b02fd02060408b86809f013c5c340c796762e1a050c0a1170d03162b88b868187100c5c3400980122e1a026c04d170d03060638b86817f10845c340b9869e2e1a055c661170d02962548b86805300a45c3409393122e1a044ca59170d021e4c58b86810b261c5c3407b8ffa2e1a036ca4d170d017e52d8b8680bb1fec5c3405b8afe2e1202bc79d09120fcc06d80bf0729014e0ba8b7a80a30b1434b403f96f601dc166805e807b04345bf4033844e08941a2402f80da010400b8b79010e2df402d82270ffa1fec2d1802f019612dc16682df057a06bc2d38063014a015c02880cf16fe176a017cb83078212240438b7d00da016c3fd87fd0b46089c020801716f200bc0d6875d01260b0c02e840505ee159c52680c7010203c43a385c0805f2e0c1e0809709122df4036805b0ff61ff42d1801716f202ac5c18b7d00da016c3fd87fd0b4615fc00b8b79006615a402985eb005d00ce036808716fa005c5bc8b830aa200f41e080970912016c3fd87fd0b46089c2be808b08f600fc03d801716f201b45be805b0ff61ff42d180330bd600ba03dc0851706)))) (q (q (ReplayFast.packedGroup 6 0x38401b80e9006a045c016811b1db6018403b8ec5018a174456783d71036104c0ab870b03b211e40c581030322203c05382fd03d100460218df7019a344c6dc8101170a38d40a4834d0ee214bc5bd8003059a2e0c04e82931e32006c19f8d2916f2368c31e819b0bc2067406c85d301c200dc07180ef01d200d408b802d1db601841ea81030146003e5558478801b3d5c0218df7019a344c6dc8101069a2e1471a87710292000c5be8f19170634a40068b79001e14bc00880e1006e006407186a5009e045c07480ee80332e140068b7b16fa006c20e806d001603ec07f80c302322e0c242807c80232dec0068b790bc2368c71a8db9000634a40218d1300960eda006cb7d00da002c09780ff01f602dc18287ae80132dec0018b8500ee12e405384a7015a1282003c00b01121eb2001c0430172344c6dc81010006368415980dd019a18e4057829304c2002c78c800d0606382c5bc8b851c6a3b645be806d01f602dc5c0800900ba028476285e700d203a4003885300360cfc6fb8187052e14bc0718b8316f60b3404e80190002004400a82f30796011c1eb804d0a663d5c077852502f61344184820d0b0e0a8c0674019970602745bd8b85016a02e45bd82cd0086344c6dc81010006368415980dd019a18e4057829304c2002c78c800d0606382c5bc8e351db22df403680fb016e2e04004805d01423b142f3806901d2001c00d8b83090a37dc0c382970a5e038c1e080250b4e03bc7ab8135009a13ec2028a6300fa0154051400d808602e46898db90202000c6d082b301ba2de40058f1917062dec6fb806d01f62e1400d800d00322df471a8009016e01740508ec502360a84166809d00c200845c18b85013a006c039803e804300840018b791a2636e46d082b3008637dc05c8b851c6a040406e801900163c645be806d01f602dc006800900ba0284762811b0542372c2be801b170612142bd8b7b05e60f2c1008520804302d40518aa9155a024200cc00d008637dc0668187017218e4057829304c20a5c6898db90202000c06e852f16f2002c78c8b8316f601b407d801b090a2df400480b700ba0284762806b01c603a400c82cd00c200845c18b8500361f84200402181de3d5c09a80bb009a13ec53180a280330f045c1400d808637dc0668187017218e4057829304c20a5c6898db9020203742978f9b1e323b6c09380e3001a1da40108465003100860068edb16f62e14295801b073e0cdc02180b91a2636e408080dd1e322e0c3a785e71d8a01dc04e8061097211d41e582d1016a0c8c26b4019801a1da402180cd017218e4057829304c2344c6dc810101ba3c6476d812701d21af402d800d17062e141e58400801b002c07d8b85001a01e4202800100362e0c2428b7b0a560cdc03b82cd013a018425c867d0dd602d4203808306b21a62006c00b0172000c5bd8b7d16f201b407d80b707ae1ea4003801902f6008400640198016010c6fb80cd030e02e431c80af0526098414b8d131b7204040018da1056603742978f191db6049c0718f9b00360e7c00c80e904ee2df45bc806d01f602dc32a80a51c6a03bc02d8f57013628d409a87bf080a3b142f380230ef201c4150401980062de45be806d001603ec05b83d70a06002402386551c6a010c05c8d131b72040406e8f1916f60a4c00d874f006a179c0028ec501da16a435988f306ed00360018b79170a2df400480470b8a0644036800b01f602dc1eb885316f614ac00d8337170601cc36180b5031204242cb400980da002c07d8b7d016e19540018b7901121022003c06d001603ec05b865500062de411380890f71000e0038b85001603ec0018227015215f400d8b83090a15ec036811901e20224042840900ca08845bd819d0a1e00c416680610f6a036c321868b012a08b411984550075001e5c280e70016010c6fb80cd030e02e431c80af0526098414b80031c6a10bc2978f191a26382c11380fb015203c40448085081218f42e980e1006e038c00d822104460b6c5bd811701d203bc06c819a80072dec5c2819d00362e0c19f808f0a9e15442be807516fa023c202812500da002c07d80c30caa28fc2f580070b8e126446e88310072003400c813100122e145bd819d0b2a055409b800303fe1ed200ccb8516f606740f582cd00c2028a006c06d00360b9c07a80be800f2df40478405024a17ac0058a3f1176006c5c18485032201b407d812107b201e40218df7019a061c05c8639015e0a4c13082971c6a10bc29780b7170a0cfc5bd85e1033a143c0738f9b1e3236e470586171a263b14059806b01c6119400383d70226368c31e84f90ba6133408d80e90d7a03bc00c812309c61fbc082823c800f006c5c2850f16fa002c19f806d01f6023c20281251706007424285eb008637dc0668187017218e4057829304c20a5c71a842f0a5e3c64762806b01c615442be812107b202cc01e81910a9e2dec0ce80e7001a0b4c2668007008637dc0668187017218e4057829304c20a5c217852f1e3201ac07185eb0322382c6898019126a03a41f1810c800f001c077817b09c61972006c00b008637dc0668187017218e4057829304c20a5c71a842f0a5e3c64762806b01c62dec2f08b85033a382c0368d13013213fc006801901d2046c2e982a10c7a03f40308503055e03e2006c00b1e32010c06680b90c72) (ReplayFast.packedGroup 5 0x45c0852b011612cc0834009800200bc5c240078002001c07f80c70152021c04983d700062dfc5c280d3021e0b340b38009000e03fc05840098012000403184bd015a1a0a004c02f1701001e5c2801716f1000e0008b830936000c0178b84800b000402480e5048e0352001c001170201841668003170a03245be83370a561b6c25e879906920a8c1f68b8307ca001c0284003970a000c0024007809e169a002c00117022e0c06483c300ed000e0008b7d0006031c07f806d0c6603ca001c001059a2e045c18b850a420cdc2958633015a1e6408e82fc8003006c5c28003067e2dec5be8b83090a000400b847d08e62de41668853000a000c5bd8b7d0016000400e840500da03ec08f82270cc60b34095847308fa017c23b809b016e006c51885a3015a27d401582ff0d0d00165c080bd026619f40308009035613f42eb82f30d760112000cf57008637dc0668d131b7204041a68b851c6a1dc40a4800316f63c645c1801b067e34a400680df013a0b3429780190002066c2f0819d01b203bc0718127006e0c0c76d80e100c20f5415080a3001e108a000cf5700321af40218df7019a344c6dc8101170a38d40a4834d0ee2003406f852f16f6000c1498f191a520014070803701c60ae400084f300b500067ab80190006010c5bd8df7019a344c6dc81011c6a05241a68771001a037c2978f19052634a400280e1006e038c166800b00362e0c242800102de0a3400383cb05e610342904007970a2dec5c1809d031202d40b084d301dd00067ab80190d7a000c0218b7b1bee03346898db9020238d40a4834d0ee2003406f852f1e320a4c694800501c200dc07182b9059a2e0c04e801f170a010c5be8e0b1bee344c6dc81011c6a037c008801b1706121419f83cb000211fc052400180862df4036800b01f602dc7058df71a2636e40808e3501be004400083d710a6001c0c582270a66016c00d8b8516f62e0c1798015059a027419f852509a205ec184820d0b1d007e0c483ed00a6095c0774019970a000c0218b7b16fa3d5c0068e0b1bee344c6dc81011c6a037c0088853059a0a4c066834d0ee201b400580fb016e006c5c184851e3234a400c8b7b000600341668b8500862e0c04e8df71a2636e40808e3501be03341a687710036121478c800b067e007c694806d01f6066c2f0819d01b200845c28b7b033a178400d800303360b340218df71a2636e40808e3501be03341a687710afa15ec5c184851e3234a45548aad1556112408884230542038401b80e9022e14ac03b808d03d2029a010caa115360b4c0be821100c23b6418180e9006a0a842ed866d077a108a00ccda1000a)) (q (ReplayFast.packedGroup 3 0x2e0008b850f3600bc5c0400780022e140178b81000e002c030400780022e140178b811706004c0308001000e00245c2802f1702005c5bc8b830782122404b84b30a5615f4045847b0082000c5bf86970e0a0d2410b800f00022e140178b8109661c1410b801716f22e0c1e084890a56010400087450e8e043c04b800900062dfc03680ab00de011c006400f80da2b3c055800f009205bc008800105821634166812880230cec0c48191008e0032007c2fd031a01bc068853d035a27a44f8813f0102035a006c821010500260048b81096600345c2800917020d2c02c852b07fe019c203400d80122e0402c8b850017) (q (ReplayFast.packedGroup 2 0x2c024801716f200cc344866f01360024202800500021014003800316fe2e1400b8b79170612241a5852b00660124344800902ce018c00682a3013e11bc02b4005800a00045c184890782027a002c2a3049e0afc014800500f6009a007cb81018a01fc023812c800b0014054400d8002093c0f182bf01d5) (ReplayFast.packedGroup 1 0x600045c18b850ee60004065400396fa2dec5c2800700062dfc005801716f2003c003801d0002000c5c2800716fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004a0001000000000400020000000080000100880000004a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004a0001000000000400020000000080000100880000004a0000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004a0001000000000400020000000080000100880000004a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 58, 87, 91, 100, 123, 157, 174, 212, 229, 231, 234, 250] 0x40004a0001000000000400020000000080000100880000004a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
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
    exact (j7.mp hpred)
