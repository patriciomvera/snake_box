import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae31c61847)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12689c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13e2744d893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234466851)) (.fork (leaf 0xf61ac2582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5d03a)) (.fork (leaf 0x1822844f89d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23a473869)) (.fork (leaf 0x15623c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e88c)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb155b2b4)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e00260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a22c448889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd159b244)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446688d)) (.fork (leaf 0xd619c31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc33857) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3945a8a5)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x15222414809)) (.fork (leaf 0x14227448821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x120890)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc778df)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c638a7)) (.fork (leaf 0x20220430841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb956b236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce12423843) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd85a9248)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0x10aa13) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10716d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c48821) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19a2b44888d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21c434867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021f43a86d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb5563234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23646b899)) (.fork (leaf 0xf61dc39833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd4da2246)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c31847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e43a869) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394668c5)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ea35469855)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x11518f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcd593242)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3184b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19224444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d80a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb035e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1111c7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ea1d42a835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15a2744688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de37c678c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeadce252))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x104a07) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb355f2bc)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7a0d416825)) (.fork (leaf 0x1101a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd2d9e33a)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0x128820))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744a88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcb58f240)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61b43582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc78881)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14624c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbc5712e0)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12581a)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d236464889)) (.fork (leaf 0x1021842c821) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc33857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc758730c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f81f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239c53867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61dc39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x107145) (leaf 0x720dc1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd65a5348)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021c436831) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcf597242)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x4e01c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x11e23445883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc05792f0)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x101147) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722844c889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c63847)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d42a835) (leaf 0x110619268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622b454831) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x73066)) (.fork (leaf 0x14227c4e821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc357f23c)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3446784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb255d2b8)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x131832))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3746688d)) (.fork (leaf 0xe619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x17a2ec568ab)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e23c4580f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xca58d240)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61b435863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1de39c53867)) (.fork (leaf 0x14622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xba56d236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b45588b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd95ab248)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0x1021842e821) (leaf 0x12781e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39867) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3b4758ab)) (.fork (leaf 0x19a2744680d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1be2844f88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc31833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1121ef)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a88d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c678c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c436869) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224447889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xce595242)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e234467891)) (.fork (leaf 0xf61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19226444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbf57723a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2b45288d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdc5b1360)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf21dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21a433849) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3a473867)) (.fork (leaf 0x1021f43d875) (leaf 0x11de34270))) (.fork (.fork (leaf 0x104151) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x123896)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x116a2b)) (.fork (leaf 0x106a0b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10813f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11018f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121812)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc60881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbd5732e4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b45582d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdb5af24a)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ee1dc39867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1be36c4f89b)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12222408809)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10f18d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1b435863) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x20220438861) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb8569236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x124898)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021c428831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10210418821) (leaf 0x4207c0e81b)) (.fork (leaf 0x1131a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da394668ad)) (.fork (leaf 0x16228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x122894)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x5702e)) (.fork (leaf 0x14227c4e899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e23a473869)) (.fork (leaf 0x15623445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc157b2f4)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xdd5b3364)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe17c2d857) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0x1ea1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6704e)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc3585b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb1d5c2b6)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be35c63857)) (.fork (leaf 0xf61d439863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd1d9c244)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3346288d)) (.fork (leaf 0xd619c31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x19222424809)) (.fork (leaf 0x1822844e821) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc9d8c240)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac3184b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13e25c4781f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de39c63867)) (.fork (leaf 0x12622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd8daa248)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0x1021842e851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc35867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10e1e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc658523e)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3a473867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x107607262))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd55a3246)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd219c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021e42c839) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12223c46889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xcdd94242)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11d88a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45582d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e634c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b124a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1151c7)) (.fork (leaf 0xbe15c2781f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1151d1)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x108139) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc4581300)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10c17b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x11a804)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x15a29416825)) (.fork (leaf 0x15229c52889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x123816)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31823) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13683c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xde13c1780f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10d18f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc70881)) (.fork (leaf 0x1be27c4781f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12589a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10218428821) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2ec4f89b)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469853)) (.fork (leaf 0xfe1bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x18620c21803)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10e18d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc7d8830e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1be2844f81f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x2022043c871) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb7d68236)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0x109145) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1161ef)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x124818)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c434851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee15c1b817)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x122814)) (leaf 0x1141bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c72869)) (.fork (leaf 0x13623445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d439855) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xbe16c2781f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x79072)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2444688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f2fc)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1141f7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x102a03) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb2d5e2ba)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x14227c1081f)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd259d338)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619c31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744d895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1722dc5a8b3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13a2340e80d)) (.fork (leaf 0x15629451883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e27c4780f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcad8e240)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61b43584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc7e881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee39c63867)) (.fork (leaf 0x18622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbbd702de)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xd9dac248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d234464889)) (.fork (leaf 0x1021842c851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39857) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762d459833) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12620c09803)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19a2b44680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c63867)) (.fork (leaf 0x1021fc3b83f) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb6d66234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61dc39863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x103145) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1131ef)) (.fork (leaf 0x16a25449815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xd5da4346)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de39c678c7)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c436851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16224447889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xced96242)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x87)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1922a444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbfd782ee)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b44682d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744888d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021f43d86d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61dc39853) (leaf 0x106605262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c17827)) (.fork (leaf 0x1722a453889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd45a1246)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x103163) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e43b839) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1a2334648c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x10b13f) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11218f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x121892)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c460881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbdd742e6)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1422644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdbdb024a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da374688cd)) (.fork (leaf 0xe61ac33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c6789f)) (.fork (leaf 0xee1cc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da394568a5)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2444788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120810)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x20220438841) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8d6a236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61cc29833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd7da8248)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0x1a228448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd0d9a244)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5b036)) (.fork (leaf 0x14227c4e891) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11e80c)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1d439855) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12681c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x140c54340838ce6020c0e6c67f016d072e3d4829714f507263248a78838f29ec0ce8a7b02be077c0e241bd885610a405841bb950605e419b41b990fa221c05b40838ce6020c33741b79d1a25ec74741b5935a266a0d9c449159e110a0d8c6a30d4a2a4a016ca7d150605fc2528163065a0744021802d0169050e4568142835f22ac47241ad8c0e23b20d5c60b115a23920d4c76b0eca2a4a0b5c49d02d5068e54087c30e421e3a0d0c7a50f15065e099882a832b0cc45414193996a332a0c4c91f11d905ae177833880732c3433c4037806e00e4001818914f22a0453d89b502d5062653c8a7b031223ec4da86070c8a19f44158829165e02da0abca2302ad06462e5814682a329f40a88acf026d063e4b58b3712dd052e0a5882a818b3b040628ec2831b23ec0a7418b9c2a0ed470b41898f4a2a020c3c35309e106166f58dfc818739540618e5682fb3b8c0be41838eae29fa0c0ca810c221e3a0bfca83094a0cc2063c0c71dd905f60638eea82f725d44b98a9282f324ac2068a8282ef28ac50f8a9282eb13dc56d84ec82e325b4542416f94f21e94302864482d729ec3d286e1012105a651587c714c9024653d86fd01221bea0b3c6010b91059628084f282c729f42528136818f3b9c0638ee882bb23ec303892311cd05663378b150ce1055e5178a9282a71c9c39280b282a3076c53e414f8c0e053648f88e68297219c4348a9281df03bc542414994f21e9409d4147915a1c9c30585c8828b29fc3908a330e99050e45580b282830cd4541413f818e14d209ec4f1150d04ee53c88fb0c22190a09cc3b3075e02d209bc1d514f904d64fd8a86826721ac43280b68263191c53c412f86da0dac058412d9e123c62076c0ed1ac504ae0768d60825303b46af412781da3572092c0ed1ab503360668c768247033463a4121819a31ca08fc0cd18e104760668c6e81b30364634411981b2319a08bc0d918c9045606c8c628227036463040dd81ba312a088c0dd1891043606e8c4682170374622410981ba310a083c0e717c904160738be28207039c5f0410181ce2f7a07fc077178503860708bb281fb03845d840e381c62e92074c0e31745034e5ca80e901a62e1a07dc0e9170503e6401896881ef0d9c05840f585de0cb2079c7e712ee24fa078cd751aee03be40282f1150503b66ab80011ab103ae0e88a7c81cb2eec04c8bbc81bf17ac53f40dd987e02f462040d998ba317c068ca7d02f629fc3628a84819f31345658c4e819b31ac0608c6c80f3042460a400b8016309460a80cb0016036c0738c2500f22f545f28bf70016309c6068bfe81972fa45618bea80f330545e58ab91799002e075807901ce2f9c06d8bd901ca2f240708bb9019e033406880d901ba032c0058f171e2a2d22005c00b16ad032e0658b6481bb03745b740d981b22df2068c0d1171903360668b9c819f037c5d5407981ce036c03b80e101c62fec5fe8beb17ca2f545eb8bcd178a2ecc5d280ed01a6033c5c28b8717022dd403c8b7281db2e5432e8b9081d730445ff40e981d22dc405c8b7281d3033c5ba40e797b602fc5ee40db80ee03945e3407781ce03a406d80d3019e2e5c5cc8b91170a2e1c5c08b7500ee2dca074c0e3174d039e0708bb481cb039407180df175103960708bb681c72e7c0018ba081c32eb405d8bae81bf033406d8b9a819b03440668b8a81a303640688b7a81b3037406c8b6c81bb037406f8f151e262d1a06fc00b16a903760658b6281b703340698b88819b03440668b7881a303640688b6a81b3036406d8f131e222d1206dc00b16a503660658b6081a703340678b76819b03440668b6881a303440698f111e1e2d0a069c00b16a103460658b5e819f03345b380cf01a23c347858b3e81a3002c5a640cf81962d6a066c0cd019e3c3c7868b40819f002c5a740cd96ba032e53a8b58801729c45a5400980122c1400540c980122c0c00540c780122c0400540c580122bfc00540c380122be4005400780122b840054005800a2a8c00340c1800a2a8400340bf800a2a7c0034003800a2a74003400180022a6c00140bd80022a6400140bb80022a5c00140b980022a5400140b794ee29cc54740b594ea29c454640b394e629dc54540b194e229d454440af801629bc00440ad801629b400440ab94c2002a054ca5d0015029652d800a81472924005409f93c2002a04ec811000d026e4078006812f203400340938dae001a048c6d3000d02363688006811717dc00340898bea001a043c5f1000d020e2f78006810317b4003407f8b8a000a03ec5c1000d01ee2dd800680f315ec00140778af2000a03ac0070aea0012038c0070ae60012037c0070ae20012036c0070ade0012035c0070ada0012034c0030ad60002033c0030ace0002032c0030ac60002031c0090ab6002a030c4b70011017e20b800880bb104c004405b861a0012029c30900090136183800480930c14002404385fa0012020c2fb000900fe15a8008807b064c002403b8322001201ac18d000900c60c48004805f061c002402d830a0012015c14f000100a60628004804f02e40024025816e0012011c0b3000900860388004803f01ac002401d80ca001200dc063000900660028023000d005e0028021000d0056002801f000d004e002801b000d00460028019000d003e00080150005003600080110005) (ReplayFast.packedGroup 6 0x8060c8828919e106460c8828719b5064608e82831999047608e8201196d0476084811d194504260898109191d03a605d85dd0321034e0698c1901d2082c618411381a6044c1018c1a818b031410242ab818a0aaa152c2a505550b3e7458e9c859b3a2474e42cb9d163a6a164ce891d350b1e7348e78858b39a473b42c39c7204aa160ce111c510afe7098e26857b384471342bb9bd637fa15ccdc31bb10ade6e28dd8856b37146ed4121824236b2076cd2701d90ace69480ec856333f4689400b8016330a157c00b1981034e15780d317e10abe5f68c06820f3bc408341239dde041a08ccef11de904467778ef48197032c65540fb819632a2005c0cb001632b2070c0fb1921032e15781110246046406580e118b10abe07d8c94855b03ec64941079de6041a063cee5018d081676a820485573b4c102422b9da208aa153cecf0455031675580c4854b3aa406242139d4e084a150cea5042507f675181fc841b3a840fe412b9c8e04aa094ce450251030e72180c3041a393a061c0c31cb50a7e70c829d9c060a6e6f782999bc20a4e6e582919b6a08760788d9e824335cc090411f9ae2047a08bcd6f022d083e6b5811481e3049410e820f1ad203c46bc420f841e361a10ecd911b2503b669c80ec821734dc08541019a6a0402108cd3101f904961478125042234bc10e8d3e842308446a6428f9a320a36681828b99da0a2666b828799920a0e6598201993e04760848c8a822730bc07441098416080408e811318a230b40844201840231f2105cc1704072fb460140e597020392096cb7f01c9041e096810704063bfa083c1071e0d04b6096820b04063bf2105c1071e0903160628ebf04163ad2062c0c51d91084e1098ebd04163aca109c0c51d8d07f60fe8ebb04163ac20fec0c51d8904ae095820d1ca504ae0618e5e825304a41068e508253030c72e4127824e0834726412781863962090c121024e03c46c04127841e363a090cd911b35047e08f812101e235fa090c20f1b19047e6c88d98822f045c08f80f11af9047e1078d8a822f36446cb4115822a045c0788d7a822f083c6c441159b223652076c0ed022a08746a3411584223552085c12b021608746a2410b8422354a080c129020208746a141018422354207ec12701fa08746a040fd8422353a07dc0fb0242032c62a811681f7080464040e981d2047c08a810b18a503a61008c7e81cb04040fe80e501fa03a407d821284ff00043fd87da842b02ec2e785c88193032452c41f5950a146410a4169800207d20b3c0bb02cd051e05d8146801300240b4427d874a2b9c1d3427b87522adc1d141c391ca2c7447541c194f6070456481c284f32a1c27a8af709e109de27b8a8684eb10fc54242738eaa29fa138c75114fd09be3a98a7e84db1d3c53f426b80021f6a134c9711509099e4b58a8484cb25a4542426392de2a12130c0c90aa5097e3218a7884bb191453c425b8f1e2a0212cc78b1501055600082ce817b02f40aa40b981821b62019c0b90065075e0eb8a7c84af112454241d383a629f2039c00300e507160e28a7a84ab02f43554253865e2a0a128c0c914b1093e19b8a82849b0cb4541424b93f62a1a124c00914c9091e4fa8a86848b1e44540424393fa2a1a120c9f7150d08fe2778a86847b02ec2e442298f1a2a02086c7891501040e00485588197043453c80cb186630a43428c2a81c72fa43108bea819708a40818c1517fe301406580e2837f06fc53d423191ee1844472422f86220c5c058422d81ae0354058416f94f2164c0b7421384262e4a081c103183908161028edc8457081476d42298206307a072c0e5177d07f60fe8bce844f2a0c17984ab0375089675b89c91d71021605d835d0109088e67f87631a01088667f87691a01087e417859514f1087669e81611a75086e6e3886d1b9108663a68a7e842f18743c4421585de11220ecc9af133505d60ec8a7c82c31f2454041058bd219ba07fc175150d039e1998a8281bb1b9c37480b281b702e42c140d982c21ae453d40cf935a20c2066c899112a02ca03cc3b1075a2a4203bcdc706923722005c0cf042a033406c80e118b6037408280ff001601dc06d80e7187630a461e8be917fe01e45f58c2b177a189c53c407997862f5c03c8beb1856193c5e6407997ca2f4c5f18bf9181a01e461040ff81fe2fcc5ff8c08820b2ffc0828c0d1846002c61e421584023212067cc99192e085464380cf191108560708c570232048c088c2011905038608882150206308c0708105181d085661c8103183a305461b8c2b158e30a2081c0e118122ffa071c0d317dd038606980ff17e9034e0818215042e0384071821301a5085e0728bc0842b07f45e8421384262e3c2d38b9084272a0c53e8b9100b22e3a108cd49000e352a107cd83000a3612106ce4902f2392a105ceaf137e3ab2102ced9039e3b5a101cef901923bea083cf0100123c0a082c0ff17f2041c0fe80db17a903fe082820301ca03fa101c1fd17a5080663c8a810dd631ea078cd7701e22a1417a8d7483ff29f40f1804b026d054e5438153028627d20fecbcb01be2f32042c08f010907ee47d858b105107e605f80b483ef23ec2c9882883eb0ba418882ce83e7180430180b283db24fc599894081ef0d8c07b41dd89e62a1a0edc2ef087d075637e8a7a83a31b8c54041cf941a)) (q (ReplayFast.packedGroup 6 0xa6c41843698c2a186405941e59506015c203824c83c307940f08a90860b03341c84249947609220f7c7c30c0a07ba163c0dd0f8618143ca42b181120f5a0f8c897056107ae0f581f102710b161c28ab3070d0ac650481d484870ac467b8ce8815323cc44b88ec81130974044825e814702a405141d5950e090459682428257371c4428dc8824f04ac093411782560b12080c101022d032e0658cbe824f0da4163411586d239d2061c0c31c3638ca072c127060a03940ea8114823f047c6d5436d823e36a2061c0c306d904a671b812887b312c453e4297852e29ec3da8a78801f003c1ec40f981f22a12169c2d3135a20c205ec19901790556188815487cb22ac17042e585ca2a0213fc89504fd0876156821c87c30d3c19643df936a027211fc421084602c20deca87037a08fa1eec58f105d0556210815487b738d409443d985ae05521ebc09d016d0f1e20383e883fb07f416243c387860f1c548405980b229f2011c023004a08e21eace1f07a70db471880c287a31e9411443cd930e3a3a1e5c71f0e3a02ca1a8c35514f10cde7358e6f1d0e0b3c15280c7066e05f4153835105410f2650b825083972a040e5822984522cac12c43c79b8e0ef46e443c59b6621546d8426b8fc609aa1e1cdc91b8e0d0c1e0c21b15050efe6e38aef1b910d1e1a1834715210ef643683471505091654087bd0f36096a086ca81021a2c5c12240f9938e03e2029c05301690ee653f8ce9044633cc68443b586b60eae28084f88747228445280b28737343c6748cf287330b7c13143959506039c571819485b7108416d439386460c2c05b439191ee23921c7c3691ce50e2e177827a87131294075438388b225ec542437f874a2b8c1d1437d87520b8c05a415b9502056c0d0402d80ae05fa010ca7d005a2a0c53e804f094a0654010816286f71c8451989fe86f31ffc135437594fa075c554817480c3184447d88e4805b015c016405f80be0184548414994f2164c0a441818302058409b43739466091a0e6c67d03990dc647d88e6867708d401a823880b7016c05a405980b2169c54141df94fa05b40ef81d68587240c4858a9281c3075464e8a7d14f632240f380e1194a32e20fec33b0585049e730833b024d04b609681fc841b04b410640c38676030a156c1d50559083e182820e822f0c1408b420383aa03941018d20823f0c1408f4121860a0482084c0e503aa0422065c1d5019503c60ea830501ca03c20c8c1d501ca0642100c1d501ca080207ec0e503aa0c1407e8de2841703940ea820a840b0754072820486df03940ea82031a35044e0ea80e50225034e0ea80e501a50a9609682a4818b04b406242ab825a0aaa109c12d04250a8609682a0858f398416342c59cc20b12094c33b025104ae19d8e3b02550db67308e6486d3398473343678c1218340594363921609421b0c0b101ee0bb6176839e85eb05e448f891b15060bbc1cf40ef85ea03ba1afca870e4228d4123435d85ee1c8453f435598561a1461443219bda062c19043519d2e3a640db8e7d1d01047607281d5193a04721a6c91711d90d2e6dd83459b3a36921a0cdd31b3a0a2a19ec0c7054e05f419b433592f6116c54242af88020d3c1cf4227894a12c40ddc9ad134103ee0dd822701dd002e0ea82af01f6326c1128335001503ee07d800a844b079c64341d5989a0364627412d844a2a140ea8a7c81cb039453c859502590cee71f8e3d121a29e219bcef7020d0cd607080ca8667185c2f1823c866305e448d83a8865f0b9c1d7827a8137026c131432d85de10041d442fd85fa29e2195c67d0bbe19e2041c0b70b42020a175c67d0bbe19d2023c037008e00ca0b3c5e302cd03264d880c8813b20ac04e882882ab0bac0aa409b81360992194c133016e1f9c4184327867e02d2192ce811d250c8e67f876d1a010c866fa831f9c12387a069cbff01a50c766d28dba83cf32bc0f38cb0863339bc74043178222048a186ccd519b90c2e67f87711a010c262568a7c860f0c5418780b0860b35943f68d668003000405843038fd6033a180ce0d1c45075675b84ad1d71024e09980b70fce033a03ec591105601f40ea408d8126023413942ff8fd601ee414807b10610bf62c7867f03910bee280823e85f3164c4de882885ef1464293824685e7270c178c9a71341028e0518a9285cb0434592825a81b7162c06d418f831e2a120adc6df0db602ca05ec15b02e602f2168c22d05a10b863f0826a83df1b843ca418383062c8c13741e983d207bc09c42df92ee25e405b41d1833a29ec0e881a085bb14040e7824084ff1f8c13f42db85da055216cc1df03c604e216bc427084a02c216ac1df03c602d2168c40507d106ce0d98a84853f0a5c0d141d98dc2076214ec319063602c214dcb0914f10a660c58e2283fb3a440fe42939cda39fa093ce631c82049a148cdf11c150a3e6f88e04851b37346f1428b9b4236da108cda11b79083e108820e8513341468d4191832233ba143ccd919dd0a0e66c8cf4823b047466541098212329a10ecc8d194d082e0848ca0824b32346504115822a0a7c7174115822a0a7470e4115822a0a6c7034115822a0a646f9411581fa0a4c6f240fd81e20a446e740f181e208746dc40f181e203f408a81251ad903c60788da281fb081407e828f1a650816101828d1a39080e100828b1a0d) (q (ReplayFast.packedGroup 6 0x9021b9ca870e420dca1dcc721048d06b61a782d0832723ec45181ac81931eac50280c88203044c1568ca508a604940c983b919aa0404674447184d602ca07bc401009e015407b805a88df2204237432786920c9a0cac1950086093212cc7a504b10cfe30881d083ab03bc425824c834f058423841238552040a03bc44f02460cfc03b842f081106965438a0903a900f60d381a4806300c401e837488e3034407540bd840e02f21c1ca850a320e0a237c885152509b61368271165629fa19cc24d067221b441843cd879a3a32236c517152108be1038209045d04163e18104834b0694058426980ae101c0f2886d067101164d6804484b3184412c417184d22c8c0b84443935a26821e1ca790b1e19fc12e4183830629fa125ca870e4228cc12542239baa03f20c8cbff14f230542218355024310241118120820f04840c882230811001e21880070785023610c808d04e5026e5418db104360242046c08704c6026c04680b6818f031c08344698bc619ba0c4c61d031104a670f812888cf10ec09441318f3604c2231c11f1b7d0f1e4908248845b08b41e340c1818206e20d8cc2b036230a2091cda71b3a0842088c111024505961a98164885b0bec57d82b2874b034c09242bb9baa1092159c35b02c9095638e86ad0d7e0952106ce711d023a6415080c5018e041c0be820d1d2a39ac149428b9b3a084203cc35300f20e92108c211089e10b410d8db30515048666a8ce9041d01c63d2807081b7180c06d411985660482076c0ed0241031e06381188223031c08840fd81fa0aea220c0fd1bf5109607e8df88197032c212410b9a4a042a211ccbb08450f262938a85148229fa0e4c1c914f1014e48d805285db0bb45404217842e2a020c3c441150d003e0c38a86801b003400741f383e62a0207cca850d8603e21b7c9090791066e0cd81990161083e1b7820e867b1eac3cd817a84073a5c766833c8203080c080428383260a0a0d6c91b03590c5e150820d062d0c7e18f812881c30384211442d9ba610b222bc9ad134107ce30287c308ad0736173827a839307340f981c8827f01e409f439f880a046c1cf44618f7e096a144c289041d085e3e1821688bf04547424289888e0a22226cc8914f629f464e81e7089911766dd844e88b70c240dd444b880a112a1ebca870a320f5a22ccd2302150cd674683351d1d115e384879f04b5115606e82ed87961f0c086412f8a3202c409782ec88a732e421141878a02061a228c12f001e02c2227cdd1085908562ee8214889b04940c94029840e08240584025804a00a41bf444b814e0e7a224c71f02cd08e6390810c846f08dc5648238888f064c14344319b8e37240958881152508ae2ef843082fb08ac0be433f9b8e0cfc6e442eb85d610b21c9c7eb07f90016217800507250ee666f83b88843040466f8d1f077333a41dc8cf30841111668f810080b70ea4013805a88872ffc53c8c1506aa064219ec2a10679007e53d81e3003e0702220c50d09fa0772102c205041d10fe2c7882a887b271c0dd443b9bee38240c58e1e851b187448f81ef91e623b2048c28b051901c639081ee80df01c4037408394f6164c4da809080df01bc04140f981f22a1221cc0dd068110de109833c862f03141158316868326b44d142eb9b66369c6dd834080df01bc03a818e81070bac0414435817e0b52038c06d00e2063a0b3c5d302cd10c603a8071039a19e458682ea885f33fc1408d00831f2a1416f8269031e1fd420ac6c1016d0f5e1b280fe81f328fc07c439b8d82063a17dca8706b60bea019c0370065036e2d180da862f031c0be8316854f0a9c0be40e5852e0962071c3d701c61054072433787360cda08ec41501c60472146c3d70519080e071841504050aee1eb82ba830b0f5c0c2410981c604220c8c0e3082a0642100c0e3082a0802105c0e304150816071841504090dbe071841506dd034e07180d2832710540c9400b882a002c6698ce6818f0e6c063417d873605f2216c3d71bcd109620a8cd08847105466740fd87ae37a2022c0dd134500e601c86748067011401940f1882a0f5c07180f1051a0efc07e433d87360aac19e44219a163354143441d817e06e220dc9af0dc2266a20cc91f11cd105e4d6899a877f36c41df8db2873729fc1cd8a851dbe2904770439b9dbe149c770428599f20e6a0f5c13303722a0c24e831305de1004127402d805a2a0a0f4c1e903d601e2140c285050202d20cfc19f14f910566628cc708272a043918a7e88230e3c742440d82720e02204c289041d100e54184a506260932089c0e3022629e21ffc36d1b7d0ff64d6894282270d5408942558dce09520a3c0df028e29fa050c3b3014209f21fdc1011a12347a1fcc03b01690e861cf8af107410fde19083d287b304e419783a5014202d2080c3d9020103961ec80e4841f0f64107410b87b2042a159c3d9056503b61ec80ec81e30f6407840fd87b203f21fac60711f623b2028c0d700a200ca1c1ca8505de07d4018827480a705e41988053004f0ea4013839e86af0d3c1ab88e4861b34341cd822306190cd61c1833501690fce6e38dc900ee0c9a1f8c03104ad0fb66e381b91b910fa654184ab00ae09320f8c1f1150d0f6669682971a55032e0658c9d19490f5e6ef83571bb90c261ec830907232a0c4e38a84870b183406d429b905a) (ReplayFast.packedGroup 6 0xf6200cc913084d005e00c80170781004e035806d07d90046008801307810f4e1f983d2866f1e0c47643219d9a0c841e98115066d0dfe1a9813906fd128e42c89a087a30f44541449b828623920f7c0cd03dd118e47d843e88c31654028442588c609c21a6cda5023e0efa034c3a300d10cf64de833c84ef2a1c28c841f04ed0d2e47d89ad01250b8647d8143031109c61a5842484df335423c41978dce266a044c089032d029e053808480d323ec1a64067950601a4033814305c1083608a8e85041909264e28248834f09bc0d3827088773a344c58e8e87e7380421d40278a32009a1e0c3f3078103f6111825301f9074630281d114f9108e302879b08c10a260928288877f0aec2128253877e36ea073c0e715d2094a045c84510610206040808b04d9044e0898423193a049223cc283050e0e92105cc1506aa082a234c91311de23b21ddc447044a04721dbca09112e0dea0e6c2d5039a078616a83b7077607820f4ca7d03d20dd2007ca870a32003a118c7c304b505d6066823082db1fac4798830826f29f40ba813702da012c09c43a599d2111a19ec59311f620aa0d1ca810c3a068a069c0d3084632741d24201867a29e2084c201021110966eb84248883375c22040fd9bae03f21b6cdd50881047e08f8dc0856b0db415a444586da3702085cd0b02150a1e68584448197032c670421d8196338a005c0cb0015047608e82868227044c10e42ad82260ab2069c0d30439006e00d8a7c889b2b3c54180f502e60c1a10cc219150d040e207810283b7076c542423b847629f20b1c16314f904f63088370802b005453e40d7827a2a1a019c0d7006501960338064887f246c1d188ec86f322841bc442791de239a210c8fb0286070a100c0d3055904861008120864723ec30884a2834f29f40b080d1034d083e1918a828243048410741038552145c29f810282fb0204045826e825b04b40be43219c020c820edc51903b5022653c8593011105be53c88fb02dd0e661cc8a84880f22ac17043ef94fa07840ce837487bb140409e8487083e13e2062c0c502210f4625580f4852b2a0437083d084c3141c14a83ef04c1058e02b8162802b067400c80150026127c24543d1950218441e843a99382269c4d14391827202d41c883a8838b0d4c0e243a78c6a11e207aca83080203d21c4c8ad11d9010e54181e50626101c02b804302fd0c4654182e906220932133c9ad0fc220a2125c267150904f60ee8afd027908ee0ce838882bf23ec0d5403594f6057c01a823a839f073c280824a8083010405a42e385c60e9a194c79b0f562a4a15bc059065502f621380bc856b0ad415b83bf1b7d0c8e02b84a5049906ce07081b3089a044c5ff412582260492185c8fb059f0c8c1858133826610fc194421f859e087a024c3dd10d6163c1674041808201241d44387994a114a1b4c36908d202ca173cd1508b106ce68a8420809b2a1405a813905ce0e1c02681b287230b9c171839088bb271c4d143df8b260f7a158ca810f86096a03eca7b136a01f2041ca831b62086c22e407d94f223ec2c9808300fa0ac21b1c7ab06c50eae64e8a7d14f6322424d417782ee2a4c50089fe84cf0b7c0b841c58a320eaa05bc2df016e1f9c1fe416784ce2a1201dc89902cd00d601a803b0389129e3f0836a86df1f9c1b542678d822a144bc8266867b0cf41b7817a8947239c59d88e4894326b44cd449b83ce0402236c9b508d912660a1806081b71ba406d433f867e2a0223ac309138e0e520d0ca810dc20682167cb3110550836167820c84670ebc1198138843300a421480fe810f09cc043821880430084541446d8dc2266a0b8c1711509006e00d816d0169103648f83f486370cec2064033863600ca1f4ca8308160bbc1f44135940204d2216c0d104310f5e1e4851904c909464838a1713761eac1284385950e107c2a183d686d70e1441842c78a1a11b2023c0470161074e39082c6807b00f423a407d80fa29ea03bc077150504c60988a7880cb01940e940c99216032212cc25915010ace1598a86866710b4543416582ca2a1a178c8ad066505a61b5816883ab05e40ea422984522a02135c6e901ba1b9c066826a801324844e2800882631a04098407393820bc202fc05f00e50a36066828c892f271c1a04495938e011200ec24f003a09320a9ca871466054a1dcc3b9150d12465088a1715250fe60148490803705d400d83f882832a0c0a08aab049d10de7498ecb086d124e1f783eb03c10796541831303c90a0654080dd0f86043211cc2391501079625281e484c314ec13042338502057c1194093826610fc0494385961220b20e9c0dd070903ae05b81b9087d006e0ba801b01d5069e0d38ad103a50d7e54388a306bd12461b98a7e878f1f0c4e683c687e305e420288e684eb0fc413a43798fc20de2199c72706650a4e3f68380825b0a4c096402f94fa02d416a802f06e9121e2a18a81090e018453c448793e6121c4568a8111560372198c3af05c60cc2247ca7d033a127c19781ff091729f416a80b502da0dd2244c6e70dd2050a243c21714fd12060d580dc88ff0b541ba447b935a20a20b4c42902d10c3666e8a7f19f20c3223cc7ed135a20a223bc401004f0bbc013405b80b606ca1eec86b07b9083e675820e88eb02c414e80508137367404d42e18ff60b82120ca870286)))) (q (q (ReplayFast.packedGroup 6 0x369408f80fd004a2a0453e8a79077601d400280690189009670081870316145c0128e9f087a06ec250819707da1ba473580411bda07bc128816d019a244c332844904d603bc4a4896101ce0e4c13680ad092100961b28057150a0c4c0ce82610856119421482d107d6124c0128163038203441518595043e09a41a380ef08ea0992062ca85147e015c4d688fb0c22089c0dd84a106f2065c1f689c50dd203741e583a30bce23b411e890f0a0208dc0d3877306520662034c611150a01a40e7810480d32a1424b80f90dd201a2011ccd517fe038a002ca8515020014390861d14f2032412282390dce1ba4004c00902860fb42348176800f2a141db818b1a2a10f46d98ded1b3a2ffc1568cd5019629f464e8225061a11641ff8cdd0e4229e40d08c89024a0a0c138830104de36946dd828b02320ad40c282bf048a3a7c06489ad036e39ec0dd8417032e0fb44e286e902860dec50081b10862048422780911cd637d4148828f08ce045c0618114800b2a145198a8114f223ec0798005138e0124115818e800b01d41dd8a79150229f403881930e42074430e829f08020c4c1ad80050a02119426b801f006a0dfc09c802306f9001654281b700ea0eec53c8a8114fa39ac73d83b7031637b46ce8cd517fe01c4644811319ba0ab4065830d03ce327409282bb06aa03cc60a83ab069a064c7008301135a23ec1ad861d053e140417f8da51b6636ec67480111bea382409484111d2e00241458119056a061415f81170592129439081d10f86098451980c9076a145c2868d150472005c37386e9132e0a3c0a1808d01860dec0688e6f140202dc1928007000a0312079ca7915022a1453e84a50e4207441dd861d053e23ec03a835b0a0228cc4d682390dce1ba44cb82ff05c229f402181e501de099412580d1017e11fa078c7eb142225d41fe40e5950a25e41cd4041857a36741378da5069a0c0408b82cb025238246fa83a5042100960728a7c8007000c1e182fd052e026411b833b0636009402040b7816e29f2072c4a500ae08ec15483ee81ab37d470482c10252049c14780c30419021606a808481a729e42c987a505f203c412f407594f22a0403a89ad0a32059428c861106a623ec0d7815f01ba0f744cd407595022a1453c813d1242244c03089ad0c2223ec03a87eb116622c41fe8131040101d66ce8a7911f62a0430884191b662ffc1568cd501962a1453e8c9d044a0c3466e832300ea33a4679813d0776079c0728a7906aa2ffc223839d024a196c06940e582160ffc1458119056a062c7358e01036e39ec7158ded030a0af40fe82c91a2a380454281b71cf60a1c03b8da505320772069c16f191101d653c88fb0c2201841a989ad035e057c4f980dd01ca140417f8a7911f618440d7815f01ba0ea403089f313e2032409e8921122629fc3e180750d8206a41394013889e004c00840b783c6013c0eb409d94f20d5460a8bff19ba034c53e408791f60f7c079809d01b216540df407594f223ec0e189f113d627cc0d78a7f016e01d4043817d0d8607242c5842085ff000c17e82ff00f602643f6831a822b045418b43bb80fa2a020eec3db07ee10447378e97064a0422082c40103ba100c0f2805902090ece14c8436874b10241858076862f10447378e97062e0c965428e7b036e0c921cecbff182a082c1dd4397888a0efa1c0c0db032e0b82091c49f0a821484091422b8c0a1f0c11542eb915a10320cdc7ed06d5011e0cd804684731f0c11c40f5950612ac02a831501e901f653c8a7b0f4a01f2102ca81150e28cc1dc848906a1004666a844f05d600440028204803f2a0c027801f02fd0d463908216863b246c1b84017982a36cc0c8801680ef36cc143831d00ed02561a9809507660e02114c7a50dc208a215dccd505060e920eec39d072e0772145c0cb0015038e6ce8da501c503c63f68099116e0e02071c28b06a20482062c21301c6031200bcbff19aa024400b8011085e03c2138c2bb04e2005c008842f07f503c61a880f084172ffc1058a78841b038c1064345868a03f221bc11708ce0b2e5428e7b05950e961d2810a871f3a5c1c742a5822a0a92213ce971d020e3e1c7843684930e3c7378423084e10ea096c7cb12420922062c12d01890896112811286e3181c1b841098426042218cce6b063111060618e6e82130aac08442cb882206dc16542238436088a1c3c99704c9080e1ed845f024e0b3410142cb85920b2a153c4ab03bd0a9615282a6844b08941c34111881e031a084c40f0221034e069822502110b2e2118e970596044221dce97018e0b2e150840e854f031c74b82a1054d030e70f80c2822b04541654427822a3a1a1c7c38f05950b067078e2484873834160400b8016090a152cecb05490a9e76582a688473b3415242ab9d9a0aaa207cecd054d08f604c823c8463181c231419984622a02057c19914f902b605780ad11021d9c0d481b887e7108c5404261891a0982084c10908a50fb64d289c1134106660cc817306e9020e6ce8082879b18743e182e4820b246c30e810480fb29e430886e100f9020e6d280828247103c09142999c020a641298e0c86db38040c582bc84a70db41298440820f33a453f82eb020e0d421e0c3cd08762a4a036c06d0135029e06a80a6851329fc0f98a7880db32741444047860e011a035c34f080a) (q (ReplayFast.packedGroup 6 0xb5201ace0103160c7a001c00314f207cc53f401b838e014a008c89500c1003e09e8175107a1b9c1a040058116110a001ca79003623ec53e8003029e2a0a001ca81003629e447d8611083236cc09e8005009e089c1dd81e71c560d4c2808bff055a335414580cb1b3a29fc6748003090e2bf4242848308d6035c0078d15052a0f245428e7b01da32240db8113193a3374186812519e611642238479056a0ffc03b8da5068a0db414c83db024e0b240088179003e26b402b866b005a06540ea806502ce017c17681cb0fc2071c1b5841d0169004600b83d308be3a5c15580c7081e084c1928e6b1cdd000e674801b14f223ec30884191b660d5409e8179009e089c1dd81e71c56062c70089ad17fe0ab466a828b0196367474f841b133602040cb8c9d191203840cf849b060a049466e830d1bda0aec2238119056a0ffc0c282bd00060eec0f38ce919aa111c6ce8037150a39ec0db8d15007d000e60a83ab1b4a0d346dd80630316380418083db1bda32746748a7f14f20d541a9850117fe1464013800f000639ac0088df51c1200d4746804b0669018e5428e7b036e345401f405f82ce2a144d68997070e05c4068897700f60dd2025c433016d00fe1418e0108f201dc6d2829907ee080a01bc17906a6146419780a107160bd416a811b026d006e00289ad009e150c540808117fe0ab466a828b1b3a34540768e9f0a7214fc0c58e0101960eec01b8a7d000a150c250801a806f2a0c6d88a7d043610f40ec844305e6266c0f382b9032e32745428e7d1912038418489cb033e049466e830d057611e41ff8da50106088c129836d007e146405e8353065e101405082d50916012c0ff82a3021e046c03c827d010a04bc031803700be070201fcc151506086c6d88a7906aa26b46ce8bff14fe33a40c8809b007e03541468dec807f33fc6808221059e1dcc161401b800a26b42a18a8100362a1453f86e714f21814040803f01921c841f98008807f006c54280051502150c0278d9d19aa2ffc1568c9d044a337468a83bb03ce1b84644812508f2369421e8db301960c3422c83ff050633a42238077053229fc14580ed056a0d141b681b71cf63a7c7008a7900ea2a042a184011d3e062c700805700d200fa03ac01708ce049c1648423018e103c1508e971cd61042034c3e3008100fe6f68df51c1204a409382c90846031c20782a11d2e39ac208401b809e0d4c28c832d0802009c002853f0a720eec0f084ab14f22a043028543003600fc3e18a7e807f100417783a101be0cb44d684431336128c42a819f0cde0e7c09b401b800a0eec53c804f150229fc3e1851908020bbc1d080df06a60cb41d883af004e02f42a189ad1342266c00d84dd0e420fcc03a8068803726b42a1899b033e03d417785190956100454085390a7e140413c82d70176023c06e82370fc20dac1f1824f003a0d1c01f801a81031ba44cd407592ca0512034c72101920bbc28c84ab135a0e0c0ed81f5085a03dc5178a23089a039c23780bb00d1013e53c804f0639019e0dc836f01d5013e0028a79150226b42a1899b0dd2065c1184035857e0f540fe8248800b26b40028075150229e41998035009e0e04541404f806a2a0403a8005066626b453c804f1336110c0cb8855108a0dac3f0836701ba23ec1c4404f94f22a0403a8005066600d453e845b06b6140453f89ad0776181414f804f14f201d400281930665013e28c81c5080203d4177847705ae02ec04789a1082e037419d83910fc2013c1b5834901cd00d6002841f0389001603a800515062a044d68a7914fe00d415983c901ca019c53c8a81000a2a0c03a803505f60acc1e48a8514fe039421e842908ca10ac239847d0a2e0d940c383bb04c229f40ce89c7135a06b447d829508ba0d2c1f5849300921ba41f781c101a21654040826702760f2c3be808c80cf08ac47d8132806b29e40028a8314fe2a045428067092a28cc072802581d20d2a002ca7f19aa29e45408075000a009453e8a85006a32741aa808719d20e746ce8313087a36cc1dd809d17fe0ab4065828503ce082c15d83ff0516046415a82831d3e30542368c89075636941a2836d1cd634547008077002e0eca043ca79150201d401a83130c0a26b447d84a1032e01be374843e806b2a0401a8a8509421ba453c80250c0a23ec4d68197087e062c7008d9d17fe0ab466a828b01960eec04e82850232001453e81e7193a082c15d82b5182a0d5423683ab1b4a047c1a282bd19d210f46448e9f1a2a041c00b829908ce049c73582ca80d3129c06e403580ea29e447d8401000a0bec2328a81004a29f41dd84a5033a0acc1e4835b0a021f0c3028a85135a00d43e18a790c0a2a144d68059009e015419581bd0176023c034899703960bfc11a833b05be036409c893f03da0a4a01ac06f132e271c23a81cb0806065404380ef071a059c06980eb003e00d40fc406f8792025c48f806e812f06741e48a85135a0e54201819501de059c1eb817101a225dc0eb807b886a03aa034ca85135a01143f0836b00f6092c1cc80970829010648387eb135a089c0fd8339032e0334077844908e1009603a800505660f2417d835b17fe0ab466a828b1b3a0eec53e8d1501da015c0f38a791502181454289ad019623ec1138295025a32740708c8919ba0c34674812508b233cc223826f056a) (ReplayFast.packedGroup 6 0x125407280248013184447d88ab07ca1f8400488ec8017001c5418a8114f229fc1158078801320d41b5400794f2001c001860714121fac44b8413135a27fc054846906d62a041f983fd00c6027c051400794f223ec02980030826001c540861100162a0453c800700060024009400b8376002c20b89ad01020c24373819f02861264476885500320d3c53e805708160bbc0ef82f708960f6422680b680332a1400c8315061e0fe200cc0730376184447d89ad0102105c373814311da02ac42a84130932002c0cf830900c629f402b840b072a093417483f900a21654415888107e605da009c8fb0c2206bc209813d03560374336810c8013002453c8a810006014c0038a7b062629f4209833f094a015c20588fb002626b41308313069e29f42528057081623ec20982ef024629fc0b582690672012c41587ed0fc201a42ca805d005600f405d828080272a1400989ad0626104c19f861111f6271c24b840708721b9c37488ad11da2104067882b0fda165402883f902d2054c53f401382fe083c0ca80ef14fe28cc02f8216801329e454080030826184400388fb0b261e94172865904b9001e029818b1bda36745ff82ad19aa0a2c0658a7d193a0894186811919ba3804001841314f2305410583550c0e001c2718a8100c6345422c82b5030a0af400981e704de0024540801914f223ec30381af0006104c0af80dd042e29fa004ce9f0376105c4d6808107e606843738381001232240a182411b6639f4090802308d2091c50080a508620f0401f40198626014c2008a79000e29f40018413067e004c54084e30c0e11ac0d08019003e29fc14f8351040a071c37386e9150a04e40a1835d07c1006620682eb01b622ac22a8a7e802701f4540400794f2181c60a8a7d11f6014c7008003082601ec03381bb135a0c24540807d0102065c0f3849902860b744768a7f0f860a7c0098207041213642748007060e021a009cbff14fa019c540807d03ce327403d8a7906aa305420d83ab191229fc6d98d9d1b4a36ec0018053135a02040cb8ce900260ab466a828b01960894186811919ba082c15d82b5023e0d147008ded072e090c30388fb028623b4490846900c63a7c0c5841306e639f468a82450031019e53c860711f62a0403381af14fe12041a84067810a29e453e800308262a0403184a500f6181c47d8053062626b40388adb040e082426c84e914fe068c1a882450f860a7c37386e9132e050c19b84691242021c5428a3302f6098c0b886c103aa03ec15b806680e3000c0298a7f19d2021453e8a7908262a040c58e011bda36745ff82ad19aa0a2c0658c9d044a0c3408c8cdd0416079c15d82b5030a0af4031807b1b66181c1aa8c1511f601c464483ab1b4a10946dd8301002637d401a8e09024e34540d18351048a081400b86e70dd239f4147814301860cdc2348e6b08be39bc49083c1084d021e1a7833108020bbc07a8027065a0bd400e8451016a0ddc11980df03060e0a042c07d150101ee53c8a8114fe08ac03c407597fe29e460a8355023901be21182a1022100e654289ad138e0ac404980490072039412580df079203bc157406586323a6201cc0390c5e18ac41588471082056202dc9ad11f60b3a029ca8114f2184447d8003082629fc10b86e700dd002e53d86e10369000e1448003150e2a040058a79135a016c53c80031502002c54389ad010201f40cb80530c2223ec0a188ed0936105c0cf81bb061229f442a806500ae029c53f837307722a141e482a7089a02dc035406594f2000c540800b150e26b4040807d032e014c5ff82ad19aa032c53e8c9d044a0c3466e81e70836322409282bb182a0d540808d9d0516046415a81bb0c2223ec0a188ed078a0ffc1a2836d1b4a36ec23488550156018c74f818b14fe1c840f883731bda39f467480131a2a0fcc00c405b87022a0a00cc01707820062029c193150d00fe04880199bee38041a683010031002e001800b040a29fa00cc467051e0a44093803e80170a240058a7f00322a0a027c7210501002e53c88fb00062a1c5408611001606bc53f872103560a02005ca8514f229f4540800314fe002c03a805708160d7c189816b014e098453e849f05de0c4c134834f024623ec4d681f1019e20ac02587ed0b2a01a402e8173007900660018a8715021c8453c88fb042e062417588ab01b9002e540800314fe0d7c7008a79150e014c027818b1b3a2ffc1568a7d193a089410e800b19aa0c3408c8cdd00ea079c10582bb056a37b40c282bd031a36cc47d8611035e38ac1aa8c150e42018c73e8371003201c40d589210756074c6d2834d0f3636ec18083c107b639ac0938411071e3a0473783f7089e04ac21881570269014e540800314fe0d7c2008313150e29e43088075053e1f0c54282ef14fa127c0298a81000629e4543822b00f1014e127824d01ea007402c832b069e2a14177872111f626b402d88ab0fc20fd417b88310182014a02dc34f08022a14177872111f626b4032805b0166095407581eb0fce0a6a02dca85017622b4178823f05ba0bdc04c833b00b501e647d89ad01b6024c12a82e080eb01f4540406994fa0674177849d03d20fbc288827a80c728144dd8362807f030c01f4061937a1f840fb405d86b20552027ca87112e0692025c05d075a0d0c0cd82c4807f117c152403785c6))) (q (ReplayFast.packedGroup 5 0x340234005950e10f4542851914fa26b40cb80ff1336128c040800513420b5c0cf87e110aa211402a882b02a216540b0805106d1002e22f82cd00ca01ba004ca7d0012014c00580131c5600546448a7b03ce2ffc1568cd50196044c186800705ce06cc6ce8da5023e0a2c68a80ed056a0d147008ded072e090c0c5830107b639ec54281b7024e0b246748cdd19e63274092844700ee0fdc22f8e970556031c2078213064a39ac73740158006104c54083cd14fd004e53c8003000e2a1c209833f00162a140db8e7b00122a0c252822f00a60d4c0c58ded17fe0ab466a828b1b3a34540768209040e380406584010a86004c53c800308262a0430881a0802729ec64481b303ce09840898da51cd60c34173811f072e0ad41a282430602045c164801500ae010c0818311005208b401e803307d6004a00ac00719d233545ff811319ba33cc54281b71cf6014c0c58ded1a2a29fc7008d9d00ea01dc6fa80351c12104464e8e97002e042414784410649004e2ca8a83045e00b4209833f094a2b6c47d847b043e1fb41de809500420c9c01782a300622a44163813e801700245418003000e2a1c117835314f22a043088a7f15b6104c1778277070a14643e183cd04b60a5c54184a502ba04f42358141003a006a004ca791502184447d814d002a2a140db8e7b17fe0ab466a80cb14f200640058c8902260c340038a8705ce06cc6ce8da5023e014c00480830532062c7008ded05163454076821b1b620ae40c282bd1bea00d409382c91c12079c6748a7f0a8639ac2088e9700b604241928e6f018601b4147400b950a29e40018a810c2229fc47d8413067a0964172800b00261bbc37686c112f223b405c883d106a1d04132401980062a0453f8413079a29ea00aca79000e2a0430888fb070a0532009ca7900062a0430884130292018403f815a801329e4540861111f605340298003000e29e453f8413067e004c5408611048a01f41308009150a271c54383530a86129411789ad020623ec0248a810c2229fc20987c3078e0ac43d580150792289c10c84610295005602b840b094a29fc046818f01a202fc11d837503d2046c01b401394f2000c2098053000e0024540861114fe23ec0a687c3045600e2004ca810c2223ec1c2814c800f001c5418a79150200244d68380801729e430888fb0b261e944de808880132a040038a8314f226b453f8009002629e40038a83150226b4004800300a629f4005807d14fe23ec20980190c2223ec1f88357067e098414081230142005424f80bb115a0bdc247806b039a2aa401980af030202c41b0829d05b60e9c0a340198356013a009ca851466) (q (ReplayFast.packedGroup 4 0xe140048a83150e000c117800514f229fc2098a83135a2a142008a8104a218440b6824501e200ec10b812d04d611bc0778140801329e45408009000a1fac47d89ad060607ec007400994f20014001800715020e1453f8413150a09fc47d80490fd618444d68303092e271c02281fb0dce226410a81ef106a092a002cbff055a33541458d9d0006001c68a80ed14f22a043088ce914fe014c70080cb1bda062c0048e9f00fa08a453e8c9d01c232240d981e719ba0c341738125088e33cc15a834d030a090c180800500ee37d401a81270016014c0c58e010006001c5438a79150218440048a7f045206cc6ce8ded17fe0ab466a80cb01c20c34173834d06020a2c68a80ed056a06141218c9d19120494674807d14fa079c2238cdd19e6001403b8df5006a049c74f8209040e23ec0068a83060e10041a9851907d20bbc25580f507c2009c1e88141003a02c422883af00b21f0c05a82d306560302006ca851cf606dc164806f1d2e39ac208400b9c560c82002cd9d1502184453f8229036636944d68e9f031637b468a8e01087a0c2c73e8409042237d401a8e09024e002c1fb80c31c560a3c04d8a87150210f4542851914fe29f44d683530412081c56d88fb05de12ac200830707c211dc16c800509b60f9c1e7827504ae013407b83390fda) (ReplayFast.packedGroup 2 0x1448003082629e40038a87040e082453f8a810c2200143f58009135a065c0fd816d03de0004541883d08ad000654087eb135a07ec3088197060a0c1c0f7817914fa00ec020845500aa0002004c003001200145408a7f082629e401d821700220372004ca7d000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800240000004000800000000000001000a010000460000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800240000004000800000000000001000a010000460000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800240000004000800000000000001000a010000460000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 54, 58, 76, 85, 87, 100, 159, 174, 202, 205, 219, 226, 229, 235, 250] 0x40008240800240000004000800000000000001000a010000460000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
