import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc21642b819) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e234467891)) (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19e31c61847)) (.fork (leaf 0xe61ac31843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba35462895)) (.fork (leaf 0xee1d439833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1622bc568a9) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d21e434865) (leaf 0x12581a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15229c52889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xda1ac32863)) (.fork (leaf 0x16e29c4b837) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61742d81b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16224447889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da344668c5)) (.fork (leaf 0xea1b432845) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e43a869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x19222424809)) (.fork (leaf 0x10e1b1) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61ac3182b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ce394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21642a819) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a232462889)) (.fork (leaf 0xca18c22825) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14e29451883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc2b837) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1a631461883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x102139) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be3646b857)) (.fork (leaf 0xf61dc39863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c457891) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16625c49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x85)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3346284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc53837) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1021842e851) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x105147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de3ac578ab)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xf21642b819) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x102131) (leaf 0x1d239452865)) (.fork (leaf 0x13e2444788b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xda1942682d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19231c62889)) (.fork (leaf 0xda1a432863) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1161ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d432855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x109151) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2d459895) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8b9)) (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2644b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc56831) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x102169) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e440879)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1b616c2984b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0x108a0f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca19422825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215429845) (leaf 0xea1942a845)) (.fork (leaf 0x17e2e45b897) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61ac2582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722d454839) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x108159) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432845) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x10d197) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61dc39863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c457831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2022043c871) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c434851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5a034)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a432829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2cc53837) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619431843) (leaf 0x120890))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235464859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21642b849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3a472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b45282d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3345686d)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda19416825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xc21742a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61d439853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x79072)) (.fork (leaf 0x1622bc56891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722a453889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc3583b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61cc35863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16224446889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x10116f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374688cd)) (.fork (leaf 0x1ca1d432845) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e434839) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba15426845)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d6394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45a839) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d232462889)) (.fork (leaf 0x1ca19431825) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c629451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a631c61883)) (.fork (leaf 0xc217c2d857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c457891) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d61bc35863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021fc3783f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21742d84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16626c49883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c437831) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3346284d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1151dd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce324638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x109147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21642b819) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da39462865)) (.fork (leaf 0x19e2444788b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234466851)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b232463889)) (.fork (leaf 0xd219431825) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc39857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2e45a895) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61b435863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x10c16f) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3446684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2e45b837) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca354668c5)) (.fork (leaf 0x10aa13) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x420740c815)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722d44c839) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61742d84b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12a824))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc5588f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x106a0b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1422644b889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61dc39833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1322240c809)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e639c728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0xf21a432849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619431843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21d439855) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c234467891)) (.fork (leaf 0xda1ac3282d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da39471865)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ba354668c5)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21842c857) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3746d89b)) (.fork (leaf 0xea1cc32855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a25449815) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x73066)) (.fork (leaf 0x1822c4578ad) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d21a432849) (leaf 0x12589a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622a453889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf617c2d84b) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635469853)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23346284d)) (.fork (leaf 0xea19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e434859) (leaf 0x132834))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x20230440841)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a899) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf21642a849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2b45282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0x1ca19431845) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x16629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2d452895) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c631461883)) (.fork (leaf 0xfa1742681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c63857)) (.fork (leaf 0xf61dc39853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1822c457831) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3446788f)) (.fork (leaf 0xf61bc35863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3785f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625c49883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c437851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3346288d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1151c5)) (.fork (leaf 0x10218428821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c66891)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0x11e23445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1722dc5a8b3)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x106131) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e2444788b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c234466891)) (.fork (leaf 0x1da1b43284d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b44682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a232463889)) (.fork (leaf 0xd219431845) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045e8b1)) (.fork (leaf 0xba1542681d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a473869)) (.fork (leaf 0x16e27c4c897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc29833) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c4578a9) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x102a03) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13625449883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x10a16f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e29c4782f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15429845) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61cc29833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2d459833) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762bc558a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f22e45a899) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2c4578ab) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d236464889)) (.fork (leaf 0xea1a432825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac738af)) (.fork (leaf 0x1662ac51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12222408809)) (.fork (leaf 0x1622b454831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45588b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d639c728e3)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722dc5a839) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021c434831) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21c434865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2dc53837) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619431823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac5686d)) (.fork (leaf 0x14227c4781f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xda1ac3284d) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ce33c63847)) (.fork (leaf 0x105163) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x15a29416825)) (.fork (leaf 0x1e62ec59893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045f8bd)) (.fork (leaf 0xc21742681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635469893)) (.fork (leaf 0x10616f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1d432825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda19426845)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec39833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2d459893) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12789e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b45582b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d6394718a3)) (.fork (leaf 0x13224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1da2b44682d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b234464889)) (.fork (leaf 0xea1b434865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2b84f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d638c5586b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be35c63857)) (.fork (leaf 0xee1cc31833) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc48831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be33c6388f)) (.fork (leaf 0xf61bc3582b) (leaf 0x12689c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc5a899) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc21742d81d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021c436869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3746688d)) (.fork (leaf 0xe21a432849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc59837) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0x120810))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2cc51833) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2ac4582b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c718a3)) (.fork (leaf 0x15623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21642a849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da39452865)) (.fork (leaf 0x15e27c4888f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xea19431825) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1d239c54869)) (.fork (leaf 0x16e27c4b893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc54831) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3446788f)) (.fork (leaf 0xf61b43584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1722c454889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1da3345688d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b616c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da374668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc5588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec578ab)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x12223c46889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219422825) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e43b869) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1722644b889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61cc31853) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x15222414809)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61ac3184b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ce394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc5783f)) (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf61dc3a873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619431823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4d81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea39471865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1be35c678c7)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfec1fb825086b700245518b0316550d665a28adf15f20cca1abc7e106490d4e4718c0111cd0d0e5738aeb07810cce56c8b44866327d44fb824e864b23cc4768252863f2a64470430392ca0c0a184c9a713422d42183c3a5074e08fa182c21312920c0e4b4825285e32cfc17782f106030c5c11f408181021e6a17fc6b913ee1a7217ec1310266094217dcaf715ce15d217cc5970ad90bde2b682f587420e7c11f421396822514109894885e32cfc59b82ef089608fc167833685df2cdc225807f01f50bb61cc8397047d0bae1b5837104a10b8e7ee8fec84eb09d471942cb84ea38c2164c2751c5d0b1613a8e2c858709d471541198232351a160c1191a890afe08c8d42857b04646a042bb823234fa134c2691a710ae61348d36856f09a469a42b584d234ca159c2691a6109ae1358d1a856309ac68c42af84d6345a156c26b1a290aae1358d12855309fc65e42a184fe32ea14fc27f19710a7613f8cb68537061c64d427984f2322a14cc279191109ee13d8c7c850309ec63d426f98da0a041378c5e852f0a0462d4291966221c2147cb3305d905ce599817280af2ccc02b428d96862c1c4428a28850b0274232812285071cf45ea873a84fb1acc39d42779c8a221c72342759c4e0004714404582460114094427180fe01ea136c9f913f6093a030cb3f066e018419f426b9a1e096468842699a5a34bc133c6bf1685062668e8b871a3d046669d825d1a7904260848ce68017002c67b8ce70312002c139827f19ee04646568cbd199e002c67c8cd719c106266608b7e8233339c6518b751949002e141811904fe32fc1398cb104fa328413c8c91031209a4135826d04e2099c0058feb1fd23082005c00b185d099e1338c3c84e309d4623426d84e23152135c26d18c909a61348c74831309dc641411984fe09cc0c3827904f6334c66a8cc1197a32b46578ca3193a322c63e811904de09ac62e8c5f18b231340c48c4a823331b408c8c668507335c67242818502312412a8c4a850309ac626427f9966096c65a4273830e09f464f418784fe0a04139826f04d631bc6388c6918ba317c62c8c4d030e312a140c27b18fd09fe13c8c8c84fb09f413d8277190109f613c8c8e84f731dc0018c7884f3321412b8c8684ef09a41398c7284d309b41348c6284db09c41368c5284e309d41388c4484eb09d413b8fe91fce307a13bc00b185909d61338c3a84e709a41378c6084d309b41348c5084db09c41368c4284e309c41398fe71fca3072139c00b185509c61338c3884df09a41358c4e84d309b41348c4084db09b41378fe51fc6306a137c00b185109b61338c3684d709a461f826b04da3f847ef8c1684db002c612426b84ce30ca134c26904d63f8c7f08c1884d7002c6134269986a099e5998c3080172cbc611400980122f34005426580122f2c005426380122f24005426180122f1c005425f80122efc005400780122e8c0054005800a2d84003425d800a2d7c003425b800a2d740034003800a2d6c003400180022d64001425980022d5c001425780022d54001425580022d4c0014253966a2cc45a6425196662cbc5a5424f96622cd45a4423f965e2ccc5a3423b9652002a117cb25001508ae591800a844f2c640054225962e002a110cab70015087e55a800a843b2acc005421b93ae002a10cc89b000d084e449800684232244003420f911e001a106c88d000d082e444800683d7214c00141e99096002a0f3c6d3000d0796368800683c71b3c00341e18d9a001a0efc6cb000d0776364800683b71b1c00341d78d8a001a0e9c6c3000d073e34c8002836f1a4c00141b58d22000a0d9c667000d06c63328006835f198c00341ad8cc2001a0d4c65f000d069e32e80068347196c003419f8c6e000a0cec6330005066e3148006832f188c00341958c42001a0c7c5f9000506262fa8002830f17cc0014185800e17c40024183800e17bc0024181800e17b4002417f800e17ac002417d800e17a4002417b800e179c00241798006179400041778006178c000416b80061784000415d8006177c000415b8006177400041598012176400541578baa00220aac5d30011054e2d3800882a31694004414f8b4200220a3c59f001104be29d8008824314e4004411f8a6e002208ec5350011045e2998008822b14c4004410d88e20022082c309000903d6183800481b70c1400240d98606001206bc3010009035617f800481a70bf400240d185f60012067c2f900090336161800081970ae400040c985660022062c2b100110306156800881770aac00440b383120012058c187000902be0c28004815b060c00240ab82fe0012054c17d0009029e0bd8004814b05e400240a382aa0002050c153000102260a78000810f02cc00240798162001203bc0ad000901ce054800480e3029c002406f814a0012036c0a1000901ae03c800080d301dc000406780e60012032c0710009018e037800480c301b4002405f80d6001202ec06900090166033800480a70194002404580c60012016c061000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x18ae5188b428b9b09942e640ff81fe2cda314c94b1681189e4a38b4086b7270c1ad417384ce05ca163c001058d18964a48b408c47231c59f4621918a2cfa30fc25902bd0efe1df8b4087870f0c5a043c5878a2d021e4c3c9168111d612f8474878f0f1c5a0461784ae01ea081c103166d03ee07d8b3681fb03f459b410182022cda19bc337167d185612a802e866b0cd459f418b84ba062a29ec2610a7901d600180748c23096434e4235846a2cea11bc237167508ce1198b3a847308e459d433d867a2cfa19cc339167d183e1328b268c1b2b645a2460b80122caa304cad11689181e4088b3c8c0b1e6c59c460395b62d122ebcad7168915be5698b44855f15bc5a2429f8012175a13dc2af04f6341467e8cfb02722cda13dc29f166e335c66d827b198202fa190c321064e08fa300c2a3009a048a2ffcd7b0e9235f22fec47b047d17ee3a0827c8bf325cc4bd8b508bef2a6c52c45b58b6a31aa209c4131f6117d62098fae853f0a7c67845a78b4e325a2b8c571194d17ce59f803d00ce0ce22f8cb3b013a0a8c11845ef96721f5c3cf43739d2e0dcc74c45ed9b9e1f6c6e845eb9dd225ac77545e9967e0cdc06a83388bcf1d5c10182530bcb001412845e39c1a16fc70545e19bba377c6e78dd11b862e7c6dd45df9d2e23d474c45dd92ea2d422edc7c516750cee19d8b3e81f32cdc07d8b7901f1176659f833f867e2d9419d45d585b62d022e9cae115be2d422e8cae715d62d0416d84ac8b9f259c4b18b508b93191c2e3cb3702062d9407f45c58b0612b22e0c519032613c22dfc837167916ee27b820503890a8635e873285372a6c1b3427f8d4a2ce2139c033038509ae37d86fd049d09a623b818989f612b20c3c6f50dda093a08ccb390f462f843cf4109924224741274107824e2dcc09640dd87f20fd45a7400b831216ec08c826904f234ac13582a10536002c0c3827304fe342c67d8d0d1982335c0838cc119f6324c06e8b36820f326c6578109198233ec0838ca2821332f46558cbb19a233840848cf285370a6c6658cd719bd0a8666b82a119c233d40058d0c8b7716946aa41899ace35942dd81891aad16ee13c8d2705720b04158c5a51aa509e615885bb053e33d413c82a119c516ee684829f19de339c6838cfd170633ea14fc27919ae337a13dc26f198d09e6137829b199909be14f85bb0b7e09e413d85b504dd16fe2d38c988b7715c465445b598ce187463440079c32001c70d45b39ca6001472a45af9e3e11a478e45859f0612a47c2441388263eb42c28faa8827104c5a245a99f9a09947e742a99faa00247eb42a185363344154857104e632b214dc2a10b52169c14d45a98ae232aa2d3cc93167232541c38b368b4b352459e86ff1a9509de13b8b42846308c459d45a396722b942d0c6ab0f35167e59d86bd105a1f322b9c3b715a115c6651809f1949157e7488ea51d4e3a5c74c8e8b176a3a0a1dccb3b0d7a20b41dc41b7968a2b6456d8933036d1576129855b84b609422acc2e906420b1a2abc585157e15da2a9c7d70faa0c922a8c90116a1150e3d08b3889773d8c25d8f6487070e0c47a8b3e8a830d9c127453f8e6e074c0cd82528a7714d43f183da8a73250c5a045378f322ce20e9c73303a61cda29ac7e70fd60c92299c38506f60942298cdcf1ba21fbc59c452f9dd23bac1fe897d168114b610181c08a5715cc5a24523968a2c1c4f68ad08a430fa406883ee8a3b1ae45a1451b93ca279c1274061967e0cfc03084b5095a03d4056825089ff13d427f8b4e8a27207c59b803f01f9143627e847909590c2e2418481047d054e002815302a20c2a285c2eb0671139e4a28b4089c7160c23b857889bf2a9c39944d79ec628fc7b244cd86060fac264c97912fe094a263c97912ea25fc129875116a112a62858a79167d129e59b80030072094c08180fd16de084a211c38f084512964dc89c316a109366e7824d1ba10ede49a83b6806300c459b44a19f66166c7da44139f563eb42098ae9168112764f889ef049d125e6c08d96836b06d459d4495929a2d02249c885154e2382248c4c1169d123e5a18b09066212365168c011461122e351869c89131ae451444879f2a09847cb4219835a0862242c4770aed0ff677483fd1dd511ce7b18f65149a293c1294471854604b2237c25310d22532236cb71024d118e75d8ed088bb3ca412f8f2a88b72a84532443d9f6e10f222bc7cf1675115623b856e88932d0c43f81eb0855110e43c825285e714a4179440f881e3f0221ec40f1f7d107620e8b4086f31b5c35c8378886b2c0c57c8b50885728bc5a144238b0615c2210c76d0d390f8e58983e2883b0f145d483c6882b1b6441287430e75104e7d5858b1f5910464748bd511cd103e7dd82631f790f9e3c38785049d0f961988ad087c71af43e243e18d762d0a0dbc7830f02093a0dac1b7036a1f3a1efc6dd14c90f6e47788f116a10f6643f8a2887af221c5a143d595f62c145a843d189622ea425942198432094a1e5cdcf048637421decb3d0dca2042182c30516810a365a1833105190eee49589bd13390ee659d877f16121f121dbc933049d0ed63bf8b448737098c2d443898ae22d12189c313061a08fa1c3c0850c8e2d02180c31d06010de612c87750d421a721b4cae715a50d9e35c873286cb059c1af436384b21a84370869c86bf) (ReplayFast.packedGroup 6 0x7145c281ca8f2f2d0416c83f707911e2655382a08ddf1bbc375824e8f0f066411f478388be02f4219448d891a2d0a3bbc9f316851dae3788aa114b11d9e19c8ba706791d865a0864115ea1d82245c6df09151d865a0886d0dad1d7e129832510f223a23acc6a90c711d4e4ef89e1049d1d2643286328e8f2d04322863b036618923a1c8630cad1c664ef87188e83165c2cd86088e7b28ec51e82528e3f219432b4085810a2cda38ec58b0add1c6e3728a7114c91c6643386568bfb11e42fe42dd96862c2459d429796821c0437b808308390a465a08b3f05ba2a1c148829715111c5e16782c68e2300cc06381910c291c2e0b381c88e132d142cb856d0e0f085c10a823e8e072cfc01b86f48e0307b40f8835e8dff05c430f46f983822e2c0e146f783da07c412846f5967e0b6c28483368dd300f40f881c68dcf00d40d5861488a311444d88b408dc70ca4195823e8dc327a44f5824e889b1b844d4844d16811b864d68b3e8dbb26a44d28b3f166e140c01f833885bf0b7c4378b3e8db73bdc77c83fd1dba3afc76446d79682269427346d5967a1b6440d86068da72cf433b46d18e2a1c0430346cf966e040c5b780fc8d9b3d0c7ac46cb9e863d52164cf391e2a0b22364ceef1e011b1e7628ede8cdb3b1476c466b9d3a3aca334c0071d0d199e7398e868b6739cc74642c3858616ca332cdd51bd5198e6ea8df08cc316746df465f9b5236fa32ecda91b8915762ae8d9685570aac6b945e79ab635ca2f1c2ab1ad9172e6ad8d6c856f0adc3368ec6856f0a743358eb4853b09dc3348e9e84ef001c2f18e88800f09dc14e82b7000e38f213bc2771ce90a762e5829d0cce380a2e5c5a90cca37b22d4c5a50cc6375a2d2c59d0cc237022cec59d0cbe36aa2cec55d0cba36622c2c00110fe23a4450885a8abb0aec2d28d8285770aac15d8d6e84e3095c00982ed04e10aae15982ab1ab900be007800d04aa013c189802e8a530e1447d890506f61572243c74f03f6179a210c6eb13c2096435c86a5084109964108265135e2a0c5798b26852f2744439405b8a52016a0bac59d02e908262e5820884df09bc67582970b52340a159c26f056616146764413890e104a338c4870ce11b167b08f728d873d7c7b946c19ec23dc235fcf5f1ee11a8e79f8f4e8d3b3cfc7a6469b9e1a15c234ccee71df91a5e7728efc8d2b3b9c77d46939dca3bea348cebb1da51a3e7498ea88d1b3a54754468b9d2a3aaa344c2c51cfd09d66fb82748d0f37e413a46859b9a3782341cdcd1bc51a066cf8db48cff36846db400b8016363a33ec00b1b1909be33e826f199119f66628cdc85533f1415442c19f860aa215ccfc51f910ac67e18fc884f309e46bb429984f235d2005c279001635e213dc2991abd09e633e82b105820ae413d82791a5119f614c8d628cf70a646b042a99f8e0aa2207cfb9081d104e7d484128ce33e9c20945f59f4a17d2337cfa30be9121e7c084868b6b3df42da45af9ef616d22d3cf770b4d15c678d857085973c64165445d9e2e11742d78f2288bb1174797466d9d6219ae74d86699d0a178e13b8e70858b390c16242bf9c820afa15ece3f057916ce71d82b684ef001c2f185b31c7209dc72445b38b66395a2f1ce611cc509d67048274856b381c15a42ad9c0a0ab2161ce010539001e33382c3000e37fc2f18e0e800f001c70e46679bd219966e986639b7a19866d3865f9b2a19766bf85a59ad60aee1558d588567340414b42ab8b52169415d82b31a4233fc15545a58b4a35322d4cce90b0b331466c428198b20a02171cc5705010aa617182a90b523f4a154c2a91fb50b8e17185850b523f422c2c2a91fb1121e2438f930b0a3e2a243c4871f3916d62da8f910b0a3e222dac4871f35169e2d38f8f0b0a3e1a2d3c4871f3115c62b885af1e4d15c622e8f3285970b2c2d78f248597117479842c9859216bc79042c988ba3cb2162c2c5059209dc72842c98b66397a162ce611cd50afe15f82c504ee393a162c5b31cb90afe7308e68857b0af415f82771c990afe2d98e5a857b398473342b7856e0af413b8e4a857b16cc72c42b79cc2399213ac275056e178c70b42b7800e389215ac2cb056a178c70a42b5800e388a156c2c9055a178c70942ad800e388214ec2c5053a178c708429d800e387a14cc299057e09ec69282b6853316946a84297852e0af415a82ad1a450a5e2d28d4e85030a742b885a705320a0414b85b48cb7010459b465993d61a943ba8610898f3c4c78884c71e22113478944c793522d0217bc97d098d06965a2859705ed057e12c81a502e2057a2eecee91dd614bc2ee4657800221fc42d4651967a19ca2eacae515d62b9c2ea84b48ab300042ac407b84ae02dc04b807a8c9f19cc59e45d195ca174226fc04d0c3a137a242cb450b061212211c4231689122e12c848a84bf097c4b989d88c97095c03f839100f50146026805115421cca004c00916550e8e5a283a305f119265a28ae513d22b4a17fc25905fd014e03180530259191e1f98b7307d9190e59c87a317ae1e8206ac0d501ea12c2236c46d02550de64fb8378816b096c05a45758aea2d122b6c56d168915de2bb8b448c7f1f3459d463d8f922cea31dc79f167118e63ce8b388c6f1f2c59d46358f8e2cea1e0c3c1168118ce000885a8c6328ac5a1462f94662d0a316ca291685))) (q (ReplayFast.packedGroup 6 0x22fa460c0a301122cf459c881b103e22fe02f81c9014a0d7a45dcb3f0702112c01d8338818b16fc41680c5167513461278331110618ca1d8c8c116790b7659e816d11822cea081cb3d0ee22b944668add05ba0d7a062c09d046102ee33c88c302050176268805c810b2cf433c867301ba021459e802d0d9e031405d86d5105a2cec10a8597013a08da042c1070b7e1b5202ec5490ac2159c4688b3d0b5616dc2a4856100ba066459c8b37007222dc0fe820101b9017659e88bb076202140cc8165095a168c02e8679117d234659e88bb07622ce412c88c9095a2b9446688d115ba0edc36948d18332187c1af82dd82da0b72466c9dd168523260b0835e918f2774462cb0715b90176031805d038d230e0998b36918320b436a48bf966e00e4367828702ca071c10080dc917b2cdc40f803901f922ee3b88b38917305a40e348b79036207c0e248b38cee0eda458c8a9008a148412848af9d063a8475185df1cde199a455cb090c1122a60988093025101ce07d807301f913ce27987a8914f35ec6be81fb0406094242dc465013a0fa21a1c2db0685216659f82db09f60cda055c1c3015607123f7c135026e2d3a3f3c10504a11a6e04d864a88ab2d142c1845487cb2d1458483e4856704e4159441b8b7e20b411c433d967e0cd45d7833c85e72d041df8bb707810a3e22684690836267202dc25d04a5015e02d82f300ae004414745e38dc21d222aec2e10c65010642c8d69166e010466b85e3092e214c2ae44c7898e1a6a164c85b098e0b222d3c7ef0b4d1176263845c8cf7216433d42c38fc60b0a003c8590fc61f9c0038e8c857b1f8c15e45a990b21f9c2d48df0857f1f8c15f46898fc61a2214cc859053109ee42c827a85571f9c42c82aa84f3216413c42b78fce1f8c42c82b71db109de42c87e30fce09da334c7e710b21f8c334466190b21f9c33045a590b21f9c2d2429d8fce21643f1829d1d6522763f388590bc5226e3f388590b5237aa44cc8590fce157215dc8590fce0aea159c8590fce0aca137c8590fce09ba2cec8590fce16746e2468180161a0233fc00b0cfd104e3f784128ce31fbc33845b58fde16d22d7c7ef0b5d1a8e42d86a28d3b216c34e42cb898e0b2a2b8c4c71e1e15c244bc85b1e75225642d8f3c85c30b7c1708b4091272cdc09980390205017e0e1805f039110e65a082db08720e2c1e048918bc2368c6d647e98fda1fa4129488f89de3dd208ccb390ec61f5c08c488d9686094c39e8879085503fe0808b6301fd1ff643f87fc9117189c5fe8624911302f409448878802035c128441d96820e2c1af841c88133a5c2948e98880310042048b4e90ef0e1c59c431b862a0c6c11f4873954214fc3d9487196762c2435e863e90df2d0421d841c90332d0476083fd103121ae19c886186da0dbc5a7485f86e63a2c7368e7690af103c337843d10ad19f631a8bf30bb5002e42c867d0016204c6b4400b8532002a42dcf350eee3cda42ccd1d02d2347a3f7caa11f191f9e0208b368fc71f8c3f78b40898f2cdc26387e7167d215e7e582a890ab2d1458489ed0665214e2ff8d568e1707b4385485187f61e5c128484f91ca074c192484d961227b456e484b90ba21d4319413999fa04e467d420f841e18aa424c43b0865211e127849d0d760d8a422c0f301d60f02421c04f0eb11f3655088e08eb300cc30a46a996721f543ac454396721f5435485428e6b29dc1ef46ad849e061c35687cc83bf18140ef863a806f00dc30a41d783ae1cd2047c08f0f8d083e107862c9083163441fc57b0af120e60588250906f099c14147dd8fba188a046c08d0f8d20be2798b4e90572b9c31d4009960a0022414cf6f1ea23d5a413c85f0c650e161c283348b0f3d5c7b4439b8b0e0e6a2c4c5890b9920667648edd1de50b8e59c863917be18ea137ccd704dd0a0604186f680830b8c0208280902b39dc745475b9af61d6c6be43fb9682020c1fd841c902735ec0fa8d7c90233ba42068eea901f094437b803903951f3613687cc8d671acc31581e50e7520367a28f568583027409142b185620b023e9c2a10d7a1f4a405cd7b0eae35f2404cda51b59201e59d86b10e76078c22b480596761ac431f81e30e75200e095852105f906ce0d9845689933ba42648eea9003228427341b3835a068c31241af836606bc3124009953a00223ffca7714b506c624a81b109cd1ff643186328ff3024405a47f791c62ffc47247f39af61d3c6be47ef9c6a0b8471b47eb800208fa3f3cf1108a23c4a3f1ce3505be38da3f0c2fd01f91f7e35e8a9b05421f4e0ca873a8f971f4c3e547dd979e18823cdcb3b0faa1e6a0a6cb151685052667e8cfb0292053412847cf8c22093a0f0c1e10a851f36127869f0c211f2e3ec8b508f933b8477b47c780fa185a29fc17f02f6065c29f47c590ee23a23e1ca6b14ea2d423e0ca9b05411ef64428a9911d11ee654f860a8f6f1f5c12947b59b5a370a3d9c613154223923d8c6131542238a3d7c89f082111be59d86b10faa18fa0edc1e703b618fa182cb41060a0c0c322846e8f5b13f42e047ab968221b457a84e68f53143c27847a7825e2d3a2c5caf70b162d023d1c605035e150a063c56d0b2e2cea061c0c3018e08fa3d0cb3f0a0600fc19b479f846a2e2411b479d842e0854371479b8d6a18fa3ccca9d0c151c762c1871c8397) (q (ReplayFast.packedGroup 6 0x28864d2899c943f1d8c1d844d79ed23dac26b8f410d951e163c2890c943705a4256428d8d720a323a2c6130e8a1cda50cc44d134a1e8250bc8610bb103be07780f3066d285613484fb142702b425a4a1185161812506c09112c5282e14586069413205c41286068ef329a45478a648eeb1dd43bc824e8b0f3d142c34a058d761842501c67504d521363b4884c940325142c1860c93ff027422f83e88fb32cec57f87d90c791f8e6fe828b1bf509e63f1827913fa35c213cc2791b1127f66bd8d7d172e35a24f9ceaf1d5a0e4c4918b4093d73d8c4418f6493d310cc2208437169d279e59f84fb05a20cda4ecc9db153629bc53249d78342210a138c91104e11dce3b98b3893ab07cc0f78b4e93a7117c02249d19b0a17fc4e7cd570bce36146c388131ad2172a4e6cb41135218924e5c83d13862c3c30549c783be094a44acb150c5921ae43181090c651a8e0c387328bab186c2ea469d9de63bd42f58ed50cd90f7e55083de8d0b2d0c35e8a9b0c591a0e1c9891f1681175641d82a08ba33da42da458b8d0a1a0c6e78dd11b8e36ec5cf8db889ff2cfc27f886a877f2b9c2c585d10baa02b424f83bf00f21f9a263c4c70d4515c62b886a2857b15c434e42ad855a0af214cc2991b111f8e13c8d8a8d47225435142c5912a3d2a15fc2bf0fc60b1474049c1857e39f23aac2bf1cf50b2e78582ca8ea30ff45a084c90eaa1d442ee428b85162cda4c9c51b132525660bb89588ff300843fc4101966e04cc48881008d671acc5a147478e8e2ce20f5c1eb10fe11245f3862e91db247c46a42df90ce0b7a08dc94511d9009608d8025021e1b3a421c0b9108526ee3788b3c818f1dc45a287730ec6031a4dbcb4515c627745694743923a1d0a38fc9df0e3d1b9e18e86e684e30034138497b82f225ea4b7c04d12dd0cfe19f8b3e936b23ec299890500b5220e262888288f311e41c682d30ab1222e4458b408013272400449b38eda1a8436f86108ecf1d9c59f4719923a1c622f3c67b0bcd26c604881288cfb19f459d49af960e180a4d6cae70bad267e08b8b4e93371dc42b74999858e08fa4cbcf090595265654d81d29327093c0c386b70eca26363528610930f083c12949858e8a1ce2307caf30c1d21ee43d87df04a5260623e847f047d1186230843292f705ac0ad8765108d02fe05f8b3692ef04a45b3812a92e7131c34e496f817206443ac496d89ae2d0a4b5c37f12b62d3a4b2c2bb1132125c4098d6892c704a45b4812c92bf276c54c871a912f3bcc22ec8971e0a11723cfc79f16751dee3be877b049d0526010801f02922cda1b0c3611d05256e74b83831d31256628d88670c650dfe74c8e9706fe1b262ef8b3e86ef3a5c5da8e9886eb0dd41bb8b4e85931b24164495787ba3b524aacb3d0db2254e4168606929f248c1c78b40929b2d141578bbb0ae9252e33b867509391f164de87c492931bec4f88a58928f18dc5f1863c928b162c59c40ff81fe2cda4a1c0db04a124f659d8db90bda24ee6e18dd885672cdc66b82b28797269459f424d849a0f2c5a747f985fa1fe21f1c3e3167524b6494892d049d24e601a8336905f2cf4127867489f313e441745e19bbe17846dc8dc2926f0e3c2cb84e292630b3c1a0492f8ce62cf2248cf631eca12ec24849279b9e1fa46e84925967e0cec5d28338918b0cc44624201967e13ec0c441fd83fa08045a749198132185a488c0b7017208fa441c4c316860944526888291db2b9c47645f38bd217ca484c06704a117ce2f9825091fb22547a44881813a23ca40fc81b103e0664285405d967a19d412c8677049e15942aa854900ba23f4459888112122cf2487cba50789243633b8675049d242e5a082d911e1242633b867506622d0a092c12316f20492483cb3d0ced24061eb8646910318cc43e88810c8d23f633b82590cea093c59b82e111e2219c0b282de91e70fbc5d583ec91e32d041e48b6f078523b65a082db1682112c1e448eb813a0fba473c04908d921de43b8b368a17140c28548dd88d20fa246cc04904a123563b88ae715b9234e3bf8b0915b91586001840704a1142e01f81c283132cfc188850a80bb01745a08259167a15242b085670cee19d41278b430662062216fc86305be09a459f4189831206640b2861e8313247c04487190cae1d0c16f8189167d2336024812a91932b9c30248c1813e02741dc486588ca2192441c00304a5219642d83e90cf3027c1dc433f81ae036c19f45e3967e0b6c0304103910618ca042cae515b9017627e805d0b5616dc2a485610ace02142748102892726f424943bd8cf2230c1de4239967608e45b882348207096459e8b3902060b744648b3700722cf43b882590112071c5a18133116619e433b867511820ef41278331075e2cfc2568ae50d5621942f18a81119a2b72464c1650c3d040e464835f0c3e02a425988b30205233650d8a10918319e446180fe917f22dc3d148bb967e112c3d043bd966e00ec225810085bb07f410080dc81772a6c39a4085967a234c04287711671021659c808901462cdc5a180bb077a2cf433b82590cea093c4fc8b3707ee1b9416e835f05fa021445d8a9b11a10ef65b18287038e0374052820106bd02ee59e8b37118219cc33c83f7117e0b741de835f05fa16fc46680ba91a706640b2861e91a329dc53248cd805a041a45fc0a30112) (ReplayFast.packedGroup 6 0x135426c8aaf103619cc05f828f133a29943868713013a2d743b986d10c86287c2df812300f218741238b5b0e712d7604e870d0b2e045c50f8b5d0ee21fec2c7873b0e6e099c30e823116ae11b25aec6d10b7e2d625adc26704652d660628237014e01e25abc1570fdd01e623489bd02520bf403c80cf07d52d5617e80ef81de02aa5a9c9bd13392bce5798aed16a12d3607881c48cd319a413b866b06e70dcc7364b4b93da2c1c46a41b38fae06ca5a4c6670cd52d1e4318102841b0e7422f814713d1082e106820b09292cd659f843f066d2cce5a18b4513da2cf44cd8b388b8f2cdc59f85d90b8e03d417e499b968a2b9c4cd40e381c6037c19b45a196722bd42d04b3185861994125cdcf049637421b1c6b906c52bde0ad8af6965f20d43054955967a1dfc4aa42b19ea23d1c26b8f57056121d643a8826965b0e7421f878296571adc30842b19ede0ac217cc39d05f11f963f28b508e37276c38d4b298fde041a0a6c14d168512365f3848c829b1af40a6882d11ae1cca39ecd690e79036e06780da8a7f14fc3d84685910a1a1239ec89b0e79158635f88fd0ac12c9e2da8856964b092c1284b2390220944590cee9080e3baa4f9ca6f14c91cf624b88530fc512360bf8183091917467418e790abe3a2c58288af1d9a27ca2b0cf5b1e8a3db47ab85d110ad05b67748eeb10221584264416182da058206dc0db07d5139e43384e68d6b1d3c3ab8252891b2d0c39e862f091a21e435a825293e73b8458c8ef71d9227ca58fcdcf1bb1078e12d825283af078c0eb4b1d842606bc1294af187ae2bda018c03115e12c6e334866a948b29145258b5095ef2d0c57b824e956b23ec12948f987fa3afa337c7d70faa1f2c47c8252856316d4338866f081e10f41584a8585ea156226bcb431ea23d5c26b49f39dba265c77988fd08ba3d6c7a28f6d1eae19c47b4840f0b6a0ac44cfc66f0879043619b833b021a267a2c7cb450af6163c2ba49658af615fc5a7489d928a2bd425642b3950a0aca3f1cab5150a2592020ca85156a0102335c9f30cd5001e55a8a850fc6001a2d4ca85156a16a2348c9f30d21118e4f9846285572a1415542b793e62a1455a87e3056d19a65428ab50cd119865428ab50cc116965428ab50b49226e542889c91332a1455a889a8d032a1455a889884df2a141374497956a125a2cecab5150a1672250cab50d01002e55a800b1b3e36da207c4a1081d10f6250843c963327cc75b4b17956a3672585cab51b352c164f98eb896031bc453789e308b52bf61358a6495ef127435d862c81931a840b48a310192070a29dcb450af616342bb43578a760d5c1ed4af180861852577cb450aee2e6c1574aeb869a11b23dbc7d50f6d187e0b2861e8d0b2c4c3424a1b8c76190c4a28a1a95d312b40b4860482770a4c09d89b095c705a429b4adb82da187a3d9c34f120a1eca0a7c4ad029e12c214ecb3f087e1e820a3cb450af615dc0a384b484ef2ad44f98a8504ee19ac55e829c90af1284338885695b3198c1564ad784ce1cca56ac03f159d2b4e0b1825095a32d14572899a959f0594566c50903852b2e5108b3e92870414059825080f301e4032894282c3058430f4ac5967e142419a49ad968a247c4d64abd86ee3a0a250c4a116863ecc58a8fb48943128459d467f956a367433f45e19b92178255dcb4513da18320f3c583168a251438e8c150bad07860f381e084971f6c1258b3a829b05343424ab988d223a255bc1650dfd2ad66c887731b25224659d8dbb1b8e224253ecb4514fa15b2031c06304a12ace47e8f5a95632d1423b8ab09527060c0bf873d149a13ec5494ab1968a165c2114aab889624e2554c6f10bed1e1e0d08786954719941614a9f85b6160c25a4a9d8cda0b221f9c3f116ee0fca549c58305b611dc25a4a919b9e091c6e8493b8496368c6e88dad12752a3e59b8083089603fa546c167038d0aee5428ce702720aea544c5970be12a1e1598a85998202fa541cdaf1b8628923b9c77316792a063aa8e8e88ab160c23b8455173615da53fc9290c65026e04d83e894fb2f0c295476f8eda1dbc1274539968214e4602862694f72d044d2849494f31bec308430783420664183402d80b200b419d405b880e25e402d4a71966e04cc5194a6d80ca28ca533ce970a663a6252fcea50abe3a5c74c8a271cee23ec4938a57855a37646f74a559d2e26d474c4a53871a08fa32dc65b07d10d8604e8e8306c2216c32dcbb707d5188632d86208c07180c30449c78c3a0d4447045ef8bde271a528c1650959292630e804f11c9291e1e0807707910ab63f182ac85871f8c16142b58fc60ad2343c7e30d0d09d63f1827484ef1f8c13b46698fc619a214ec7e30539290e5a18b090d091f8659b80ab0fc129065a08ae709cd180e5fb8602878f2d04128835f05aa0f1a148c21f04220a4202dc05b04a128fe17282c6947b27b454c8a62947717f427d84f0878b0fbc1f6846907ae23a2140c3c9078a0b541404a398b02173251bc2f5071128ce59b80390d9d0e4e1c98923168128c635088b886d32d1448f8368945f2d144958608901337742f085ed10110f862cb83e1167528b602a8106930b184c4c24a2b8fd22ce2514cb3b105a1dec12786b708ad1d766bd875d1af9289e74b89051d3128966ed8da30cbd288e30c88e08c632d0c3168c0d0c61)))) (q (q (ReplayFast.packedGroup 6 0x29a40f28b3b04721aec50287cb028e05a4256857f0fde25dc04f81b50fb2208c25241e5813a0a8c2cb8977116204d409b816712ca12b2086c39d0f06110421b845f017a25bc0a3820d13aa1fbc14a8287039225dc454870b101e059404c8a3f047d033e04e82a30b2e25dc45880f301e202aa030c045167a145c2888b3316862cdc26a84cb09b6137426c8b3f00c22cec104810d09b2136c59b8b33167e2cb402280611676132c2ec8519167a2d0c55781e5155e2cf45a180450e361b9459b8b33019e018459d85170a22135426584691372270c59c8763103625ec05f894b121a299432b8a6b14ea07ac3e58643143605a43538645095a12c40a7857f11061fbc07741e5933a19d433b894b16721d8c40d884710ea21fc32b88e9128224fc48285ee821b1e8401f844708a6252c59c823904260acc4a681e5028e275414d810c856715ec4b289d505370a1c0e24263902e207445b8b5104c62752109c7630cea1c64135890d04171aec4c640ef812625da067cb3d0ce5018659b84cb09b6176459f8045167a2ccc26e8597041619cc04e82a301de2cdc0228b3f167a2d0c59985110a2e2ce4105867304120a8c26584db0bb2135426e8aaf0e36018415185170a22135426584db09ba11a44de80cf115202fa030c99d089a02fc14d845900c2252c1eb887f121a09644d9897b05ea099c1098a8880c3271c083813512ca04c4030429b854602742ec85170a22049445489c7110a033a077c7a1143200fc14780bf133a03bc4bb4213858e085c11f40cf854602740928047167e08242ec8213019e094450a857f0af61fbc4bb80be8427165c1f483eb05ea079419f8ad30dfd082e26d829c8413013405c86e6840f27b40aa415793de1ff20aac6e511a1054e34f86af14f1045610a8ab680cf14d41ab4045967a2ccc5a184d509962abc3788067134a276459c86771296081c104804509ba136c26584d5166e2d0c5998b3d00ce1bc44ec8aaf167202fc33986771296081c53289a50b2e085c10a809d02a61ff448686b914f205a434f84ad0962053c2c1857f022a082c44e854b0b7e1fc43a3832502aa187447287f702ae238a105c09d155e181c14d861d0f2a1e4c3ac823f05ea0b1c36b8b5707ae228455c4209967620b435e87d30ffa243453c81690d3e227425684b10b0606cc129820b149a10aa0f2c54b05ea0284256415787ae23720aac09d16ae041c0aa87ee82a7210c0a6ca85047d011626c84dd09b6132c26a8b3716862ccc59e80670de22abc59c80bf0ce619dc4a58207134a055c0a684d909ba136c26584d5166e2d0c5998b3d00ce1bc44ec8aaf167202fc33986771296081c4d281570b2e24dc04e82fb041216fc41687f1018a08dc3a38267014e011404e8465050a258c454861d069a0d7417e873902a6121c0f282890afe2d342e640458ffa243412c8a7902e605a434f817509620c9429381150a3e055409188a9008a187412889430fee034c1f5420996662abc26c84cb09aa2d0c59e80671672165c17d8b37134a055c378893709ba136c05f86771296081c5328a730ef2181c14588170ffa243412c86b9053629e439d861d02d21e4c3ac81c91116084c0d286b506b617e20a6cb3b105a1af43e087d30c3a1d6411c894d128a160c0d9814d167620b44d28b430d7a187439d8515056611943d48759073a21042ac89e9050e07fc09a81c9041204aa159c8df133905363fe890d04b229e417a869f0ada05343af423995ce2132104c165013208fa103c7430edd07963d485150fde258a0abcaaf0e6a252a033cb3d056619ec13c867f162e35a46b889d1161636cc2c586f11ea22d0c59b84db09b22abc7378067167636e441686bd0f821f4c6e3873b10121a1c3448b390bda0a7450c88bb1dfe252c75f867302ae339c741813900822d4c6d7899d1daa24f446788d71bea3a64521842b056a1a3c7d081e50eaa118c6d184c91d1e197c3498ea50cc62c141568ecd1cee3b847458ef71d42265c58c85711d923b74779845d058a3d6c36282b1059219b43358667058619946f2415789b62cdc265834f0bb1045e000890c805f00d40174067966e132c26d85d9167e2cf43788b3316861374557859716720a743d08a19007e114c4a586d116aa19cc05f828f133a299404e8067022e1dcc30385bf01de04a208bcaaf09ba136c2658b37167a2ccc2cb8b39167e00fc3d084530da22d5414e8673017e28644ce8b4312961bc4532809d00ce39bc159867b04f219fc58b8d691ae227445858db30b1604e467380411b5e1784343868916a63b541478e8311763afc77f85d91ea2135426c8de51be60ad43aa8e8f0d16118c0ab8e831d1e36bc04e86770b2e045c3788aaf0ec61dc43fd876f1b763e8438c887f1b862a0c7a087b3104e297c6f7858f1b46249c58282ad0cbe3b3473b86651dc23a2c1618699115e25cc58c86db132e23f47ad86c516ae18744ca873311ca132413385290ba22d7411c41578c0e16fc4168b5881df03bc03c40678bb2045c1458817103a22dc055806700f2055c149851f021a14941318209094a08841034b5d81663d8a5abc46d16ae04925aac6d1166e2cfc01f84db0996176459e84dd06920dac1a68b5496b702740924b55817e19cc5aa846c8da32d0c59e84db166e0a7450c894b167e1e842298b391666165c26585d90de2) (q (ReplayFast.packedGroup 6 0x18bc5f3842a8a3f1d5428f4abb968a1dfc5848aba85772cdc66b82ba96ab006c00c801d101d2d367528690965f2a8c2f68b3891a301144684661967219845974b338bbe39ba597c5ed154528460e588b914212c9659d8b430d7a1f4c0edc5db03b618fa47bce830bbe2d220edc1a903b519be47b866e963f20b414586068c570c64596420f82f613220edc62b041e076c1294b198072070215cc81d0c0d0aa615c82a883371ec4309819a962f024c0954b1585fa04b2588c16505e92c2e19888d2960b059c25880b1038d237e46f85cd04a524f6192893c919f25145738aee8d632cec41687630d61101e1ce84068287050c67e42ad95b2233c1564aeb87ae22144ff440788be23aa0fec40703f92b5e77982ca88c302f42304ad393823a3a51ccef5059501ee10b807a927b184c47247d5851228e2358cb3b0d621f5449e414d861605323e7c6ef0f9d115e5ec8456912b2cec2cd889507ae176c04f83f08337066c39c48eb8b2e23aa2f7cb3b0b2e08542f74acd8ec61edc32146a98c7205a440f45438cba169a07cc5430d520a2c43b80f885431bbc1278619105a0a82542c0b715092ae60558250911b19dc33a890d0ea6219c081429d967e0c6414e47a58ec61edc3d2463196861af4318448d968612344464005800a2c7a55bc2870d9d24f622b8bd908dd1d3649e834e8e971d2c3a68b50944f09bc2e5451f9d1e1036752877488071a7447f8a270cce249c55141fd881a100c0fe434986922baa0b9c1730a3d1ee673687b8956b3bcc7ad845d05892ab61c780dd07dd2aae2108a5e951326f45104a85813204aa318cb43162622143184a7b8b1a1fba52fc719121929167718ef6933325bc4cc4a43813a25da512c229025921ae6bd81ff1af91ee62d985df0d391e6658887988c53269453d8bd70c5100166dd8b3b0f72001451242819682112c14040578c3a0f5c02b427180260054138468782f221aa0a9c9f10eda054a15fc687057d09d613a82be8d131a1c344440f84ea1a2215cc40f05711a46582869090572c147674775960a3b3214cc299162d09e613c8b16856b37d415a464b9b0e2c2a2cdcb43162a166c59d43879672185c325838710562d020d9c1b3167501e64e28078878b23cc1e246ad8eea1ab23bec6fd0ef917362e68b4091bf237c5a0420d907a0832103ca99040d287e5448b3a93972aac59f445588aa2d124acc15d12b11fe655689ca8b5b007c3fc411588fe04520a2c5ad0289082e4f0820a805f02e40174a1b943e2cf2030c0611031250e0438942907700e409981f1008e01d2161c83b058527a625e84bf05f91df630c882d0f81194e3f7888887c72cec3be8653105a0f8a473c13311cd27465228f64870b2594577403d807a0e1244cc8990585273e59d8597046d26e625f84bd04a117462e88f628d0b2c3459745a98d0a2d0a2d3c5a715050ab62d482ac8f7b26f43de47e58d721962298cdcf1ba214c43f249a1892e19724cac65f06b6125a41dcda3113116be4d2899c882723f47a28f5b1eae3db47b485af0825195659d8b130caa20ec35e867c930f121c39c48a594e20d7a400c8a5100124ee0e48b63038d24164e78b0a91ff3a8c58c48f98b7e181a2face770f51169e4678dd8800b125c002893b114d10f667e814119f5104e20985a7081e17d415c843d0551237e434897914f512be25a8b85095d23764d089b9133907f60fe8250888302745ad861d08811736322897f111511061f488b107ae097419288e4828b141c2bf8441051217320a1ccfb02860512351c24f031e1a8a46bc3db11c523465a18b3d12962aa2467c5ed1b75156e03f891888e73d8c7b28473098a130c2ad48af9b9e3744450c247164904560c68114913b117c47546658546048a293c2c3049a19920bac09d054604920b9c52702ea05ca446c18502fe060c44647b99b76376451287b9124d220e26184b4908f1e4c3ca8624853707bc14d4843858a3d6a10ec21d16a1210674b88ff1d31202e1ad85a484171d9410544ab89622f0c25547d98fe610223e5ce971d32289c55a47b99016125a3d9c3d70cb50dde58c8377115d1ea6745869c8e173ba477586ff8806102c5a746e7807e2b32368cdf30569016e206805a8d67361458546af94ba303c52c45f9874217e204dc3a101351a767508b188d330a8c142467f901e0bf4077466b80de021c479466388d2109c4ce46019dd23bac591840b080607f22fcc09907d117be0b885f08ba307ac7b2454b892e36ba2a0c4970cbd14d605482348a533ba4775881100b514963338a550cd5146673c8e8a80b725fc02d4187830e150226ecad70469135676e84cb9d422c647644437886a2b7220bc97f082d0d763e9821286b735ec6be88a704b61ad21abcedd112d0d3e6f782ac869b125c6d78dc2867f0ba41f44145828a2d3a159c09d0c010a5617482c684271acc4c3420d961e1ee20f5c4c3098a09420f2c2930251051e48287b0821b28645a940cf91f61f12030cecb1dba1a7447c8ef2808b2cdc26a84cb09b6137426c8aaf16862ccc59e80450a22145c03089a502ae033c5a18061167a2abc0aa894a819f2ce4339896f028e19cc0ab839d017a117c3c18849019e276c4f9876104d5033e0868b4b0472033c59d414794422d4c4a584691372270c05f86750cee2434135876f04b227cc53282f514e6) (ReplayFast.packedGroup 6 0xb740fe407d966e00fc5a08ae7167a246443b807d0b46034c59b803f095e09a409781bb037a03f425e8062811f2cfc4d28a891442198c4e180bf0cea023c05f8b41005202b45558b42811f129c5d4808f123202640eb86ef0a422ba44bb86f7163e286c07481c4815b2cdc25784ad015a200c4608b4289ef04c458b43f582ca09a216ec1f90dfd034e59e8aab168500ae0168b370ace17e401684e9099e2cdc12485650a9215542b385ab0b6e2f145d08027005600a4069802d005200ac013825509d22cdc59e87710aca15242aa85670b5616dc5e2891f126624d45c588f10ca21bbc1fc84f7114a0bf41458b71020d034e06982dd16ba2d0a16ecb3d0cea1dc448686ef0c722aac5a140d3966e23c459e867304aa1dc41fb83f907ea2adc06982dd108a0bf40fc816703990b7608385bf0daa0b74582871f16850b761af82dd00ea0484257871f168517e659f805d174e0c02085c07f01fd034e59b8b3d00ee0bf427b867480ef2cf43b886cf020e0a2c2df87ce805b2cdc016810b117500b64be85030b862cdc12485650a9215542b38b3d178a2d0448f8a19017e19cc03b802d167a2d045558b42805b12bc1348a1502ca08fc0168b3d0ee209a40b486eb05fe2d0a016c90d0776198c5d485f90f422464047809901a603b4128802d0255171e04c861680ef25f428185c3166e1eac2ec81a11682247c50c80bf006215942a485550b5616dc5e283bb0cc601dc59e8b4115562d0a03bc4af142a048407a8251012601dc1f785c7050e10023d5cb41123e15245e287ab16ba2d0a4bec549178a2cfc5d2810b16821eac5ae8b428f572cf433a8771121a1bbc580863989fa2d0c256816905fd129e59e8ba9047e096448641d796822cdc047809912320fbc2908877035a17344be87ab095e13f42568169015a020431c82fd04a20a2c40e88170fe204ac2538b510c3a2a540eb4ba996822d745a1410b967a2e9459b82490aca15242b38bc502162ea45d58b5d16852eae0d08b37017200c44788b0117552ea65d3823f00b9042e2e18b3d174a2cdc3b882490aca15242aa8567174e1e1c5d488f114322a244868663017e096437583ef11d608fc59d80330eb22c7c08586ce9743159c5d38ba0956f2cdc05c8033169e1fbc55b4bab895e13f425680ad06bd2ea61248567166e2e9c3c38b3d0a9215542d585b7178a0fe402e8911047e0954019803106be19d427bcb37167a1dc437784f6974b2cdc59e8771049215942a485550ace16ac2db8bc5123e24cc49a8b4111e21bbc1fc805d174e24443c3823f04aa00cc018835f09ef2e9406286d50c0e0a2c36780ab09ee1fba5d2c26701522e942574ae9934a2a243318b9e8b4722dc3b885a315d12e9e04c82708ab724444b7855b047d2e8602e823e849309245a147cf8c0e19d437742498a922ce41248001167a1f3c59e86b912191f3e33a867706621f3a2d1c771116e18142d188b88f9f1dc40008ba517421f3a463cae5118d1e163b8824f066223143ca8a5a84931e141698b40848316b41208249169d2e963b8824f0dc21a943e748c79256231a5d1c825106a173a3c2c78505a22e8a3c2c5651746032c5d28555167a000459f89a5123e1e1432382e107662ce45208675121a19dc33183e9013e027459d8b3d0dd620b4514878d0c0d2e962e18b81167d2e8e0008549167a2ce44868b4302d6056c3b8800113ee108452d8ba182d214325cfcb3b013a0a8c2f888b094b71ae43e741e18f460784129485b8b2e216a283c44f0a0d15666098a5a890312042ac490f966e112c039407780ee01b41f747658eca2caa1e1cb41121e0f0a404cdad112237244044b9d84ce1af41184b9b803e0064049835f07dd18c65a18aa70c6101c6036807107852e664de888511c1169e2548a7703911676543867b1ae21acc6d7859d0b4e2ce20d6c87700fe222a0d1c1a3035a222a156c5a5055903be09880ee913336ec44c49d193a23d8a332c0970cc92e5e16c86f69243339c09c889a91ef39b447b4761968224843b04b9387da0f5c54c842a972321fc3a44b8f816602a411945f1967605bc2f848ab968a1dfc4554b8d8efe1822031c1cb0156018a291cb451256148a517cb45160e28ba5c5c68307ee23c2546c35f11e102be1f7846911c1029605280af046516261af87011519141e2838588947b12a427e8a3c97131e1c28184f0970f2d1448f8b78970b2b9c5854b8384b20bd225ec4bd0fdd284e50984ac9703244c54447a586622812353c6a70f49185605c861496ff118c34944f589ea0dbc2ec4b7d93ae08fa320c6410b4116562ca846b053d0f2e18883cb13392dee5a2877106d12de65a2877116ef2b9c5ac44d588ba13547794a0b8b7e282a34cc92f00aa2ce405f869914362cea535ca6b14c919ae33582508fbb1f7459f4b759036181a5b8c5bf0c0d2db62df879a96d712e429e4b69934a26725b3c677121a0424319482380aa0a8c5af463d9046181a23ac13708e918d631a863d17f22cea5b2c593169d2d8628185c0946f165c51b4a0d826228325afc46516b5104e76a80610db61174165841282871dc440d814295fb29bc4ed8afc8a87368c6d6854316712d764fa87fc96b3175c60a856e96af04c44d849b9817a0a8c04e845f1161050e5ed8606828333f467d8141028505263bb8a58828705244dc81428c5f))) (q (ReplayFast.packedGroup 6 0xa524d7c1690d421b9a01bc1a1063a00da4bec63f0352176a123c2470c8525a65a289dd15a1259e2f689271676000c54882508df327bc37c49618c9a25a44b040f181e203a4179495d8dca13424aac9ef14c51d6e3b18b7483c71d6c0f188a6928f24ac314462f8c5e2d0a49ec9e90fdd249659b8131151d10765a0843b083916be4de89130b5d246623387ee8a372a8428d4917871e15ba28dc51b13e523ee023810691af0c645c44517928a2b0c2bb45118a22145c5a745c186421702464c23f0bfa187a3c8cb3b0d7628143c8863e86cb2d041c682d30a1a0d94478450d85a614322f4cb3f0a0600fc2f448c58c4e21dc07d48a5895213ec268488d8ab2102243ec677167918a6583862917ee1822432c69d080623ec74b40e58ee22ce206fc0df01ca0f02054cb3705fa02a41284839967a19ca381cb3f063a1c0a3ffc5970e821f961db8b448fab16345b247cf82ce07b449d47c7939a0b8419b472f8056138a14cc2991af609e413d8d57172a35f22b3c72f0acd0ab61568b388f73056c52d47af963e2cf2340c913111905ce55781728b3b1a042ce47a582b61e923d6c91f17150cbe340832e8f5705f449e4785946e2d1239acacd16711cb64ef8b908287050c59e44f5862213d238fc31116c1113e22787d485730ae459e4685954a1a1237cc915168d1bce48b8b4a899f251c59d40b78732133a047c0b7011d141e144850688af2cec22b863e89030e7c2404327864e275a343c15d0d0d18a64d78b448ba7007400c88a68ab3008c00f88a6886f00fc37c442f953227ca214c5990b222752080c6a10201109606e86ff07cf18a45a041c9896615640e4432b8ba6175a194ca0916790c7e5a186f306322cfc59e86f106462a84195842d08520ca427287090cee19d41368a6514e61de4339809d131e2644212842f0b0a24341f38a5b0e822bac18f84111672187447781230b7e181c40b8795086d1c061ed84a506a51bce59e876b12962d0a370c09d13a51b5e4f18ad08aaf166c2ab46418f722cfa31cc9450781185e5c68b448bf32d645a245a39ed23e7c5934567904a1cb446b4009906a00222b2c4770f59135e7a88f4709ae3d5c7b78b268ab3017c41c455182d22caa24fc49f02ce126c4788a470fcd1526281892489ff00ec19a44e99532252c52c44d18ab22972267c07f00f512f637287fe894f190459c4489802e004417a859707d1106e35985ff1209102e3798b3c87db0f5c44283ec86672d143b48b0906650f2e09b845902510efe54d89ed0e6907963f781e4868b2cf43b886d4865f16741a742dd88d226f41f7410190360402140c9bd077621f43d7863284d33bd422e424986a62d0a042c7710109086e59e881b0ee2255436a85bf046d07f616d8a1483af0bf403b410191922ce2069c91f16820b645c54077922208fc0268106805700ac59c405d966e02ac080402b967a19cc03b8b4115ce2d0c33b891f0cea2c2c59d809d066200ac1708b37037609640bc80bf0ee209242b285490ace2f1455586eb06f2296c0b484fd096603640eb816900ba2cec04e8b3d0ee215942aa85670b5616dc0d080331276070c06480b1025e0a2c30385bf046e22c40a880d283af08fc03d808f10ee1b5c59f84ed1276142c058828b04a2181c029c5bf00a5034e22c8b4e80ef2d0c02e80d300560b8459e8771049215942a485550ace16ac2db8bc5154e2cdc32888c1174e1e1c27e82d90cee02fc33a81bb066205e412c86eb06f2296c3f2823f02d212cc019893b019202c409780dd155a0bf4480846900ee06f630e88e0837719dc33a80b282030bf436740b38662093c1db86568153020c07f405d80ba2cf433b892b00561dc433a80a902f21bac3038785168502a617081bb168501762e180d3167a19dc01582e100ba0eec4d589a30cea02a405989f7168502ce5f78771104a20d405987790ba502ce4de892b15ba2bec1ed895d082102a60dd8b4280bb2cf433b805d02d62d0c5838885154e0cc4244405d8b862cdc59f8249167a01744888835104a034c33b89bd125600ac1708771178a2674226810110ee06f45e28b3d0a9200ac59f8503166e1dc42aa85671686231c16b82fd02ce12cc05480b3083506f6289890d10fa1044319821b15820b6c31381df1682259c18189a70aa104062268b37167e00fc281891112561dc407f8101077e19d44628b4281a7034c5a08b370492159c5d380ad00b906ee49584d081a7034c5a18b3d12562d2a069cb430ca2170c2aa856500562cdc06981bb15ce247c59e8865118223cc33b80bf0cea2c2c59d81bd13060f2c4d28b3f123e0b8436e832f068a119412485650ace16ac2db812502560a4c09b805d015a246443b80ed0c4e102c27f41bd967a034c48f8ae700560b8459b81bb0aca19dc33a8b0b16760924520887700ba01ec05641bb9686034c59e85650aaa00ac1d988c111e5034e59b82490ace2d045d3805d015903063808280815b0c845be408f81161f1a03ec4fd14a100b657286e115b900ae59e8771049215942a485550ace170c5e28b37005a133c274802b1682247c57388dd0ce6023c2e1802d005613a426782490aca15242aa85670b5616dc5e2807d07ea2d0459e8aab168501f659b803f167a2d0448f867315ce0c04488807d089a0a3c1dd8919013221dc076812907de27342d180c10816) (q (ReplayFast.packedGroup 6 0xa94200412f921a02fc2348465037621fc553899d0822238444f861d006e2cfa080c301127103de33a8677155d032e3fe8937168101461ce89b88087094417e804308d9009e2cd8b09160e2b1c37d825916762b2460a8b0315f2298c0158027071e138c59c80b711aa2a64532805106021b8c59f822714e6282c234899d13460ca421a4051960e2c2459d802b071e166c27188d51532305456386fb14ca2b2459c8b0315f21bd41138a73141611a422f899d13460ca421a4027968202fc2cd8b09160e2b1c33986fb04b205e40b58b3b159230545818af9005611dc27e802709fa11dc05f86730df6014456480bf16122cec10b8b07013a0e845a085c710ee040459c8153011e05e40b58ac7157e30545818af90b36064c2778a9b0f721ae4210832902d21bb459f803f01960b8445f853913060c24532821f04420f1439d873912fe25e430e8253050a1ec2065c3370bb212c407b80d50e1e0702028cac916122cec10b809d07422d042e3887702022ce427e859b0df605e40b58c150f721ae454d832902d224ec0288b3b013a2ce4047828b01d6181c1c385bf018a08dc09681d10fda18744c340518dce1bb459f4027804e2cec54d8051073a0bd415982091211014659d8193054613f404e8a6500a207b40b78b8f0f9e059c0c587130e2a091a028c2a3013a26e44588469051e288459f8209007e0c0440040278f721ae454d80cb159205ac60a81790f7205a435c8b09167600ac12c809d158e166c2a6839f0ad60bd43c380ad04fe12b4259845b01b21c4c013893b006213c43ac812f0162014412882fd0b7e03144d8846702e5032e0658a650b7e181c141822f03ba07a4110843511ba117c20386e308660bdc59c844d108d032e0b484fd08ee2cec04e8a65141e1c4c06584fd1676027400881a1004e24ec59c8759014a0ca430e88b10e7211a422f822112e9032e11f80cb08d2117c510899d167e26a418082d10f41032e24488b101962e3c2584a638df613a2505c09d0cb60f5c19489e787b61294474433f864e0cfa4bac309133924262348aca9003279c11f470f81622422376c877160e0e845a08ac7157e30542cd81ad0dda1de45398801086a25d41e2402985c20112013c3010dc608fc59f8027005228840e18a0b162d04060808b38886f0a2c0b4870f086d0e8e48f83a294832d041c78a8c85ab0b542818ab8946b12a427d8622917f21dc03f8a411671042e59c88b9117d030e59b80c3021526b653188e086d32d14136836886ef0ddc34e4937805624da4a7cb45073a170c2bb406592661cb202cc05900ca11b2221c94f07731a0c5a241a9954e2cec1dc887116121af43e981a9100a110c51a48ff802e003c0098b4506160be2333c69d11fe2af43334461887e118246ac32714450cfe232833e82ef05dc0b58b3d12191d7e1928353154e184c3af48bd8d7a2d0a449c91f17091cde5a28b7b182a26b2312c9450b060ccc12bc3311689089e5458a6914c901a600d801d05fa095c145889310ee01a459c88bd08962d0421f891f089a2b9c312881d102e1fc43fa891f089a19cc33b826d051e23744ce88d512ee04ac4e182270c3a2d4422d8aa104421cda58fc45f025128ae0c28a2a96333ba44ba8eea95d70b5c1284769840a100214fc2a5053d191e1db83e487270e4c48f8aeb07e50fc61f88647013e166c2ed46099ad217fc566455590121b42295c59b0aaa18221c4c31f16590a362958bc5071102ce5a1828d016515ce584876913da25ec2b94b1788d22714092448f8c2205a41e881eb091d2bee4a28ae512991cf639e865e95d70fdc5a0409596760254037823695bb1bc454d8a648ddb1bb45324a2385d21c1a4ecc6f113b11a364428aa714451a2e14780fe8a871a2c3468abd1d1d125e6ab865119ce09bc482854315ba204c15d849695d3368c4044add8ca2339c13789050a862cdc09c8040845b08a4116812295b7166c2cf433f847e0bd419f45d5954e1752174c465013a0ba424442e585ca28fc06b86468b972a1c2e54ad1859e22ea4ffc39d13fd0016002834e959b35c43594ac382122882560c6d11bc9150e2a1834f1bc92ade5a080dd11e12abe24e8a58858f0c5c1634aa58ce62cf254ac31f0f05231659f831d139512565a0849513522312544c2590cb2184411f8a3382d214324f9cae516862774544479f86960ce226ec79f09b9052e27e8203163101ce06e835f050e052c519406381fa01cc03142f9968a170c38382f88d5f2a8435747a99b8e3772201ce830bbe1ea2043c9f3080501be037808707dd1c7e185871e83c71d740f14a8f859e1e82544c59b0b2e1832314c62916892986254850314c1298e0cb88e88fa3094c3db864d0fa11c6e54d871a94bb1ddc5178b4284171bec10545e5952217944934a598de22a6c52c455d93ea21fc2ae495d94ee257237acb3f089600fc37a49f1866218a21b1c76d13e20d8a166c2cd147d058e0b18ada940f35f46bd8dcf1ba2092c3f684868b8b0b840b48a070b89296e2c181eb11060f440b3825091070b644414a379682160c42840c181820712504cb41128a0b6c17949f3957a1a724f4c9671545278e5178b4290cb3a2c34e88651d31259e1258966936f247c4db441f883e11344ce49df967a19ca4ebc02101510a1641985bf105a0a1459d49cd930208fc17a829585a2) (ReplayFast.packedGroup 6 0x445a040278f9e0bf2006c00d13da2962006c00d166d00461fb890a801b2ce4016802701ee2cfc1df86771672010433a8069168200b40d581130c4a11dc0268011001e0034339838f005600cc27e850705361f3c0428069005a06ac0898b410ce611dc27e87cf0cee2ce402086750c4a0044007800d06621dfc35d80d700d22d04339802d035613f43e780330cee2ce402086750c4a0044007800d0efe02fc06982fd00ba01dc14585bf0df6181a06bc8d30df618440b48795095a181c16c85bf03ad021648688b30aba12bc52088c303e201dc03a82a702422ada013c085154e010435e86750cee0cc401380d710fe18b206bc0410d7a20b446086750cee0cc433980691682009c05f890d0dde035c26f8a25126d02165538677008219d40348b41004e021423b86bd06621dfc461813109fa04bc43f862c825f2434377848e82272ce40138084805b2ce408986750cee0cc40348b4100821dfc35e8625025e009c020830b000200b411f412f921a1bbc5444113804e01040348b41016e19d433b833116721dfc41686bd0b3e040445988d30f1e1bc430341018dd618443c5860681ef01a45a0838f0082112c33a867701ee082459c8101013209c403f85690a9e0d0c1de83c316160d7c459820b03f9040633b8675004e0c2c54c802d047e00041678af1058d00b633a867706621dfc12c88b30376234c01682e1128a01f207bc47700821af44168069168219d433b83310efe009c37887890c3a03dc4be8aa7105a1dfc0d488050fa62a4c12940f7918201a45a086770cea19cc225838f0082009c05f8b39010a189449b879703fa08a458a40d7954e1dfc35e882d12fa1bac1ae406980822ce45738069033e2132034c041167219dc4494053954e0a82020c02700822d0433a8677066223b459c40438f0e2322020cb39004e02140208b3b071e01a40158b37019619cc01386750cee0cc405b8aa7013a165c05f844d08962cfc1dd804300ca10844864043926e11dc2c1821500a6000449986570e0e0a3c02184a915b9014e33a867706621dc4553890d0f721ae40b48a3d095a0ebc1f6862c80832cec1c7806900562cdc06586750cee0cc405b89370b06014c00089330cae035c0208b3b042a01a423b86750cee0cc43398aa70b2e02fc0bc80011266195c1408707025e28f402140d78e0e0b8459f85091189014e59d80690b060e3c0138b370cea19dc19888ed0f2e11dc33980b70ee2027405f890d0dde1ee435c8379151205a451e81a100660f443f0893b051602c43038053146d021633a8677066210844598084819710ec54a409b808e11c2034c9ed0ed5010659d8b37008201a433b86750662009c4768b3880d32d0405b893708f20854056404193da2962013cb37004e2434089816f01ee19cc05f81bb00d2010459f408785ce035c1f5406996122cec5638c15019501061708001160e2c2459d809d0b360784170800100562c1c5848b3b158e166c38c84fb00820c442ec834710b6026c2a681dc80831c6460a8ac710ea00ac5848b3b07123bfc170887f0002368c59c8e8300821134223845300d215341d081dc80d313ec23b8b0916762c1c49b802b167202745638ac9157e166c1f78521107e2a9c0c581d11162200c14982a50c3a2d3c47283830bb20c0404785c704a221dc001806903be2c741c3404196122cec58389371d7e13ec23b8f4119ce09bc33d82791b6204e466b82ab08362244005858b1cde1a241708001013a3b546dd8ac90b36010427d82e10a9a0fd40804041973e14846b4804112ce2a0c32f8ad9056a270473b85430abe3a2c23187751dc21a5c4b98de5010e1b6c0b989971aae23f43d0803f06b609dc19e806100b211740c58f4506023d7404786c504a217445828f51111e104a0f0cb41071e1a6c22583ef0a12231401f8787061608fc19e805902c20d7a0eec477008a01f41808b8883a3006c0b384ab128614d20c5c09d00261e1c0b28163103e1bc447c88b082e70d1410d85bf018a029c45841018742040417a411381ee009c563846908be24340dd899d051e0b84089838f0a9a0e845a082df134a2cfc0b283010f41044e339845f004e11940dd82e1158e0a3c234899d121a21fc233845902de03dc0158b3916122cec2cd80bf02260b8443f802b16722c2459d809d15922afc60a859b090615e45538411135a227c1088b3f0a1205cc59f821105c22cec04e85810afa062c1498b4f070600fc19a418b89062ce41188b9d011210ac40f85c503c105ce5a087191282059441f857f103e12ac31d87e9046e08d410d829301461e9c49d411382e602dc2e38b41134a11dc41f85790afe2b1c147846508ce11a45848b3b013a2c0c57c8aa70822238430e818b0b7e044c4dd8b3d0ee20ae4194860707b6144c59f418b825a2ca40748383067905ce22f8ac7004e243400080f7025e08fa0b7cb09167615ac07b802b004e2b1c60a80bf121a05cc22f879d071221240b78b3e82e7009c05f8b0716122cec33980f7121a00043838c15158e15a42a7856b042a085c0dd8aa70b3604bc02184a915b905be3fe8b4080870b8404e852102e60b8404e83e907ae14841f7830100861cb44518a151492200a021c035013a23142ec8337168211342298719133a285425a807900860484149816e82e72cfc39687fd14262d045cd804282df))))) (q (q (q (ReplayFast.packedGroup 6 0xbb438b82cf12620f5c3d088f50b9623a2246cb4313b61daa1e0cb4301f21c643b98a03121a1cac1e04173807e1f3c16d8172878f2d0c2f98b37168600fc28483c7091a064c4ec895f0ab62cda2f9c9d9167d156e5a0838f08961b7c42c85fb0dae0c02246c9db0ed50f1e59d81ed9686082c38c890c832309e45748ac0831f0e3c1af88f28217064401740f981f22d0c0858b43031e03e2085c9db0e32287c085418f84161c64486410b84ce063c486876f0d4a29e207cc6131686276c5a08b370ed2042c05b876b16820e3c59f80f90bde0c04568855a82332cfc01f844b05b61bd45d68ac482172d0c4ed8b41166e1da459d838f174e1dac07cc76313b62cfc01f8b410896064c28182090bfa2bec07c8a9912be12343db825304b6042c0f681f10be60f1c18088770d5204623b4c9d916851d7654c8afc8eb71c64105890c8eab16d442b82391f4114d659d87630c9a1f5c29a47459b722cec1e18a1b1aad1a9e0be81850d4d1536084854c8e672d0c3958aa70c26076a27ac9a109e91cbe3338ec8880b35c4202472d96762c4c3cd47298ee22d1232fcdbb0cbd199608a8665047d1c563b686fb0c0d1c3e23489c505811c2e3b888c6856b152c15a45658646170c2b24705820a12ba381c69d08a51bb654c849d14c91b263728a6a856b36ec6e186c905691b9e16d8583148d1b7e5a0844b00fe04b2230cad308c1078652b81e109e9155673b85548db32454081465f8a96197a36bcb4102ca0f24374835e8473247c11c455588261552364cda30a8112de25b8b4e8d5f2284119439b967e0b6c381839a8d3711fc52843c996820b6c2c183c8878327844c6412d96820b6c2c183c081230244098812c8d232ce43b187db0c85026e378851a803b007400d82fd017a026a2a4c549167d1a261e18aa31cde2cfc5a4888d04ed19ee5a48a91049615aa33cc00d167919be448880914363692230c40d10be118232fcdc309e919765a4897f14a90c1648983048c970f5c208463b88be2d6a31ac2db068118ae234845f1441188e3bb89e28c2317ac76a8edc8c1711b433c812a8c132cf433946038b7e20b411b4601801a17e22fdc4fd0f9d179e54c8b988bcb11a44de809d0a41172e234817480eb35ec6be886b0ed2229a025c1f1009601d21f9ce7707e5171e2c18aee89e3187427845c5943636ea2d9c24f04d62812211c38f08ee1cbc211459d952e2c34305415f8b3a2d0a007c00f0e0e057a2d2ce790b65167659e800c8567112c15945819246247c2b6457d8722294a2bcc1f916d5017e27e805e8ad7299c3644569967e0c6437a4567969a153c21942af95de0abc2bb877315b5157e1de86091aad12266b484888abb078c2a04555881a11842a7cabd1d150e6e11f85fd00f90dae59f84fb0a9d077659f836b03b90cee59f88610675091612284bf0735153e59f836b05ae0cea2a6c875049d14b627e852c8a8702fc4548b368a6b18dc39486348a2704cc47d43bd877a1acc32589fd0b9513d66d18b3914ae0d3c2f68dbb0a810ec63b183b0880b204c35941af96820e2c42841a3835e068c0d8886314510ffe37b83ff080a2752278c0550e65138e13c8890853f119c14f44df8cde1eda25ec86d134a188a25ac5c30195128659e800c891f2a7c50987e684df09bc359864b13fa289a244c2111ae2192c3048d57144d121e1df854b0bfe355a10fc4a1043d08861f782790b1607a4110448387de09e42c58891044104060808b3c80e701cc59b42ab84220aaa230cea70ee9114e753882a88673a9c348442f9d4a20aa20dc9c10a85104e4e08e9087ef1d542a143f38eaa3a4215acddb05690d3e6ed834e85330a646d843f1853236ca005c299001509e613c8db287df09e400543eb8fc619721e1c7e30cbd0efe3f18dae877b2a1c2f34393950e19ea137c26f0bcd0e2641a8566870f2e4c5a1412f825e2d0a061c3f307e1005600a80c286bb27c45a243378eb62cf2189c31313990ab62ce82ac82f305e43dc410393de040a187c91f04710c36495839286130c3c23042b9926e2ac2065c38b01950ace5738a08852b0c3414a42a793b610ba150c9b716890a364a38b44850305ec3d5427f8dae2d120d5c1ab168909d63018b4484e32d142cb821707420a32123c28d1689086e27a8b3e83ef05f451541d199ae24bc0d4cde5150e19ec13c8ce7035204e420d81d1043609d43b186d103ee1f8c1d88d568437074410d422f8b8618aa0ebc45f02e9050e59e8771045e1b64543867b04f2379466b8143076206a40eb841b043508be6f28d5704f609e40058da31b62162c13a86d110122a1c482421f8b16087a10dc27504361b42110c6d104e9087e2aa8274843736cc44842138de21aba108c26f0cf507de6d98daf0bc107a659d8db90bda1ea20f0c24b0ba61d742f241df8ec605ac36f86a10f49077616b85d883af002c2c58da31b6107460058db30b1506ae4f688aa8353339c09c82aa833f18040fb81f90e150636243893a80bb169402e418b91ee2cfa06dcb3f05ae036c19d41738a662b120b7caa7130904be1b386b90e760654109411389fa1e1c27840f78a1a02b206bc1031219034e03e80ac810b2a9c3a285fb04a501a618984bd167d01765978898809b2cfc16d89ca80831bd45a0402d82d2064c0fa870509fa24ea015c165031a29445cb893a8023) (q (ReplayFast.packedGroup 6 0x6945778709079614ec10b857f062e144451d402d967e024c2ef8b3700a2335c0d48de51aae09ec673826f04f204e41df85e10da239b41fb8e8315022d340258b450c32064c5a184fd153217ec33b86750ec617b477f8f511daa252c3ad87431e82243450185b30d76054c25e822714ca05a4016816d14e624ec34981f112e6368c1f58a571cee100c217899711fa3d6c36281590b2e053c75f8ec91dba3bcc22e8f451eae20a43aa8f691ec63d942e88a4b04b618f20accf511cda37942f6826f077e0fac52b8e7704f609e42f086d11d062a0459f8403085e265c47e8f5b16863b543a28aa30316018422e8f451eae20a43aa8f69105a1cfc3098472829f2d141c7848481272cdc73681391aae339c1378cd7077e17b45a18de510461d3473b8da30e8a2a8c32080930eb63d02049cb370272355c673826f00a2335c1df8de510461d3473b827b04f217843688413085e06a41fb85670a5e3bfc4cb857116862d1430c804b0326252c05f846500aa13dc2fd87631ea23b5447e8f5b0d8a1bc454d882d117a1ebc5aa85d116463db43aa8f691eae3d1422e8ef31dba3b2475f838f090a0d7c44a404b968a18642d585b703262cdc2fd804b01f22cfc0258b4107fa3b5430c8b37168a024c6f288130272355c673826f00a2335c1df82bb0a9e3b04741827b04f217843688ad3059e3b8477b85df03521a3c23186931dfe265c2b8814f08d21d8c7a88b4303263e847368e770806206422e82c51eb61b143788a99129612f41538a651e8229cc7a28f5710522c9c3fc87af1ed22d544e8847311de1ec207ccb410b060e3c07c844b05b60a1c51b8ab7070220ea0a7c619166e2d14025819316820e3c2c180110bf61d8c05f80ef0cfe094414585130b7e1bc4303409389fa064c5a0838f0b06004401385ab0b6e0154193846508f22a1411f816512760a5c0f981ef0dee11145a7809302b1026638382b8809718640c98b3709fa2d142d585b709d6026459f814f00962cdc30c84eb01321bd475f8b3f03a239bc6f28d5704f6339c13782791b46202436883f708c63b540c98b450b6e16ac27e814f0d2636b401f829b0bda014477f81391ea22d0c7d0846508b23a0c2488cd707d6295c2aa8ee11dee265c2b886bf034637942f6826f1b5a0fac52b8e771d161d8c34e8e971d32210437881d483473b2476e8ef308ba0b147ad8f6d164e3da47ab8f4503b23d02025c0bf166e1bd475f81d11cde37946ab827b19ce09bc13c8da310121b441fb84631daa1a4c6d6896f0c32064c2fd85ed00a23bfc09c8f511f422d14077856b00963a0c5408cd7081a0fac7708a571dee39dc4cb8e8b0ae21a747648edd1de611741628f5b0d8a135c164866d16922a8c3a285970546068a0ecc20b14bd075641687f91206098c30341a3813a1624458414f807e186a04ccb370c3213ac4b78b451686026422182f504b2196204ccb37168a02644d28619032617ec27e85ab0b6e2f143b18b4308b22dcc331894b0cea19dc48e81090eb616cc35d8169127607c40f981ef13aa25943ea814f0966221c2608386813302fc59b861909d625bc27e8b450b5616dc5e287631686064c077894b0cea19dc3a1824f0b6609640b4893b03e61bdc166823f013225dc53d852080a318640c98b45166e17ec0288619166e2d145a183c10cea2d14416839d166e117c30c85c31312064c2b28477018e13f41178b3f1686252c33b898f13221d0c2d98a03121a05a434f860712761e543c582af0ebe07640ea862516b6068a1e0c1930bf613f423b80bd08be03bc2e1839d16820f0421d88490b0600ac51b86e30266011c54240519676165c02841419ea223f47ad86c51e8a0ac44148f570592215c33685b503163da45518f63097605041e1457d8dca29dc376447b8d0615f40f3847b00f916365a2835906662b84380454f9b4613d2217ced5085d0bae551897912cd012e59f850903ba1f3c01f804b05d6203c0798766885f1b6c2178ee08a5f3b5434b86931dc20ff475f8554885f10bc2a7845282b305642c68aac87db14bc58c83ec8df729644a546d79b763a0c76a865f0a8239dc4328e8b08a63b8436d46a98cee2b0a352c9e9031519660ab890c8beb39bc2b585f48c7b12943af43ed8e961d4218ac31507d9186e0cf8ee91dd625e43e788b9116e2c8c00187348c332d0c37884e88be73a0c56982ce83db2cfc53786fd0df604244868ac303da2794465874880970bac025825087db00fc28482d1166900f601e8b3e815f0fb405745cb86a6239423487b281532cdc28980a88b13045417a45698886245a1bbce791d160dda2adcb33163512f640b863c81832d0401f80c0891b2cec5848933126a09ac4f687710b7e1284459879110a907de6e881f71b9d008e01180210ad505ee0bd817d0f950f1e0c181850f95006e00c801b0ad5037e17980df01c2072a1e0cb410de20a9c2b442cf881a2ccc2aa406b80d62d1439587250c3219641db827e83db12f459f410b96823b041fe8a9c80d71944167806b10462cda035c06b167e27645a140f996820e3c225803f0a120f245aa858880d703e459d8b37059e042c01f8b430ee607b45a083c10e3e01ac17787250f5d0f064ed876a859f2d0c16789d9167d0b3e30d8b3707822d042258b431532142401f80f9078e085410b861d091a082418583010e0e) (ReplayFast.packedGroup 6 0x2fc33a86770a260f9431283b706be0d94341801104b22144013825116de01dc2d68223011903866dd854101823b0403088191f3e0b2c070801d1dfd032e0608b40803b007406540e19e8223f47a88f5b0d8a2d0c22e84d70ac20b247b18f650cda293426186a48183003c3b887370019007627e81930bf60274151843b0716109c218801d0b6210740d789b914860f2c43b80e9128a10a45084061822a02dc03040a99cda2cfc74185df0a3d023e327800f16762d0c04780f90019023e047812d16862cec0a0800f0d062cdc5a0844b0c32140c0c98b3b16121dc44f6848d0bf60b6c50087ad05e6030407080a8828305040d5412d801e2cec1878b42811f2cec0078b43011e241c2b9800f16860032047cb3b001e2d0c0968b41011e0e3c34181aa811f04b459d8b3f1686023c0078b430019023e0d58619166e064c27e8b3b001e1dc455d89ed0de2089c2468945097a004401380bf011e28b408386070c3a20c42c64141801e0032096cb3b001e08e45a140f983be1dc448383b707ca19d2071c78f10e1023e59d8b090ee21fd43f886750cee0f9419883b70f220cca040ce6f102900b666b8920801f277c0ac8b450c3211dc07c8b43005a206c59b82090102023c2cb82a3013a038c0968619166e2d1407c8159011e038c04e82a308ee165c0408209005a206c0078b43005a00040b8400f801e1c22096c5ef05ea02fc06387090a26000418b82e5129624343508a790c86099c357408f805a286c59d40818c3203e45a28b3702b211dc5a1814101c606440968b45166e03e430c81590282064441182a30b2e2d0c04087730eda023c000890c811f17c45a282090bde0bd427d823f1222023c5cf851308d2094416b890d10fe13ac54c85d906f623a2040cb45166e03e430c820902b2050407181910bde0bd423b809d0546165c2d585b709f600b440d81a3128a15ec2a385f1046e0204000831705ca243435080bf0c86144c450408185ea0274151823f122201ec0478513079621dc040825105c605a416b8243096e12aa0d1c619166e2d1407c81590282082423b81910bde0bd404e82a30b2e13ec5a18271060208fc17282d1058e28542ec83d705fa2a6405f8079138e041a096c719025a1db4486412d8c3203e45a28b37005a2d0c38c86ab041217bc17a809d0546165c40d89070b42129c32188770ea6093c05f807b0916144c180823f04ce0b9435740e3841213ec23b8b41071e112c16d8099079204b418b8717079e038c42c80e914850646016814116861b9454c897b066e252c48687bb0f7e0f620a0c1411675039e48380e682e325ec4864159805a2d0c48380e682830ec4016400f8e0e0bd40b8800f047a05a434840f9967e00b448380e7168503be2ae8aa281cf19d42be409388b211d2030c2a300c1012e280844e805b182430c8b45166e00b459d85ef0546012c5a080b700c32d041c7819309fa17ec2c18011004e01dc1698a4116aa07c428980e701bd014605b844b06022a3c11f404b8c32064c59b84fd005a2cec025803f053601846f28d5704f6339c137802d09c61b4459b8b3b10463a0c4098b4500a2186402582bb0cbe2b4c241841b1b4604e46dd8cd70786064c27e803f05362d0c2fd809d05463bfc7a88fa11daa16dc2d584eb012618642d585b7032613f401f8b3b041216244118a990bf602741518597017e19dc4a588b10e8611a44868a030ede299445683c506a6187404886b907fe22e453c40939cde1bd473b86d71d7e159c43289970a5e3b242b88edd017e144c1e58b2309223bcc22e856115563d02030c093017d012e028861903262cdc2fd8b45005a2cec4118e831bca355c13d8ce704de138c36882a30b2e120c6dd8eff02723d445a188131f423b5459f8e6d0bbe0fdc5408b4d01f23d040a08b3f166e00b459d88231cda37944098d5719ce09bc5a2859700a21864275896f0b120aec32f8e7708063a0c13d84e30da22a046d186d70bbe120c1fb8b4d0a5e3bfc4cb8571027236ec66b83c30b5616dc5a18a99032617ec04e82a31ea23e8476a88fd1eb61b14077809d05463b5458b85e505ba011c4578b2306be2a8c75f818b00c219b422e804a81df1aa40a980bf02da0f2c07782a30a2625bc2c481930bf613f423b809d0b2e208c04c835f059a02bc013861d08e103be75f8ec91dba3bcc22e8f4509ae3d5c41482c9164e19b47b480ef031505060a78ebf1b461034770869712e602fc2898cd705762c8c1e1865f0dae39dc4cb840311fa3b247ad8edd0d8a3bcc22e8f4505623d5c41482c9164e19b47b4818b1662174207ccb3f03da0a9a077c4bb0a4d012e16484d6805b00b45a08b450c32012c59b81930bf6141c1c784850b2603e459f8b4313b2014430c8b37005a335c5a083fd1daa2d1423b804b092e3b046ab827b0bda339c1378191032617ec283838f090a164c07c8e6d0aaa3b8477b8de508aa088420d84630d263bfc4cb85711cee2cfc27e85830022009c6dc8fa11e8202fc0a0805508ca2a14077802b0b810506201881908ba368c0a0402d8c322cdc02580bf005a064c01f85030536024c0288b37005a18645a1894b0326140c54c803f0cee19d43b186f1105a1af456e87f90f5e12f430381c5103a10dc0fa85b30e7e247443f873311ba10ac57f821c81272d1423b820903260454151809d0b12))) (q (ReplayFast.packedGroup 6 0x3e4d388210c1d000e339805500760a8c5a18047001e000c4898885153216bc5a980bf01222cfc4d4850900c2011c0018055001e16bc59f82091686252c4de80bf00760a8c4428a9901220144015847710361a6403285e7135a1874034876d0d4201ac4d94069801e16bc59f894b0a12244c5a98a99110a0a8c015890d00ee000441382e1127e25043838597013a273c11884710fd2099c461842b03d62b8c2554061832600fc3e782010f7a14cc41d8aeb15890156023803b001e2d0c01585650bce18740eb403b808e000c5a18b3b0076019427e81930f9e003c48985af16a602fc59f89a9007e015401d800f00062d0c59d891316a6269c58989bd110a018454c87630f7a26b426f859e80cb003c58989130d3225ec3de85e7121a26f44428b53032e1b644f7882712c224fc4a081a904a500ee5a1800f16762c4c0018675110a2a6401d8047001e2d0c117802a80772cfc37c8af70075015602a818880c320c43cc40558262244c2d78b53167e26a4284803f01fe01b44bb83550f3d011e5a186fa80771be44864003801e000c01d81a308ee1ca201dcb4300061ddc55440038c12000c411806080572d143b8852280072d0c00786551686000c59d800f125606ac0064003807601840288b4500d213f419380031682160c010806500560bb2001cb4500a200ec0308069168204640c984fd001e2d0c59d8b1300aa14d402585fb0b061d8c17e86770cea02fc4a580030032039c023819309fa00640738445010611ac3458929125a075412c816901ee0f4449d84ad011627541d781510169011e095807101160e5c1d580d280072d0c0078b3b16261d8c01d82510dee000c01c88b903aa24a4425804716da094a038c94b017e2cec5898127025616fc04f80710cfa0b8435d807680d32d0c37d406596820b6407c40618ce62d0c007806110fa01a2030c03b1686003c44289bd153223a42f3861d168201445a281bb00c22d145a080b70b0610ec1ca8145017a0194074842d084e16e447a871108da20ec33282d3095e24f424f811f09590186030810283772d0c0078b3b129616a2081c4e90cea2a644a48885137a23a437e826b125a12744aa8103133a12a42c2822b0521039e00f89d6811f0f54195403b8076003c5a1887d00d324ac33a800d06b900ee552803b10462cec50d403b96822d141c78b451682003c4de8b43110a014403484770b06039c59f844b09f60b6c0fe83c90376123c01d833d0a66023a073cb4301cd05264098acc80d32d045a2838f00a22d045a1895d167e112c3728b45001e0f240dd86df029201a425484d080d32cfc16d844b0b0601a20a4cb3f05b6112c2c18885153226f44748149114a284c247853309fd01a6034848f00760dc419a4069967e0b6c3bb847f130201a44e5417b9dba05ec26540e190260382113cf510d85082e7a2820a84473a0c3478b3307ed08763658f6a842723f4360420b91fa3d72103cee31df107d6770869683e73b8477c400b8016162a0f8cf9f0ce107be7cf899e83db3e8433841df9f42267a048ca0d012107663fb85ca815f23cc05741d5893a16ca0e2c715167901a61908068837b1d8c25e41bb8dce2d020d4c81b0d4d068e23b8622832319cc2a1401583522cf2009c013002905e60b58178809716ac02541758b320a7a0b9c5050af105c61d88b3c82b304b41f5414188c217ca096c3bd077d02465ab809108d206f208dc81d14e6183a023c133008e041a08ac9c9106a1672074cb3f05b6160c37a850901d103e6382890a81db0b4c38340e98d360c6a070c2ab0d65037e231869481af142431a40cb9aae0ef2060c0ed0251023e1a9873111d1014602889d91685023633980bf141901461098051168501de33b892d01ad01460078631167e01dc5a0800f0e162d1459d82090bde014203bc71908422432035c2670412096459d83e1143e0bd4289809d0e0e190c119831705a228fc4504065968a0e542e3402787160c7c424401d8016162c6d18298801f182400e8b4312be003c3b88b43004e2d0439b800c804f2cdc0138619001e00743b88907011e2d0c006873700ca0de41db406585b6082423d844b09f617e40f382b3023601fc2fe84ad095e01f424f83011332011c1e78174804f003c00e8b43040e2cfa00ecb43003a003c3b8802716820a8400640279686003c00e89dd0ee22b942b4808f13e618640c98b371046027427e8027089603041fd8065001e023c59b8b430c32030400e806112d224cc49a875c80cb1bd40b98a9909d601ac2e540279686003c00e808f166e186459f80c100ca01844b489350eb900765a180771bca339c1088d5704de09e459b80271b46202436881d11026023c6d6800f0ee20aec27a841b0c32082427e81930bf63d044118e8305463d445a18ed507fa112c16d80c11d82018423185f31f3e1a4c7708ef7057a007477f899708f60fec04683fb1ec61744374851303e2126c06f408d8ac2117437889ed10320d6419485f513da2a641138a65116a29cc25283890376181c21b82fe80ef2d0406040279686032c30c8b37011e368c1fe8de519ce08441f78d5704de09e42c58e6d081e208c7418b3f0bbe1a3c7a088131686003c3b88ed50576152c2f086d115022d3434984f51cee100c21782bd01c2023c59b800f0c3213f40c985fb05462d0c3b8823900c2) (q (ReplayFast.packedGroup 6 0x11c40a827c850b2cf40018d69124204e46738de51b46011a126cb3f087e02f41a4833883ab0a1c43041478b860c22045ce6f1d0620546738ebf167e0b0c02e808b0499033e4de891315420ce40a380cf0606094c32281d484fb132c150802304f908ae7418e6f167e2cf40018d691bca068c1154081902a3afc0408a4509960a84011880a84fb0f1c405417f84fa0aaa00dc8151daa006a0becae7167a247c3b881850add01360be8ad680332cf45a180190ed6252a00cc285168a2d0c02080b7167e140c2258b3d017e2aac00c804d05b611dc2c1817e850b2d0c0208b3d0ee22b9c48f8600849f2cf43b886790569061659e82fe8083010408c8b4081731c6c59e404f967a013c05c828480832cf402086f1168613a2020cb3f168206145a286df156208541808040830b2cf43b88b431d062cfc5a0844b1d8239bc0018d691bca335c03582b31ea20b6c27d8da31012087c3688a81053a3bfc41c8ce7124204e433c824f168619e45a08b3d167e1dc42258379120e24344598185000219240f3834300fe0e6a127cd570dea00fc02380ef102a0b34127813b07f6265c2b883251e822acc27784e5160a15ac26582d903e2203408580651692022c2e84325967a10844b488b2853b2cfc5a082db05390b36517867505990b563c382d48547059c1e880b10b4d095628c8103854e0dcc26540758fe601d419283c481832a6c12a81030eb1025e03d80970181027e12e81d3100e187404f880282fb0a8c775401b82f605f400d4209813a0f2a015c02b0f6d06161bc83b70bf105fe528830081032d040c2817f09920f1c75f87c9148a3b54265820901010cbe2cb809d16be2e7427840bb8176252a195c80d05570a440ad82aa85bb1e3c0ea404d8b06178c026898084732d042e480fd089a08e2104c2dd168107ce208820911c9006e76a8ebf16821f240f9801b0a510c86290866a863721a44b883e6862b2cec07c84c9161e11ba0bdcebf0aaa205475f8b410f9207cc0bd84c8861b01740708b49078e249a0ddc06b1ad2226c0dd41a39ad20b940d1430599ae0bca17fc6750cee09b2179cce7091235a449081bb8376214c1a642e582721cf2171c1f91275014e210805285bb2694182411f89ee047c45442d99daa0ff41ab42a189960a8415342cf932e081e5228611040d0b3643e8330856b2d1448f8b7680ab3d8c7b284c3149a01520f0ce8303c2205411b41e38d1e0fdc01183c703c60ad2165c30303a909a60ef826905350b161058f5103e1098e7418ad304c509363f984091646135211bc0b50996008c1e3805483e309f436181f1046e0aa207bcda31b761ed47418b3b1672001440a80f681d31b4407440f789960dfc4ad83c7049a02d426580f715450b0e75f80b51dba01b2054cda301522ce211bc1ef05363da415f821c8403225c01dc587007503a62f9820101d102a644b80a9046d0afe4b68f408017002c159c14907e1084610883f085631bc42ea429f8f9205ac2f5829e80db3afc03642af937e1a12156c9bd0d19098e741826304d62ccc40a42439d06146412142ab83be0aa2153c5a50e5d0a5623e839f05290a8e7418ebf16822b5c51c8ee91022197433642699ea2087211bced5112e09a47748eeb164219b44bc820f92ce03820c0c87f11b6061a036c20f030201b205ace83016908364e1820c8247048c1f4861d07ae1f32107cebf1682225c107806d9d0601b2115c23704562d22150c023078e27a2121c7031666090a14fcec10995093e1fe824e82b73da414d4007855a017473c8006827f2d140ad813e82930e4c0a4806a84231224108840483e33dbc0f841ed9ede07b214dcf6f0b690a5e7b681f085233db40f6427d9e8e3d5a13ccf450d9909c673c841283eb2d340fa426f88c607d2135cb4d0d25098e2198692849f10cc34a412d825a1782121c66708a508fe34e8eca84672b9c31c40e18cd201c2023c0e1008d064e3b18192827b127409e41d5911608ca03bc94b00ed039e3bd81d480330064073400f94ea003a0dec1bd167908f618a8b3e81c303842434223857e088a10fc6d1043e088a11ccb4115ea139a11bce83058619ec03842338f8e189a118c35b0cc10386070806a845715643ec42098c3a1c3a100ca9114ad076e59d8b430d7a2c3c41e81da82773b541fe87c8824f124409d8293024e04a2085ced50215037606e889c8117339c2e9808a83d710342aa8023078e0d6c32f40ef87260ef413c812d0bc21b442aa840d01de0cba0ebc647168906ee0968dc283532d0c54d8b2483472a8c50382c2808f13d42ff8a071aae011a0cbcb3b0c9a1f5c267419396261af441687d082d70ff452240538e32014a09ec875049d036628284ad0966036425c825080373b7400d84ca824f3d8c7b284bb0ba2130409e812682b30b9c1864151893a17da09fc16b0f020f92098c835104a1772093c13f169d047e2df84f0820718740c340f989920fb413e40a9902202a207bc023132903be01183c706b503a674186d115020b3c2068a5703ee1022069cb430b521df424e40b586ee3b22054cb21114d022e21e805c80cb3db403240838fe61a22038ce830ab609da036c89704d22044292866c80d70e4c2af406987e22242032c2130b45018675f80a880ab259c0774051968a24ac4f68628808f056452b403b9eda16d2015c4df0f89) (ReplayFast.packedGroup 6 0x1f244cb857100822d0435e882d0ec6108457a899302122564433823907ae1254461805b018501067a0836b114e19842d2872f0436368c13b402b86d204645a040238232005e59e86f11686003c59d882d0ec6181c03c8e6f1d06003c59d85ed1bca2cf40018b43056204e46dc8ce70ec61bc466b81bb14ae205441687df0c0e20740158ed509d22cfc50d81771aae08346b4821103d21b4454081d107ee2a9c250822f1dfe008c0078b3b167a000c4168b430de212843b1860709d21e2430e8b3f143602fc01b803f0516229435e828300960bbc36782f10bfa04d409b80170332207c02085bb014213ac3ea856c80472d0475f805301f200bc0118f4116fe29144b989970436368c0374079968a038c42a406f967617b46dc8e6f01060c32011cdb91676132c3978023078e08c2028c72d1226115c181878d05b900ae5538b3b0d7a20b43b18457055e00aa020cb3f007e22ec2a482ef14da243c16a40359b463a0c6f28cd7053900be6f28cd701dd003e0078b43167a1bc42744019967a1bc4274400f9686010459e8b87167e13ec0288b3d0c122d0c54d86f10082165c23b800f06220a5442d81dd07ae00640288b3d0c12003c42d83d7167e13ec18881dd08ee165c5a18a9b0de201041b1824f005e031c51185b70b560254123832f0af6252c5b3829305c2285a00cc03f064e288c04a832f001a252c15282930e12091c27685ab0af60cec17084a316ce142c14581c4801f014459f822f1dfe165c76a8b43003201040868da3001e355c01a8a7d09da01bc48e8b3d000635a43048ce7144e3a0c7378de50422122440486d11502087c09c8a9b0de23afc59f867712962aac4c5890d0ede335c7a086b902a605e4023829d01de066c0bd89af04de13244cb82bd0f5e04aa037c0191d7e2cf4001860919ce12246b4821100a201045a18b3f045e04346d188091bca087c76a81391cde3a0c3688a81001e355c66b80ef04de289c023801b1dfe265c2b8829d0b2e00d4123857b14fa16ac2db84ed007e13ec378894b15563d04037876d02f226bc51880c90f5e067c4b58dbb0436068c5a4406f967a000c0208b431556252c05f80510b2e182459f810d006a29f427684eb001e11dc01f84fb013a2a6c378890d10fe18cc17087a10bb22c1420f828f00b201e42f2880304a216fc30e806f0f12137201ac041006a247400c8ebf167a000c3048ce7091235a4108847700a22d0c59f822f021a368c4048de5043e3b54368800f092e17cc1378e6f1d06006c77f89970ae204e4378877319ae355c40a827d007e165c27d809d153602fc4a58aab131624347a086b902a605e40cd81690992086c1158dbb105a1ebc114873b0a160704104812303fe08142768467070900d608e85470b5616dc276804116862cfc27d8051167a000c6b480190c1204e46738489045e11dc01f810d022e3d0475f82111b4620246f2821f1daa1b4400784970be609bc7378e8300363bfc4cb85710de21dcc66b8d57102a09f454d80bf1296075459f8215042e0c042cb809d000221fc319870705c200c401a87a10bb212bc50a861d051e03d409088b104a202bc149840083ab24340bc89af14621ebc0cf812b9b7608ac10d411d88ee01045a18051167a182459f810d15de15fc29d84fb042a085c18081170ee6027405f8675129600a4486817902d204ac10a8217060200fc23b859709f62cf40018609013a2a6c16887070f0e044c0188035018228c4064811d0c3a16fc41680a5015e22c4233888682571e842ec88d10956111c1478175024207944b2402988ee000443f86330052044a08bcb3d1555003e0208b43167a0d8c007891d1219003e59e80510006182459f822f008223742cb8b43021a13ec6b480190272339c244809114fa16ac2db84eb1d7e08446d188091bca087c76a8e6f143636ec3da80e904de02e47a085ff1d061b445408cd712421b5c15e8eff132e011c39e800f06c6027454d80bf12962434364887f0c660b843d08447083e0a3c09389c3042614c455182c304160a4415481df02b63d444064091967a0d8c40d860915361bc459f8773042a085c08b80bf0652181c4838301006a252c48685bf106a042430e83df0d9221fc319809111ba1c4c57988e505c21e8c4da85d8821b2cf40064051968601442cb8b4300a209e42d585b709da2cf40868b3f0082051c27d831103ba1bcc0ea8b4300a209e42d585b7167a04341938b3f008213ec3798117048e15ec09541d5847a091c2bd803f0622244c5a980bf13521b740ea87e084f32cf40208b4300a21bcc11e859714f909a6239815a847b2cfc0868b4300a20c9c10a82170625045e1b1811684373b7444b820b044e19b4164827903da09a4154412b967a0d8c59f83110c1202fc03b82e10436176404e87ef06960d44095402f834200ba086cb4300a211dc0208b3d0de62cfc2f3861d017e00dc086831709d61c22086cb430bce187459f8b3d0082244c05f8037007e1ef4156805108ee13ec15786f30de2006408687090b862d4c46e80cf9352286436e82e112061b6403b876f02a60ca457980ce821b244c59f82d1047a043208bc1170e0d00d601a81a10c29025659e882d08ca027459e85bf0c0603145af8095014e2362150c1df0551031e2cb8b3d018e15b436a8215042e243402787ea846f368c11b429d944e)))) (q (q (ReplayFast.packedGroup 6 0xc9c1d287070045006e1938399072e012c18587070056145400d402388ee2cfc1888509007e2ef41d383a5028a0c1c46b858f09e614543f7824c80370c9c59f831107320e5c0258b890e0e16dc0154017802e2cf43788b4309d1005e0078b3d002e2cec5a1801b002e2cec59e8003105a1bc45a187c10c3a1d8c59f803f001e05c430380bf006e0a2c1d0839f00820bd200dcb450d0606aa00bc00f167e2cf400b8b450ee21a0c13f8b4316f217e45a0894507220e34225839a802f2d0c007803d16823afc0118d57167e140c01f8e83167a000c37881d11cde35a46f281390052033418c831d09ca13bc26d84eb1dfe19cc1de870719ce335c15d83f1025a1b441fb8a81005e005c59e80031ad239bc7418de50046355c09c803d16822cfc01483190ce6339c00783bd07e2335c09686d115023afc01781d107ee033418e87071dfe13ac26d84ef09ca2d0c28186f10bd619d437985e7017e037c555858f0c3a3d046d18973053a081c4cb80d31b7608ac10d895707420bd40ba894d058211b402181650afe16fc3f782671276081414140179daa2eec17a817504de0bec6d18047053a006c4cb85711ea20594567816312760a24028808b049e067c00b8dbb0d8608ac10d866d057e014a01acd691b460a647418de5091200d4404821f1dba1b445bf8897150200bc4b9880d0f921afc4cb8ab300630a440ad82a08053003c01481a103320bd2014c0bf167a2d0c007803d1682248c1d0894b0052016477f8e6f1bca008c6ab8139167a000c3048ce71ad208440078cd7025a1b4401e8b4112462d0c0368e8315023afc0178b3f009a2aac01f8503013a2eec14780db050a006c4cb8da3053a07441fb8ed504de3d044b986750cf21bc401b80310c3a016c6f28b3d000635a47378e830c12339c14e81d1042204b436883f7150200bc137897315421bc40798051025236ec2df822b0182074c10d887f10e6132202dc0ab05fa2c8c094821b0b7e08ac3e08dba80530bd412c8165121a00a432b854505bd013601e8ebf1cde2cf459f81d11bca008c6ab8139000618246738d690422003c66b812d0da20fdc7418a81005e2d044918b4300b201b476a826f1dfe140c33c82bb007e1bc42f487e100a2368c6dd829d008e068c1038edd009a0b0c2b88f5110861b0c02d8b3d1555016e7a0805a80db2cf45a088dd167e140c01f86f116a6045415680cf0f7901661ce800e80ab1d8c4a94053859205fa028cb3d0ec61eba01ec38f001d008e0298b4100de00f476a80531d7e2d0459e80030bfe2cfc2818aa11d061bc400781d11cde35a46f289230ce60e841cf8bbb073a339c3c38eff02721224108866f1436335c44d88dd0da236ec23b82f303c6197c0748815003609bc4cb857116860d8c12780b91e823d4455986c300460c7426d84eb046e0c04383804302ea3b740b2816305f615d4133841502de014455086f1089a26744a5890d1386116c32b887f0f861124112862c80a302fc5a0857f167e00fc0288b3d0006003c1ce80b91e82093c5dd8eff0ce62cfc01f86f1065a016406a84b1112e0bf4090880d01fa07b414382a912ca077c1be826880a32b1417082d709320bf407f80fd10ee0a1c0df85390a7a259437f8092804702fc007806d0ac616dc2d58f5100a63afc59e8003007a19cc67384891d0639bc59f81d11ad208441ce866f14362d0466b81391136078c76a8de51b760bcc074826f0da217fc32f801b1dfe265c2b88b4301723d0455986c3049e0d8c5dd809d1246140c01f86f100463b740288447051e252c48681270cae0a4417082a90bb2077c02c820080a33b7455986c30de239bc59f833900b2225c40681ed0552077c0ad80511b460152037c17d1689016604e8ee91dd60f344bf897900b2021459180c5014e180a036cf5100a63afc59e8003001e00f43398ce709123a0c7378b3f03a235a4108839d0cde286c5a08cd70272226c0f18ed51bca36ec17980e904de1b442ff865f00363bfc4cb8571168602e47a08ab30d86093c1b18bbb08ee02744918503007e368c048873d03c215d476e806d051e19d433b80db027a259c55182c300b501b65a08e6f167e37943d085e909323d8c14882a903be056c406889700da3ba41758eea80b70144195403d801e014c5a0891b167a01bc00780531682246c59e881b167e140c01f80030de2016c5a98a1b017e11345a185e706c6252c3de861d00ee243422d803705c2250449f80010e1a1c4c3838ac5007a165c04e85370c0a0dec45087fb106e08d2037cb45030a266a02dc39d001d014e0078b3f0896110c59e838f071a0e445a2827f07361dc40c2871c80a33a0c7b18f65149e13140b684091692086a020c787159d00ae1938b3f0a0600fc188839908960e5c45d82ed0a921e1c1d683a906da0dbc12081610311008e7378de501ed005e59e800319ce12246b48a271bca04e46dd82f3000a3a0c73780690da22a0475f81eb1676368c07b822b01021b1c4cb8ab4801f005c59e800f16761d8c369817700562cf43788b4309d22cf40018d691cde003c59d8a1b1aae379406583f103d21b442f686091b721d8c3788cd702720bcc52b83f319ce2d0c54d80231d7e00bc5a08b3f105a252c53084a10fbe1af40e883f70c0e20740bb86d30f5e005c05f803f0622051c0288eff1daa119418a826f023e) (q (ReplayFast.packedGroup 6 0x9ca00fcb3d0006005c33a80bf0b2e160c211814f168613ac276894b018205e4519870680372cf400180170cee19d4000851b09fa181c1458329002211dc05f801d0c56006c00f83a1073e1e1c01784eb1686055c48680c1170500be00e8b3d0652005c05f86770cea000428d84770022181c14586d509fa18ac00d801f07420e7c3c3802f002e2cf433b86750002146c008860705161b5427e8217042a0e7c17a87870066070c0b48b4302ae252c0bc890c805f00bc59e800d168500be5a181571296243412c8179034a05a4139401f967a000400e80170cee19d428d8011134a046c23b8aa1005e007c57685c316d212943bc894b1685007e467802e803702742cb838f0b0629c45cd88eb0a4209441d98a12802311dc2cb8017168202dc1c78583084600443b986070daa0a2c27e801b003e059c0e4850d0f0d00be0008b3d017e000c304809d0b2e18ac1f488eb07ae1734140884f0c3a00ba01bcf6308e6126c0a5402f813a165c000862b11d6200c12e88de8057007405b809d0b2e0c9c1748465067e288c185878702c2063c014c609017e239a00dc01b1681007659e86f1003a2d044898001134a005c59e8b43055e046c37c890d12961db43bc81790c0e0ca42e78846804735a46f2805d1546355c2e2873c803b000459e84b51686007459e8b4313b2000200ecb810cea1bc42cb8423167a005c23b838f0b061dcc00880010da613f4303800d0516053c24e845b09da0a8c00dc2fd0ee6160c30380bf051629c43678a41006603b200bc001167a000c2df883317de2d0c00b801d168200ac000801d16822d0c59e801b0de600a4011402b85d2165c04e8465009e2d7c383861d009203143018b9d014e0c8422182f504b2028c0448a9b01761ce4046890d09fa0944431893b05ce0f9c3a787570999008e00b804f08ee00745a0891300022cf41f382e110c6008c12c890c8047120438382f50f0a008c0a64029922626944a8899c8037005c0278465013a165c23b801d1682244c00089a50b7e006c5a18b3d10660c8c2e180bd073a1e0c4448209012e04d4379811b11fe253c0a6896504c20b845d183e6804701ec4a281ac8043050455e840c803b005c02784790131006e2db85150b29005e0008b3d16862a9c00b802b004216fc014802f16823d047a8809d0b2e20d44128bef0036110c1d0839f0ff618ac3f88b3d00022d044d2899d162e18740c888dd00062a9c27e8787006e055c4a5890d0ef21ae453c8af30e7205a43a3818c80372cf400180011682335c41980231dfe3afc6b4882d1bca339c24480690da236ec09c8da30f6a00142f980371aae068c05a82cf1dfe00042ef8de5167a000c4168d691066339c24480690da23a0c0118dbb1b461ed40028ad3003a088c76a85f303ea25cc04e813919ae02d476a8edd15661b0c6d18aa71d062cf44198ce7105a36ec5f785bf1bca02fc4a5801b14ca1de46ab8a73015204c4406821b03da062c15488ad03be0f140f9815b10f23d8c082835b041d00de553801a805f2d0423b809d0b2e2cf400188330b7e00042e180bd13fe101c22f839d0c76274c29d820901a2015c22088a90832105a014cb3d0019008601584771e823d4400b809d0b2e3b5459e800316862a9c00085df1ad220b400e8de51066339c24480690da2088c7418dbb106a2fbc2df8139016e0ff425a858305723bfc10a8da319ae1ed439e834f15a6098c4b98021001a053c27e802f167a000c39e80011bca068c5518d5704ca00a2017c2430a3204ec4cb8ab30d8600bc736818b047e0b6440681ed0552077c0ad829b1ec63d9410e8a4d11060b244b3835b056e355c00d40219dfe3d044b98de5167a000c67384891b461ed41c7858319ae1cf41a785971d8200442f9813b132e008459e800c8043053c2d585b71bca2cf400184890f6a1cf41a783fd1daa2a9c0008d691296006c5328d5714e6068c01480b5043601c401088a6805f13f42db85ab0b060e3c23b8001007e112c54f81fd0602035c09088f5078a01cc05f402b967a2d0c4ec800080532a9c0008dcf1ba207dc3f680670ebe076430e8b168043008412d824b00ea01c2011cb3d000635a466b892080372cf40aa894a802f2cf45a18aa7000220b441985bf09260ab44de88850c3a104447a8597013a18ec5ad8b8107ba0f4c23384591682160c15c88f10022085417082d30cea24440598107029e04d417e85ab171e029412287ef09f2136429e400f94ee06141ef4001967a003c00b8b4300362cf45a186f109d22cf43788b3f00022cec50d8763105a181c1458017001e0c9c1d0839f05ea1e1c56a401b968a1a0c5bc81191681000659e8b430de213a40008017167a003c3048465073e0e8459f803f16862a6c3788311064e1e1c0568a2306160dac30f816304ce0bf400d800f0002182459f8017062200fc1b5839f07421e1c193830b015a288c0b182fd013a16fc4b180be803713c405f846c8033047c12840019686006459e8003001e110c59f803f1686005c18883270a06006c5a084770002003c00b8b3d0c12006c5a08b430de6008c2df8b3f002e0c44304800f08862d4c36e8351069602740924001929600a40158077121a0b84000804507420bd4089854507e900ae5a08a9b167a1bc43b686b902a605e41b386070e761e4c3ca8195059500a621086808047) (ReplayFast.packedGroup 6 0x109405280d909c2071a009c167166e2d1407289910cee10ec27e809d0c0e006c20586eb0ffe00a4011893b014a17f4087801280672d6c23685bf01d62114303886f05c2102c1718424804b2d1459b8b41128a00c459c80bd08be009c2d885bd071610ec3cb84fd013a005453881af02ce00e40d080330eb2009407e8063039a04440b881f9014a164432940399682251459b843b017a29c40d781670a1a16c42de838b07f613f422f803900fe1e1c2fe802307a203641a28673097e16fc3294039928a2cdc5a0843b017a29c40d781670b6216f41c583fb046621bc21c80fb01fe0b841fc87ef01b2134c0b983831312188201ac825106a0f6c124403195ca2ce200ac015168a2cdc0068b38802b0c8c0188319167e2cdc18f8b3b105a1dfc00b86370bb62ce435b8017001a154c36983b70bae1e3c3038015131e1c8c4714031966e00d40ce831f00622cec59c8017001a007413a4037811e2d1201acb37006a003459c4035932200d4377831f16762cdc018877f002e20b401485d70c0e24340e7863f0f1e2ce201ac31f16762cdc018815d1266057c136802880632d140068b38805f2cfc2ef8e831cda3b54540826b03ea0ff4030402b92562d12014cb45002e185a011c4fd02ce24ec05883d0803f20b43bf801716722cdc00686d3003a09d43068933126a0edc37787650f2a181a00ec6d302ee09b200dcb4313ea27dc417400380062cda00cc7dd146a24ea00bcb091685000e0018b3c802b1c843938606801b2cf400686f102ee1b4c0a88b42801b003459d85ed1b722cf40018de5002a295c09c86090609005600d8f41000200645a089a51d7e005476a8b3d0006003459d8a1b1aae09ec41687630bda36e46b48de5027222f4378860902ee032c08d87af0da6339c66b83f1044204b4368841b16862a6c3ef830f093a1cec18a8b7f1ea200742e184ed1dfe25cc00f8473002e2a8c6d182e4802f3bfc59e876314361ebc000827100421f244cb8ab3044e00c440688971dba0a9c736850b0aa2005a00ecb3d000200645a089a50236003459d8b4300061bc43b181770da6127441681a915fe1de40de8a9b0fbe076c5a8859b002a0c5400e80bf0c1222f4232811f0e760c3c6f281391436355c6b480cb07e2335c673812d0da21ebc193801b08ee3d0476a85ed1b72008c2cd8477000200645a089a5002a2cf4001800d167620b43b1839d1322027c2ab81b30636094a011c02308ee174401b80390a5a2c442bb402380462a8c6d182e480472cec50d8d5704f63794065822108363afc5bf8eff12e62cf45a089a502361bc43b181770da6127441681a915fe1de40de8a9b0fbe076c5a8859b1ea22b74187860704e200843e489971566089c018880d112e3b741538e6d116a005c0c0874311ba054c0808b2b0c5e28a422185170f26086429c401f8072080c0e5401d800200645a089a5167a000c0068b3b105a1d8c378817702362a8436981bd16861af424e820d0e861de435180e702a604040da859f15fe0f6c2528b510ebe069c12f401b967a006400087610da6026a00ccb3d0006003459d8b430032006c25084fd08ee005423287630da61af41c7882d00021bc4304817715361ebc05f811f093a29c456e8a5b035218bc2cd8901029e0d7c27682a280372cf45a189d9000100660068b3d00062cec3b186d3168600541c7882d00022a9c378817713b208343d78607094206f424e80bf103a2b743bc847709fa29c40d4859b15fe053c4f384ed12020a8c1af40178e86243200acb3d0006003459d882d0ec600043588b430d7a2c4c1f18457032e2cf441687630de21f7c43d86070da6064c3c5849d01ce217453f401199ae368c070400d967a00345a18aa91295003659e86f100022cf433a86770a362d0c4a5800d00221dbc43f8686801b2cf400b8015003a000c33a86771686252c54d847708ca02fc304809d0b2e1b5401583271682288c27e800d0886247408483a3030e1ae40bc84ed0c3a1cec0b4880303f624ea006c01d002a2cf400180170daa0c9c17480010cea19dc28d84771686003417c8a2300562d043038a9b08ca00a405f8609013a165c5b4801b09da007c1d0854505ea010c03e816104ce021c00c401f9682269440e8b4312961de40068a9b0b2e216c440824707ae251434385cd121a04bc28e815302f208ec39d82f7108d006e59e80030002007400b86750cee13f400a802b168226941938a231686252c0068a9b08ee165c17d81a504b206640b2861f121a153449d826710c61cec0d886b4802b2cf433b86750002146c00880150eda1dbc08481571685005659e8003002e19dc33a80010a3600447a08aa10c12339c00e8ed50272181c36a828b1aae006c48f8991123a262c0848eff0a7e007c75f801509da2d0c4a5815302f213243af8169135e096c02f8e6d0ba23d4401a4015802e2cf400d89911dfe000c33b86750002146c7a08011123e2474084801f1d7e182466b80150bbe3a0c347801d1daa379409c8ce71ad2084436a8d57025a1b4449084771b46011c2f9826f12e62a844c5853f088613f4303828b017e165c29d8aef0b0215fc10b8b431296061c35c815302f22b7430e8283020213240b48dd10f92265c017802305a20b1c456864a804739b414e821b0316068c0118dbb1af608a411682051232041a017c7090f0e))) (q (q (ReplayFast.packedGroup 5 0xcc59e800d0e52000400986f1003a0ca43bc845b0ade09d45398027094a26744d18035168500260198001001a004c01e89ab0011010e000800d00862cf201bcb3d0ced002e59e800d0002002c0068b3d0e52005c378801d00ba015430680730081002e021800a805f2cf402f84210fc9002e7a08b3708763bfc225800d167a01b400085df1d0637940018d6919ae002c736840f0d1e01ac03486d1005e3b5454086731242339c09c8dbb0376001440a870300c2265c263800f003a355c029803705b20b14085818b1b460132039c7950ec901b60008b37087601b2038c0131dfd01be59b813919ae379405a8da3009900de7608cd71bca00da008c967002100de6d1804d0169002659e86f1000200743bc87290652002459e8729000200ac01e89a3006d00ee7608b4107fa037a00dc6bf1086010c00d8f41007501b6228803c806700cc0068b3880672cf43b5801d80660074486406785ce012c3a0865a809b000c0d18b368033006400687368037013400d8296808f011c59c4063802e06da030c29f0275017e006896880bb005c30b405b801a0a3202cc1030169015e12a80b480a700345bd401980322cda028cb3702862d12026c04d0551013e6d18b39000635a414c400180022cda026c01b03dd007e00f8b44802f005c5a2400f801e2d12025c159168901263058b44801300245a2404591822d12021cb01168901064598b44807f1ab45a2403d87762d1201cc379168900d621a8b44806727e45a2403192662d12014c9f51689009e56f8b44804b24d45a2402393ee2d1200ec9fb1689006e59c800d801a2cda00cc00d0e51005609988cc80272cf459b8013168a003459c401396860054009899116f22ce200acb37001a2ce2009cb37002a2d0421d80130b860e543c140139322004c00b86170039004e59d8b3913221dc400985f91685004e59b8b450062251405e8b3901ca2b8456f8025051619cc00986e10b7e1bc43034013966e2d145a089910ce626244c78287017a117c01385b10b7a005437a8b39071610ec04e81af02ce004c1a281bf037216fc31d8b1f0c3a03ac422803510de10e417083f9084a0064287837502e5004e59b8b41087606bc0b38b4501ca0a2c4c88673050e02f422f80270b6216f400a86f516720e2c27e803316822cdc59c828b050e10ec0d7801302ce2cdc5a280e50cee263c05e845f004e16c42de80150dea0e2c27e81a10eb20c9c30e80350daa181c00d802312761bac3ff8a5d03f20372009c167168a03944c886770cea19cc5b180bd08be009c2d885bd07160fec00a86f509fa027400985bf105a2c7c5a180eb108a0cc443782e10a56) (ReplayFast.packedGroup 4 0x1640038e6d124a229a00ecb37167200f4006801d0e82016c6d180031ad2335c0a4800100662d040148dbb0f6a079c2328de51d8202fc33988e719ce04e4018873d0086196c1a788af15460a9c02b8e6d06c213ec16d844b06220d1c01c80f10681005e35c800d1676005c416859f02010076011801d121900a659c800d0da600a433a403d801a2cec36980290ce9000e0018b38801f003c01e86750da600fa004c00900a100be004802e8047002401140438012019a00fc009003d005e004801680830024025403f8012075a01ec009027d00ee0048064807300240244037801209d201ac00912d100c60048044805b0024291402b80120102014c00907c9009e0048038804b0024018401d801200a200dc00904ad004e004802a80230024012400f80120ed2006c0090e51002e0168b368013003459c4005840e05ac5a04001801a00045a08b3d003a014a000c00d167a00dc00086f1003a017402a804100e6018a000c00d167a000400e80528003010c7a080010bbe3a0c6f2800319ae01ac1c984830d1e35a403486d11b7600dc005800d167a2cdc760803300e220e46738921027206ec00285f3007625cc004813b132e004c1dc8031004a0fec7a88ab3001e00fc6ab806f05b207c400d810b1ec63d942e889eb0986174c0c180108027)) (q (ReplayFast.packedGroup 3 0x3b0476a82d916fe3d444b9880d017e19dc33a8015003600dc02188af154609c40108005132e210c3788a9b00763d942e88a1d023d002e59b8b4300062ce432880310002119409c8d690016339c00880250dde001c5a0801305b23b541fe8de51b46013c66b814910121b440048ec1017e19dc0158015005e009c35c8f411aae011c7a8841b101a2dfc4b9801f1b7601341388021000a265c559803b1536047c2e84007966e2ce40008b410006335c6f28da31d8235a400e80110ca2339c005813908ca00c405f86770056005400d80271aae005c0238007003e36ea003cb370002119409c8cd71bca010402688af054e) (ReplayFast.packedGroup 2 0x59e8b39000200645a14001800201c401940019686002c0008dbb001d00063288b39001a2d0c0168b37167200246f28da3009e000c6b48cd70292202436887b50272339c39e834f08362d0c018800b006a3d0401e800108ca001c5a083fd001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008008400000080001800000000000060008000000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008008400000080001800000000000060008000000410200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008400000080001800000000000060008000000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 87, 101, 102, 155, 156, 175, 202, 207, 219, 235, 250] 0x400080008008400000080001800000000000060008000000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
