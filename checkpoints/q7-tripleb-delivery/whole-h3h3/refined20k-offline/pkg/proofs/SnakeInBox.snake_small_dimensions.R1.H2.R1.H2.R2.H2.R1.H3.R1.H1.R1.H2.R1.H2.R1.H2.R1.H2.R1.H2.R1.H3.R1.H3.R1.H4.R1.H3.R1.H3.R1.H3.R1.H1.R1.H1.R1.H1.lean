import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14c69128a)) (leaf 0x1622b45282d)) (.fork (leaf 0x1a61cc2a853) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x18ff1862e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee19c31827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1181df)) (.fork (leaf 0x1b62744d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x165ec4586)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c4b857)) (.fork (leaf 0x11518f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x159eac556)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xae14c23817) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e635469893)) (.fork (leaf 0x1962ac45883) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045c8a1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f897) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x176ee65ca)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 41 [42, 57, 105] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 48 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15269d28e)) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e2344668c9)) (.fork (leaf 0x18624c41803) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ba2744d895) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x14f86e)) (leaf 0x1ea2d452895)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23646a859)) (.fork (leaf 0x13625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x160eba296)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1aa3144a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a31461845)) (.fork (leaf 0xe21bc2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4781f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xda19422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e42c839) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 50 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea15429815) (leaf 0x5602c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1a233c66891)) (.fork (leaf 0x2022043e879) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x63e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1696cb29a)) (leaf 0x1722d452895)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16228448889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d234464889)) (.fork (leaf 0x1e61d439853) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844e821) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x15deb4294)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e636c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be27c4d897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x153876)) (leaf 0x1f22e45b899)) (.fork (leaf 0xda1a432863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39857) (leaf 0x12781e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(finish h)⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1566a5290)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe1642b817) (leaf 0x12222408809))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae354698c3)) (.fork (leaf 0x19226444809) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf61bc35863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1726dd2a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f636c6589b)) (.fork (leaf 0x1aa25449815) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c868)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21842c857) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be3646b897)) (.fork (leaf 0x19e27c4780f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x15687c)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be35c6789f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 55 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14d69328a)) (leaf 0x1da2b45282d)) (.fork (leaf 0xba15429845) (leaf 0x85))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3783f) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2b9)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1686c929a)) (leaf 0x17a2d459835)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14a8e4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2744688b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1111e9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1528f4)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1546a128e)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e234466891)) (.fork (leaf 0x13224444809) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21a432829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842e851) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1aa2644a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x161ebc296)) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x184f022aa)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de37c678cb)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x15069928c)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1742a845) (leaf 0x7506a))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1422744d895) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x16b6cf29c)) (leaf 0x1722d44a835)) (.fork (leaf 0xc217c2781f) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23646a899)) (.fork (leaf 0x12e25449883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1121a1) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15eeb6294)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19a2b44680d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1942682d) (leaf 0x120810))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e6f52a6)) (leaf 0x1822e45a899)) (.fork (leaf 0xea19431845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e85d)) (.fork (leaf 0x110197) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722c454889) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(filled h 52 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 53 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x149862)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13623c45883) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x151872)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da374688cd)) (.fork (leaf 0xf21d42a835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x164ec2582)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21e42c857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13e2744d81b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021f43d83d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14ce9228a)) (leaf 0x17a2c45682d)) (.fork (leaf 0xe615c29813) (leaf 0x116201))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2b5)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14d8ea)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14224447889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b232463889)) (.fork (leaf 0x1021c434831) (leaf 0x123816))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15aeae292)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xee15c29817) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1776e75cc)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(bitC h 63 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(start h 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 48 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15369f28e)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c234466891)) (.fork (leaf 0x112a23) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21e434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c63867)) (.fork (leaf 0x13a26c4681d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x16eed629e)) (leaf 0x1ea2d452835)) (.fork (leaf 0x10aa13) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1662ac51883) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1616bb296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xda19416825))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a32462845)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15587a)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 54 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14f69752c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xea1642a815) (leaf 0x6704e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c2344678c9)) (.fork (leaf 0x2022043c861) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c32849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14e86c)) (leaf 0x1722d452835)) (.fork (leaf 0xc217c2b84f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23646b899)) (.fork (leaf 0x1a22c448889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc39833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a1) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15e6b5294)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c632c61883)) (.fork (leaf 0xe21b43282d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1121ed)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17d6f32a6)) (leaf 0x1f22e45b839)) (.fork (leaf 0xd219431845) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1722a452889) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 58 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1576a7290)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1ae1642b847) (leaf 0x15222414809))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae35469893)) (.fork (leaf 0x11e23445883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf61ac3184b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d432855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1646c1580)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642b849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b235c4b857)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e891) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1887092ac)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xde1a433827) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x17627c4e89b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0x104a07) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae15429843) (leaf 0x110a1f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 47 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14685c)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xaa14c22815) (leaf 0x87))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c2344678cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bd)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c23827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x168eca29a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16224446889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d232462889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15d6b3294)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44688b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3282d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a6ed2a4)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1cc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1488e0)) (leaf 0x1de2bc5582f)) (.fork (leaf 0xbe1642b853) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1a233448851)) (.fork (leaf 0x19224444809) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf61b435863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x150870)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2744a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da334658c5)) (.fork (leaf 0xea1cc32855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1626bd296)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x109147) (leaf 0x114a27)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1857032aa)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22844c889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61cc3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14785e)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1aa15422815) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x104131) (leaf 0x1a233c48851)) (.fork (leaf 0x18622c41803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a432829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744d81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x16c6d129c)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe15c2781f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16625449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1e634c59873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14b866)) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba3544a855)) (.fork (leaf 0x15e2444788b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xea1b434865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be3446784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1596ab292)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xbe15c29817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b635469853)) (.fork (leaf 0x19623c45883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x118a2f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d81f) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1766e55c8)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac32863) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d432835) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1656c3584)) (leaf 0x1762dc59833)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be35c63897)) (.fork (leaf 0x11218f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce35c678c7)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f899) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1141df)) (.fork (leaf 0x1b62744d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021f43685d) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 48 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 56 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14c691520)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xe615c29843) (leaf 0x4004047f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3d877) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2b3)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14d86a)) (leaf 0x1e62dc59833)) (.fork (leaf 0xc21742a81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ae31c4b857)) (.fork (leaf 0x12223c46889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15a6ad292)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae15c29847) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b635c698c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x202304588a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4b81f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1776e72a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a23344684d)) (.fork (leaf 0x1ea1d432835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(low h 128 [127, 126, 124, 120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 48 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x152e9e28e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233464851)) (.fork (leaf 0x18628c41803) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14f8ee)) (leaf 0x16a2944a835)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b23544c859)) (.fork (leaf 0x16626c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x160eba572)) (leaf 0x1e22c456831)) (.fork (leaf 0xc21642b855) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x181efc2a8)) (leaf 0x1111b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 50 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 59 7 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14f69728c)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x5702e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c66851)) (.fork (leaf 0x2022043c871) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433865) (leaf 0x11b806))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1696cb594)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x10815d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1a228448889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc71873)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15deb4566)) (leaf 0x1822c457831)) (.fork (leaf 0x1ae15c23817) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e636c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10e1ed)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1538f6)) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1a432863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b817) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1dc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x112a23)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x156ea6290)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xb215c23817) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x172ede2a0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da344668c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a452825) (leaf 0x13ee764ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14c8e8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b849) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3646b857)) (.fork (leaf 0x19e2bc4780f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e899) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1568fc)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1a433847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c6384f)) (.fork (leaf 0x102a03) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x104151) (leaf 0x10ea1b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14d693524)) (leaf 0x1da2f45682d)) (.fork (leaf 0xba15429815) (leaf 0x7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2bb)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d88b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1686c9590)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742a81d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224446889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b232462889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15ceb2294)) (leaf 0x1622bc56891)) (.fork (leaf 0xee17c2b817) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e635c698c3)) (.fork (leaf 0x13a2344580d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x179eec2a4)) (leaf 0x1822e45b839)) (.fork (leaf 0xe61ac31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1dc39857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 57 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x148860)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e234466851)) (.fork (leaf 0x15224444809) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf61bc3686b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2844e895) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1706d929e)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1021842e821) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c698cb)) (.fork (leaf 0x16a2744a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x161ebc576)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10e1c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x184f02602)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6785f)) (.fork (leaf 0x1722844c889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(prev h 60 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x150e9a28c)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xea1742a815) (leaf 0x79072))) (.fork (.fork (leaf 0x102131) (leaf 0x1e234467891)) (.fork (leaf 0x14622c41803) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e89b) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x16bed029c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xfe17c2b84f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23646a859)) (.fork (leaf 0x13625449883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1151a1) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15eeb656a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235462895)) (.fork (leaf 0x13e2444788b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x154878)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x117197) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1498e2)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b635469893)) (.fork (leaf 0x15623c45883) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1171bf)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23a473869)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1518f2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619431823) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2744a815) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1d432855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1656c3298)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642b819) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ae34c4b857)) (.fork (leaf 0x10d18f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10116f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e821) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1578fe)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1a433827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1101df)) (.fork (leaf 0x1762744d893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021f43a85d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b45582d) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14ce92522)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1a61cc2b853) (leaf 0x5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2b7)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023846f8a1)) (.fork (leaf 0x17627c4d893) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x167ec829a)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224447889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d232463889)) (.fork (leaf 0x1021c428831) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15b6af292)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae15c29817) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1be2844f88f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x152874)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(start h 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 52 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x153ea028e)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c234466851)) (.fork (leaf 0x116a2b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16f6d729e)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1021842e859) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1111d9)) (.fork (leaf 0x13a2644a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da344668cb)) (.fork (leaf 0xf21d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1616bb574)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1aa33462845)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1558fa)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(conC h 10 (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14fe9828c)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xba15422815) (leaf 0x6a054))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1e2344678c9)) (.fork (leaf 0x20220430841) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c32829) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14e8ec)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc217c2b81f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1b235c4c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1101a1) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15e6b5568)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1111d3)) (.fork (leaf 0x19a2744680d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17def42a6)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd219431825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x10d197) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1a233c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d22a452889) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 45 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x157ea8290)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xee1642b817) (leaf 0x19222424809))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b6354698c3)) (.fork (leaf 0x13623445883) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x173ee02a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a23346284d)) (.fork (leaf 0xf21d432835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x164ec2298)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf21642b819) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee35c698c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122894))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f89d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x188f0a2ac)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43d85d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2b45582d) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1468dc)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429845) (leaf 0x4f01e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043f879) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2bf)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x168eca592)) (leaf 0x17a2e45a835)) (.fork (leaf 0xfa1742681d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c23646b899)) (.fork (leaf 0x1a224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e821) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x15d6b3564)) (leaf 0x1622bc56831)) (.fork (leaf 0xee15c23817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2744888d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b435865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3345686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17aeee2a4)) (leaf 0x1722dc54839)) (.fork (leaf 0x1c61cc35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1cc2b837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(start h 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x155ea4290)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xee17c2c857) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf61b43584b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1508f0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1626bd578)) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b819) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15e27c4780f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1161ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x185703604)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x19e32c4784f)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1478de)) (leaf 0x17e2c45782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x107131) (leaf 0x1c2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21c434865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2744d895) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x16ced229c)) (leaf 0x1ea2f45a895)) (.fork (leaf 0x1be17c2b84f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1606b9296)) (leaf 0x1822c456831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea35462895)) (.fork (leaf 0x19e2444788b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x180efa2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0xda1a432825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1422644b889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e434839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 50 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 59 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x159eac292)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae17c2b853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6354698c3)) (.fork (leaf 0x15626c45883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045f8a1)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x176ee62a2)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619431843) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10f195) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3446688d)) (.fork (leaf 0xea1942a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x165ec4298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be35c63857)) (.fork (leaf 0x11318f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021c43786d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x116a2b)) (.fork (leaf 0x1762744d88b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f42e83d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 48 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20e2199c22105c50cc6234846503290cbe3f0831283cb0794609432b97c22ecc5a68bf88653306c5d78bbb06490c9e482890b184d0c9660d8ba719ea2e8a191cb0f1622064a190c4b10b490c56543831486330c2c53583159512065a189c7c316221eaa188cc131086333c41e430f880a100c0c8430b982e299c0aa8a6a86130ffc1fe8190860b0f5c1ee8194860344048884217842e3c8a17fc2171e410be610b8f1e85bf085c78e42c3842e3c6a0d6c1ad1c6d0aee0d68e34852b06b4719428f835a38c2146c1ad1c5d06c60d88e28851706c471342858362389213fc1b11c4509b60d88e20836706cc704426b8366381a134c1b31c09099e0d98e0284cb06cc7004263801637e2130c1df1b45097e0ef8da084bb077c6cf425b83be367212cc1bb1b29095e07a8d7e84ab03d46be41d183a235b2129c1d11ad507560ea8d5e841307546ae41b59a9e08240da8d4084a3082469e424f870e1502126c70f17da23e2125cc130ae209263de8840848f30542b283670791091642387b11029090e3bf8781184d08f60cd86af14761a9210ecf3b1e7a086e1b48c14842f3c5c0008f18842b22f445f88c11186065c0f0ca251452309a0ebc1e3182507360cd8a3914a6305c04e8094837b35d46bb80ab8d7602ac60b41b99b0a1b4c6c341b39bfa06746ff41b19c3a1f2470f41af9c16319c70641ad9c56068471640f79bd2379c62f8dbc8017002c6f18dd08017085407b81df1b4a06ec6cb81d71b0607446b981b1035e06cc0dc81bd035a002c887910d1a05002e0058d10835b06b468f41bd837a34a20dcc1b91a6d06ce0d98d46835f06bc6ab41b1839a359207bc1df037603d40e881d51b7236ec6d48da31b2636546c38d7f1ada357c0f081b5036234fc6a08d3b1a5e03dc69641e19a9e352c0f0421583be06ec07a8dcd1b9e36f41058db51b4636546be8d75189235da105cdbd1b4e31646d44209841234ac0cc8d2c841306c469741e18e9e303a0efcd99033e366a0ddc0f503ae360207ac1df03c206ec0da81b11aa2354c6a58d3f1a8234ec69780f51a5907860ea8d6083bf07446b741d783ae07540e68d6283af07446b841d59ab2000c6ad41d19ace066c6b441cd835e06ec6aa41af836606bc6a241b3837206cc69a41b9837a06e469341bd837a0734886910b1a0107360058d0e837b06b468e41bb835e06d46a141af836606bc69941b3837206cc69241b9837206ec885910919fd06ee0058d0c837306b468d41b5835e06c469841af836606bc69141b3836606d4884910719f906d60058d0a836706b468c41b1835e34840d881b3220a440c67c41b38016341a0d8c1ad1a2906be0d781b1220e441467d41b1801634220d7cd17035b302c689400b980e3412004c0091956002a0d4c0091952002a0d3c009194e002a0d2c009194a002a0d1c0091936002a003c0091902002a002c005186e001a0d0c005186a001a0cfc0051866001a001c0051862001a000c001185e000a0cec001185a000a0cdc0011856000a0ccc0011852000a0cbcc0d1812308a0cacc0b180e30820c9cc09181a307a0c8cc07181630720c7cbfd001506365ec800a82ff2f5c0054167960e002a0b1c993000d05864c8800682bf263c003415d931a001a0aac98b000d054e4c4800682a3261c003414f930a001a0a6c983000d052e4c080068293255c001414792aa000a0a2c9530005050e4a780028283252c001413f9292000a09ec7dd000d04ee3ed800682731f5c00341378fa6001a09ac7d1000d04ce3e7800682631f34003412f8f96001a096c7a9000504ae3d0800282531e7c00141278dde001a092c6eb000d048e374800682431b9c003411f8dca001a08ec6e3000d046e370800682331b7c00341138dba001a088c6a30005043634f800282131a7400141078d2a001a082c693000d040e348800682031a3c00340ff8d12001a07ec687000d03ee320800281f318f400140f78c6e000a07ac635000503ce0038633000903be0038631000903b6003862f000903ae003862d000903a6003862b0009039e00386290009038600186230001037e001861f00010376001861d0001036e001861b0001035e00186190001035600486150015034e00486130015034600486110015033e004860f0015033630480088197178400440c98bbe0022063c587001103162c18008818715fc00440c18952002205fc381000902f61bf800481730df400240b786f60012059c377000902c61b88004815b0cf4000409986720002049c335000102461928008811f069c002408d834a0012045c1a3000902260d08004810f067c0024085833a0012040c19b000901fe0cc800480fb065c002407b832a001203cc163000101de06b800480eb034c002407381a20012038c0cf000901be066800480d7032c002406981920012033c0c50009018e049800080c3023c000405d811a000202dc0870001015e040800480a701fc002404f80f60012026c0790009011603b8004806301d4002402f80e60012016c071000900ae0188000805300b4000402780560002012c0290001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x305421f85f115961bdc644837d06ee2ae439883cf080204340a487730ae2064c0cb87c308890dfe0278029004a304c1f98c1486d32b2c220413998d6079a097c037182200e401a804f0076000c0148025004e06641bf8c0f06d2306c1c2838f09da30541b2836b079a2d9410d839b025e04e42248b2b095616bc11684ce87372b2c6088c1b071e0e6c223838506f2065c1d587c7085e306c22284f1088a256c0a389c689e32cac0c986ad182e08b42d984ab099d13b66098029004a0dfc02784151831133e5e785a08957133c60c44478ee61bdc3984369804a0dfc014804f06d612ac1bf804f005200941b48199088e12ac012837f181e129c19187c7178a013c0148b2904360d92246c3cd1829111e2558027004a0dfc6078029006a2b2c01b803b1822013c2468c1506ca0dac1e68b650436111c3de840702722ce45a68b4f183214e425e8b29098a1bdc398444780520dfc027802509560d941b58c15079a2d9401a803b004e303c56580371822123400184ed16962d345a78c190a7215ac25e8447032e086c56584f11596123426286f70e6113c65998b3d09e21ddc3bc8439184d13c624686f70e6113b601b8027004a00d401d8029000600e41bf8c0f09563054027836b079a30442468acb06ca086c5b28447032e10bc3e3840688732bb421c44e99cea3a2a26acec105523b0a223c44706f90cd63f08334898b1ddc3bc843689671d043a8873489570094014804f06fe304c20a8c1886ff0dfc60d8c190b5e08b425b85a11932166a254cc1909861594249449d94de305a1d5c7c302560eac22243f196ca125a094c1090252064a1bbc141133a2aea0a2c4b106ed05060a08145138d0dfe01b8c11009e00a4012819907e212741bf8c0f125610fc3dd8847182a32241f983cf15961bdc5b288410fc2129c0c9899d149e2aea253c92b0d9622041d144a39822211c3f087ad10250eae5b2849686ff12741f8804f000600a40128199181e10fc60a8c89079e1bdc60c85650ae21f1c5e2837f0d8a1b2c1d5819686ff24ac3b5837f07461dcc25183a087570c8c1d544a392de065a1b7c6a706dd12862928c24893b0094609804f00520fcc60a44998eee21644a2448596622ca40a8819687e732241f98c1887e300dc6088039006a013c01d8003005200940138199090a123460a83f1181e10fc24c8c89092a126c1e78acb0dee1cc460c811f0eee1de42b8855d09422d2c5a684370872309c0d3841b04420bec24e82da89432b2c0558c11091a0de420e841b044205e417d82db05de309415385b704e510e649a8438892f125c60c449f8e7e1d3c398449d85de309224cc027181e00d401b8c11091a00ec565837c892f14dc64f853a881330642b2840887e300dc60884850332303c21f83f0849715bc12544938a6e3062248d0ad034a42ba247c7bd032d0dc6836906920fe41ec848908d213e427485590a9216e42d486190bf219e433486c8370891b2404488848706650fc656583f0890f31e416d4485809a009460a8c13090a31ac0f3856f183112161e28c1888d73f8c2358fe488ff41c48398b43168a065a1c7c901071d05562df8c170d5a28e45db8323089205540cb896314dd11561fb859c88a72e8c66f8ba8870b0e1460c437f8f8e2f141d1837f165111463698c0e88873ed47e54371876e435c876844306e1113e81581a32059113686b8442889712dc2cd4449827204bc5974447823e10f220acc150ade0f32205c71f0e5210542054445882e10bc59743b7876e438a221c3b721c111062f886f7148a2ae21e8c3d1182d10fe24f8c14887b1bdc398443b8fc21f0c19d443997ce2ffa21bcbbf1776309a1bbc5ad0b4505260a48376886b10543b5442f82ba05844e2441d8d560dea1f8c9010fc6248c1f8824d149e0ea220dc2dd18ea0b6220cc9010dea1cc220bc14b029a271220accb30ed9103e45f88b888171c7c394876a881312bc29b41379822204409b880e827304e46084407965633dc5974155824605540cb412f825e3042200cc150aca0f3a1ffc6f30d490ff62d6859c827304ec09c880c87e730542b783ce87372b2c1cd838f06f905560aa815f13890fc63818bed15710f561e28c1887a31094643842682ab048c0aa43c79822211c3d68816878b304c2b781e4878321244268c26877f41c428c9072877b431c2e090c8876f436c0d390dc876b2674527895b12b10ece609883b0fde20e21d6c92b07450eae5948151166104be097813110190ea6443888503250e961918b9e87472f143e388ae8743220443f8192873f42545a790968737240437a872e87331bf439741eb83d6304a1cbc8b919ba22c21c7c911045a0b6a1c2cb4f096e14e21c0c83919a620ea1bfc88106450df63978cc50e590cce488833286f730441bc87af0f62064c0cb899d12b6271a1bccc11101e334c40643778256064a1bac4e9190e13aa0aac155032d0dce480834e868b2d3c1a243198632305a1b8d0f721d243fc87a90fd06010dbe52888810dfa1a921b6ca4f03250dae60a836519160f321b4cc1516ca0f321b2c3d118290d7e43d8c1a86b3069c2f1435792be271a1a7cacb0e061cba1a2c4af0a790d0e1c483850321022627284ed011214540ca43419826062c2b381d6867b2f1c457433b833a21cc3d787aa86732ed45d043378f8a064a19acc130f86) (ReplayFast.packedGroup 6 0x74412f8dca84bb37dc0ea8ddb1ba107560e88dc71b8a082c0da8dac83a306d412a8db2836b097427f850103a2075427e81b48a0306f46bd44ff888a362a27ecc1509fa303c6a5866f1a9113f66098d4b00da352227bcf09000e3c2a27acf49000a3d2a279cf57057e3d62278d01d087e407a276d09502aa425a1bfc37f219216c4863437f86fe306a267d0f1035243ca130d0f9001243ea12fc2551b6e098422281bb1b25095612f84cf037a0952267c4451b1d12ae0528ac7182d123e3e3891d116d12160c181ef03d1112676082b91d85111e60d83a1006e2e7a222cd8508a2361a220cde71bd21e343c3819680a3195c6038050886f2b2c20ecc1b173e2ad44cf83a0882b267c5658649138d102e60d8ba71752293c1d04407833e0652200c36107220cfa1fec64f102d0fce35988a8879b41c428f90728263304c094813110790f1e7f18fe508d62a8460b43bd98362e7c6788ba6849f30642b2824e876720446084259981e1da412c83ab8eea065a1d1c223044a06421cfcc1102e207bc0e243958b720a9c13a438f844a02521bbc54d097213921b8c5150a2e06521b6c0e301ca06421b5c4cd0996064219acc1507a610fa199ca23145a065a15fcc19072a305212ccc0f0ed204643b2425794ce305a125c5ad096e16920f1c2a5032906e654f8aa3032d063655d8ccb157905fe1398c4504ed05562a78c18829305cc1ba412f872a14f2094c8391825044e60c853f192214e2086c3f707f9042625e853881631e3c3c88c2680fb217c4318c268077304c60a84150ade0f141e481e3016200e603e8194806f29441b640298052306c09785ed183100d64ce81928053306401a80371822303c1c7804d1cde391471c80451bce098c0d980271b4e00946a481b503aa074412b825904c236d46de8dc9037a35ec6c8825f1b6237146f08df504d6386c0d881ad1c86395c01d8d3b04a2353410482531af2363412e8dad1b8237746f882691c320a2c15d8e411ca639b474081b91b12096c6d58dbf1bb237b41338e15050a0a5471f8e4f1cd639f474b8113203a04bc01c804f1f1e000c00e80291eae06642f585ed0be2179c60a8f7b06ca0dac20a83cd1cb614c42b8855d15961bdc10d8e652072421473c8e931d560e6c0868901120e243c15f8333029224dc5a587f5100604a4420824b06222ad455c87c30e8e269c4d68adf15da064c39a8437184e04243538ba5032e05fc0c689948293013473780371c8a38e40228de704c606cc0138da7004a35240da81d503a2095c12c82611b6a00d46de8dc9037a35ec6c8825f1b6237146f08df504d6386c0d881ad1c86395c01d8d3b04a2353410482531af2363412e8dad1b8237746f882691c320a2c15d8e411ca639b47408c0f0372362412d8dab1b7e37646f682671c2a0a1414a8e3f1c9e39ac73e8e970052013c0898039025e30441c784151cb6399473c8e931d5606647ab801d00063e3c80e85eb0bda17c42f38f7b06d630541e685710aba0d9410d85312072421408689071202243c56586f707360ccc49b812915722b7c57681490f8e243c48383b3080e1d1c21787350d4e05520a4c32303261f843e1884102922ca215fc4a70f8e2f141918b2882ab065c59f8b39184d05264268436825306640078a510646064c3f087c310822ca43fe8b8d0625043656586f7073642e46088f4906fa1cc43bb87730ef204345a58b4d086e10e46138129070a294408489a7135a2e940bf818d080e2654247412986460dda086c6f715961cc41be839b06f20434094844f09221bdc56587310ee611fc3bb8f0b06fa02ac776900f2146087472d905d21e2439c7fc90f918220e7c7228f6506f2107474c822102aa05e47528e85218e382c13882731d7e3a3c70882c7057e0b9c15482a71d4209fc76b8efb1d86309475d828f1da63b3c71e8ee71dc6392c77c8ef71cc23c1c7828e751e2a3c4c745821705fe3a7479c8eb71e8e3b2c7aa8edf1ec63bd47ba8f031f163c447d082f91e6a3d147a98f611ee23e1c7ce8fb70282043457287471f9e37446ea8deb04ca383c136828d1c76392472f8e731d123a6c7598ec71db63bc47808f0f05be3cc47a18f511ebe3db47c18f9902921d2419a8fb30746064c7e68aab0d5a3f7c7d38c171f763ebc2318fc71f863f8c7ed8fd71fea3fc47f69009200a400480d9019202e40a48139025206e40d48199047208a410c82d905706e10e8e37b8ab7070a1d1c19a8192825304a43a4874107450dde1bb81928737293c1cd4149a1a21764869410d95961bdc0a083790e621dcc0868ab9032e29440a484450f86064a0a0c1410737267455a438f9832304c089804f0052009420a43858dfa294455a437fa18e43241de8bb7182d044e0978037182200d4027803b000600a4012819902262d2c5a68c19181e10fc2f88c1515961bdc55b83f319122ae44ce8c13079e100452885710646064c3e187e106ee200c4208cb3107d0dde60887e10f861cc41e38773098a1212089c037004a00d401d812f0072013c00180290332303c1bf8385183210fc60a85f115961bdc644837715720f3c2008a510ae2064c3e18323094611140cb87730e6a044c205438586fe303c21f812f006e00e401a804f0076000c014802503320de40868385183104362518c190be22b2c37b837d06ee2ae40868192870b))) (q (ReplayFast.packedGroup 6 0x1b0c1b74491927a1b6a02ac4a500a9087e2be821e836b06d430f4209836a375c10484ed1bdd09b60da826d099e37621bfc49106fd186e248861a89fb13f430d464ba0da4202321d06f20fd1906836907e8c7f411c82d463da08e416231dd00905fd18e67ef8ff68c6f3f847fa46359fbe3fd2319cfb51f9918c67c58fa08c5f3e347d1462d852a3dd210bcee7042d18ae77482168c533afc76946279d7a3b4a312cebf1da9188e74a8ea88017002c741462180163a0230fcdd704d906d630f81b51b5d187e6d58dc284c3439c13042bba1ca0982145d0e721d9097687290ec83a30744735425183a239a2005c1d1001639b20eac2511c9d074630f825d05760a2c0ea81d11c31187e1288e548c3b09447284261a1d209821dbd0d9076d0dfe862837e8c37430c1bf452fa18214ba30cd0bf0a5d1246849849089fb424424844f1a11a13f2222d08908890bfe80d82fe85f3406417c444fa02e113c2789024889f113c81946179f5218567c985019efa13d610e8f66852b3cdc14a428f9e660a3a142cf2f050913ce795827e843b0b0c27984f51e52087479f44f589ea3d32279c4f31eb5085e77c821684cf3bdc133425b9dea096a27bcef104a50b0e30982c309ee3bbc2808efe89ef13dc78646139db21846762860f9d5e183674d860b9d12182673986079cbe0a361328e4884db37b4104426589da181c146826d1c1e37ac13246079c7238ea276cdd5099f36ac6df41bd9a7606f2180cd39037909861808261099e43da130c26121fd0c0618084ed099e43d2276c26121f9124624890ab09da427a248c491216d13f627e90a909da427227ec4912169111622290a709da426a222c49121650bfe17f84f120510bfe227903685f30be4278902685f3113c81a42df85be13c481142df889e40c214ac29505be08747a342df89ea3d5214ac4f31ec50a3e1478295043a3d1214ac4f51ea50a3e2798f60850b0a14147821d1e850a3e27a8f50850b13cc7af427f84fe0a1410e8f40850b13d47a7427f89e63d7210bc21704fe1404783427f89ee3c52133c2ff04ce1404782426789ee3c4a12dc2f904b61404781425b89ee3c42129c2df04a61404780425389ee3c3a128c251052a0754709828484a338e471f420984120a3c13f82671c21082671c8e3c837b096c22281bd04a6082412884fc8c0b428419e90a28a7730645f7853a82cb06740c281648c070bac0bb827688cf3f8c7f283c708cd18060cd86a90d4917fe0cd86b10d49100600084008b47067425a816d02c90ff6608884b07f9043660d83f70b5a043463e85a28bfb066c05d8094871f066c1c741498a2e05222fdc19b013a0fe404a4439833a061c0b24009801210e21dac001076917e60cd83fe848b0914608431b847e0c6a189c19d06250cbe0ce832e84d305740b08269085d17de6f4877b1bcd17d622e8c8d08bd17ce3988cbb0e6d17a655a8cc9157910ee588843a81b3067c06c45e59086304a2d0c5a11835178e00389448bc3210460945df902e3042210c421182d177600089588bb7069c5ef45d3800a26522e8c1a90c0116e65368c168b6329a460b433f80020cfa2d5c451181a1b522d4ca6b182d167e00186968b3b06740b2441f883e305a211c423182d10962128c16885310a460b44ad834612b2213c427182d166e0d087de8b33066c04a4033833200ca0f3c1e718250e0e00283828b1306942c441c7838e30420e0c1c11821020e00180828387070c60841c5838a304229fc53f183114e629c8c188a7b14f460c45958a7630622c6c19d0f550cb6003832c87970f2c60a45418a8230622c5c8131821161e4068c108b0b203c608458383522fe21e9c3d318290f261e48c148b032e8c60d457f974e306a2bdcb9f183515e65d48c1a8aef2e9460d45739742306a2b8c59b183515a63b58c0e8ac7066c35245618ede303a2adc769181d155e004860c84d333ac4e5404b8096196460841d584d207546f88de71bd21dec60745559b4e1c4c6d441d583aa37420dfc1bf182115461c883930321153e60d8bc510f60ef220cc6550831151e5598ceb157114de737884f1ce114ce25d81908493304c42382488263304c18881311096065a27ec4fd1a9907560ea8dda86ff0dfc867452f86fe43320dec1bd1af111162228d888a3f20ec609451984ea31a413c451582ea023c13b43df9f1e0f7c7c845139d82231476145119fc62a2c7f2450d9d82232c761450995960e6c55a899f032504fe55a813f04ad141e15f8ab48a0721541098197000a0652280cefd047e3bea27fcecf1d8231fc76144679536309a1e7c00107ea100219ec571182907a60f48c1284d72ecc5d78c2684c70d4c2df84e484bf0bac17042558da20cf2120c64d138d08fe4998c0e84170bc416d41df848208fc0c841bb98261f1c09441b3879e3052056c1990c8501e603c80ad032106c63df88bf116506be51d8a37032506b62338463184903d67c783ef1f21002e0d7826b035a06c40e88e1b0366097c12a800b01ea06ec0ef8df91bf6082c1318da91bd21c646bb42639afa36541318da91bd2361c39d8c0e84c7368c6c78da11b6e37246e88dde84ab09546d8826301ee371212fc26301ee097c6e48de1001637ea135ce391c8506be72c8e5704d639140d78e4684d7074470b828b0576097671c8e4083a309ac12e81d51bc2) (q (ReplayFast.packedGroup 6 0x15f630281bd0af9094e0de86050de2094c7d544f5837a181427a46098c0a06f4304480f837a18143038eda89db18140de84ec851b18140de828c84db18140de826c81ef18140de80f68a0718140de85031d6d188e005862289fb0c0427e437f86020dfa30dc3010c3513c618084f08c7f1bcc31f463d8de618f217cc7ad05f10bfe3d6900b05fd2036379904290171bcc822435592ce0d5460b480583121672401c1bf009a0712400cc1703261ff44af825684b3303c075866104b11ffe21f8ae5182a0d9c22b45b198220bc40df45a98b6233842d447fd947e29040c947f9983215bc249477f958e1dfa23bcec1056e3b0a237c46f08ee30923f9cc17014e16fc20f47f185da0b6a3f7cbc50f8e22da3efcde90ef6379a104cc171f7611ac10447dd86060b823edc9090b091f660de8605051a13a427685371cb91f5e563870115690f6e17882e287b30f641ed8c248fab267c3e9cac315691f466098303031607a2393c5bf0e4d1f3e1ef8f830f9b3d947b647cb9f323e6c1ef8f650c291eae1db8619089a1eaa3dfc8b119ae22ba3dbc91f10f206d23d4c8c10d8a22ca310c43f0791002e30286210f6e396c3d987a900151ede128800a8f6707dc72246f3983240e425e903a8c0b382c0bc8e0c8603181460c41bd837a195c18046f18de21bcc60b47ada01e2b6480647aba1de09823d4c1d503a11e9e38486cb0ac51e962b285428f471c34333868a8f4314dc723479f982200f43cec54d02ee06fa014c059005200ca0a2cc1b0b9a05123cdc4830916309233ec1ef0cf91e6656685e88d2b1d2c34a81948f2f10fc57284608f2b256c4b785dc8b8b171459847938e121c340c946ed8dda305a38ccac30e311e4601e80328f1f1dd432886c30f1b32e439847878eee1de4613477f8d72095a3b8c0ab0d720f423b7c6cb0bf11db6484865506f90d8e1a5836282a727240a989c686c70d8c19f43818702304a3b5cc13108e1ef428f4097815e025a2e2c1511651169e2e285a70b491da660c854d0a71179660988470f7617923b3c08d03291d965e286e88dd71bac4e745df87ca0652122cc11108e1ec41228cb10bbd1d8e2a28c248ec30c0c16c475d908e065a3add07b20fa0efc82e90648eaf25742ee4727814e1c9a102ce6f040a39c23a9c7c9116d1d4676088cf1d8508267e18fd71fd906d636588ae81ef06d407b82088e9f3db47c1474d9cde2174738474b982e028c23483d083ef39bc0fb8e708e8b3f8c23d8fe48e8730440ca867300861a5a09dcc130f7a2cc409d85e08e7b4144832473b84ba0aea07ecc1303761f1c07e472b9cde215473847299d323a82393c17704e11c962d785a48e4316ac2488b008e3f3b044698ec283733f8c0dc8fe48e3b049c09085a88e3705dc2754123893a048c12b471992ce0402385c235046e0642382c2290456064237dc653169e1b5a37ccfbb1f851bce79283551e4d1bc679289671e4d1bbe3d6858c82672f1c3688255026622d207ec0fd0bc11b9e45e86e68ddb258c4e7815f09391bae65889cc8dd322fc34f46e79186309a372cfc70dc73f6c7f840ff820e03fc2f24097812e1662370cff120091b7e46081968dbb0c3461246db8fc21f940c946d99d423ad236bc9c919c2272a36ac65113921a940828cb90e691b4e35585628c8b0e0c0ca40ad8c8a02b2366c7bb117e22da364c13d026a22da2adc5611982156a080c9c70202273a361c6510eea1cd2360cc190a9a044a2b4cc0f0ee61b1c2b446bf8b6615c2358c6b118311af636685628d772b4c32a86b78d72242439746b18ade124a354c7c70da22f3445746a792021a6a352c10502021cc2351c8fd0d431a3447c469f8f7e22da34ec8fd0d371f8c47c4699867a16522e0c5ad0b811a5e60881c118ca071a34acc1706a2119421446938c9202b2348c7ed0fd6064a347c30305c91a363f487e703251a2e32680ac8d131c3c47f87730d662b2c39946878d6a1dcc399440f8f7e103a342c6c51182176645c8cd1116907fe2e785d90af507e60fc81ff06611a0e11a81648c031b043004139982604e40f245c18b8215ca299c4b90a651a0660b86790ce6028c1e8467f82ee15641a98263193a138a0a2c145183519f60b981c48cf70d2c19f467983de07cc1984677830a167233acc110ab205dc0df467383de07cc0ca4671814e10821c7c0bb01360e3a336c54b0211050e0a18147165119ae7f88ff308d63f5c7dc8fc28cd3305c561825686570adc137424f8a963064257824e83532b240d4890b065519962a583870a79198e826906085bf40fc80982de8cbf3fa47fe46599f7e3f6230fcfbf1fa5185e7ca8faa843b08747bf46159ed23dfa27bcf691f0913ce27b84f28c273b1c76d46119d8e3b82307c5031d61183674e8eb08c173a7475b44ed89da3a2a132c2651ccd14067258e6689eb099473042c39c96398213fc27f0c2e3f0213fc2530c2a3eb2129c2530a023e5a129c21d09ea3e0210ec21d04a609fc1618f2c843b08747b542538c12094c3098ef28c13181c3088edc8c0f15f43078ec88afb140c3068eb28a07140c3058e9e8a0713b43048e8c89db0a343038e76851b09941468e6284cb09b41328e4c8933241c0038498868b0d1460c44cf887e2be204ac19b01c6027411b8094894b2144106850287ff2934355819b10ea1b341ff436f8336) (ReplayFast.packedGroup 6 0x9c225ec4bd1831264e51c8c168d27199c34949918fba315c3b048619cde2184738498f95ca26124c6c92b0f8e22ea4c5c793091926268389073168a1bfa4c3cf8f1f2203d42ef4715909a221438a49858f26064c4cf8aba930723ec4818c26930300140cb497f97da21c43f9497d8aca143a4bcc2a304ed25de13b827305ee02ac39749738cce06ea41acbed106925c615382a1184908f643a823c92db21cc43a819292d73e3c1998f9092d31ec445f88470b35259e3e2858c92cb306c4a2857a8f13170c2d6857e8683304c18183408d0f250c65686868f071e0c3c4847e8de33bb417b8eea83a31bc40e889611cc907460e88e7c92c339bc7388e5d18e2396a416cfa71f4a0fec51e8c168dff41c441690728d271bfc34941038206065a4aec9cb195e273a4adc33d0aca2cc235fc7c90f82214a0fac99f015907c660d83090d7d01ce0fa81f1184901be0ca81e3014a019e037807300ce03624acc1df097e1672243c48705b9255e175870505b525564af81af0bb9254e5e2886b0dd21b7c45b468f84421a3a4a8c23f060622d24a7c6f511f12536227861f9fda3fbc2888fcf0c3d252e176836d05b5252613b889101160c12036c06d181d251e0538270928b0fec51c8c168377304c49581ba92871ad43b98734928309dc625827883f707ec1018330873f3044175839e927f3b041598ec2884f305c2138c4b085117d621f8ae5066217d2314cc1b0b5e1682312c6290c4a3b047618eb918fe3ab249ec3fb0a8d047e398811f0e5d24ee176822d05c9202e60d857319ba15e231fc63f0be2306231fcbed05b510e60b784388c7b3e3c5158f9085ff0bfc31f428585fe18f212dc25b050909461288e7c8de3074473f463f901618fa14ac80b20ad0a3e14786f1052a3dda49cc28f1ee524de1478f7085f3401c17c4911867a3062389c713181d0bde17b891118211c463888c0e8077015c01d484d99be2132499cc1b045e205a33dc551032214cc33d492f887e245c60746bd945e1abc35e484390863062338cc170b7e19c2496cb0f12ea0ed23d1c7e50f4519f633e8c1084b303a412c46658cca3062494ca470d7920b6294882c924f12e41fa834b080116a62d48c16924b03943c8492190da1ebc3f3858c849f093c60c45018c0a140248bcac70dee2ae2489c577121b17c460c490b978615e2477c533022523b65f6882291d71b0460848e7976a15da472c69111f1238e60d85ed0ae123860bb8c1091bf1c0c48e887b0d4d23762a5853891b3401417c48d180ca00ca466c2ef05ce3092464c5c5032d1ed63da86ee918f08b4260c2ed04e912fe25f84c103211116222863c91730fa41f68c248cdf0a3427684e903ee396a036c06d0cde304a033c06700d209d2406cfed089f2034800844e840f2b0c28340759cde081c738407380e601dc13a406f80de01d413a48ad8e6632b439a475d90961d72455c91f11f11b863ef8c0e8cbf1b8417c43ed9f1e0fb47c843e99f223e3c1f48c1487db0fb460a42df8cbe0b7a452ca3d07ee305a451c9a91f2122764118035933e00d22d0cc1b0ae232642d0485390a6304a0e3cc11038e30f40e24899916a333445946cf8dfa1aac43486ce912b2e4c5cd85e8817302e40ca489184e201c413b488f9d5a144c75a8eca8fb7304432a87da911316fc053827a890b121460948878086220e0f981c88eff2ed43bf41e38546078a43ec5b30b491b3e52386cf0ac521e6006838d007e21723b1c5490ec513fe76884ff1d5a3ad207fc9c902a603fc0cb4877958628e43ea839b0325092e1fb85cf0495218e1708c5705b112365228ae50a8d06ce60a81b31912123221ac435181d19ee1b083f50cf5217e484885a8fa728e43e9485d83220db401947518ea21c7c0cb485b95961954398485994722b1c55a44a1a0e241cc1e684a08383304417881c0907f20fc55c482d8a4e06545a1882c90af202c82a48538ade075a427c45108b921361cd8ab5133e0ea2424c34d032921166418424908715bc332483f956a10fc41f47178a9a304238ac7170e2a064a420cc1706a220f222ec45d1912116a41fc2bf00ad00e60e28803007120f660b8429188e108a059c0b307ce065241dc351032920e648f88ae8437086c1b383c59666333c5964057982a304c02f856f091a015c1e2483795720cd241ac87b178a2eaa419c00308ea0652417c16f04e120b60018196905325ec2ee482787de0f2a412c2f504e1208e3818acb156908461f58c24841f083c10881ac90432b345618420903f064c191897b133a177240ec3350a8e1c3c60743738caa0dca054ca590152109240cc717006d057e4e7810102be065a35ec7090d79205e5e2857a841b39bc738820d042606521d5c773075520560df80850381102e60d8bc50815204e138808704e9204605f81948fe7248c34e47ad817617ea225cc1b0b5a112a036c06d18291bce2a582628c3b30440bb8041037d0e9660d8bc50749107e60b861d083d18ee60b80a70fe616fc30ecc950841181e0d08196888b1eb431d42df8de61eb416f430186021112227c7ad089d1816302861c89e71bc427942858de20a120dec605037a181c770428f8de20a3a316c6f10c590946302825083ab18140ea4265837a181413241d18c0a074213fc1bd0de2181413f8fd2843b06f430286f10439183e30281bd0c1d)))) (q (q (ReplayFast.packedGroup 6 0x1e9a54bc3d707052a5639d9072952713a47514a918442180a547c4e90c192a367c78f910c7a289c6134a8b9fc63f943a28606897f173c25f4a899ede3e0a303caa30c0d2a1e7eb80c59f32292c7e140c3818603140e243e59f1e0f947c847cb8f96292a09dc6610a3d03f607e813a838f304417581c6950739bc738820d033e2142540c2e1038e024418d4a2d9d4628b230ecc1105d61872516cead111e3ad45164a7f9fae2032408cedf04b511862748ea31d6902be057819480d71184035881094fb36f46078dd10fbe183a53dcc1b12da0ce219fc361067d232623780af08bd12fe25f87248c131824279413b8276232239dc5270a52065230fcfc51fae187c39d8fec880310040c8465d861e1c920fac65d03e9087610e82530c2e29e61ef8f6494ef185430b482992be20a2433c86710d2064a53ac005075524ce116893292df05bc2ce45f38c9e1dd42f9475792de1d5a2c6c7c10b1904c61248c13032e19840984a7385fa0b9c1704a718dee303a536ce5b14da304a537c22f10f60bac16d4a6d89ea29b2297c2210fb911361bf852f089911d67f184751fc929b627487a102b91f2e7bd8c151ede3e0c3e548339fc63f943a2883303711dbe356876e94d7167413e827690a3214442a819694d33b045068ec294cf0eac12c8661198215820b5c16b0b3929960cf81968e3b05dc337430b86161c740cb4a5d95a62002456c8ad0e6a195c0df4a5990e621d44004a5782da16c252acfe308e23f92529cb3b1682309a324c7010c921cba174c2e905fa0b82526c8690edd1cee2358fb8889b0edc226873a88030c3c20046198c321132509cac7145e281e37b882d95ca2aea3ecca2f15ca245a337c5c309c90576503815d0cdd1bc6503815d0fb1185e4168616837b057450381bc8c6720b43194443905a110a132c15d04c909fe416815d140e1bc413f421d82ba281c10e460f82ba281c307457d82ba281c2be44f582ba13d2304c15d140e1822407c15d140e203a276c15d140e13b2146c15d051903de0ae80f689d3281c2744503940e05742814623940e188a005ca0700163a5475543b794260eda226ca130899292e4168fae9493281c7484a47940e3a3a521c82d1f6122fe56986570e5d1b7e45f86de947f05b42ce47ab82ee16bc272417d82fa1672129ca07105a05747bd8252895b284c30d87aa808b013c02284ac946b13547564a2d9d9a3a643064a2b87ee2592511c331182d28761578c248ebf1d7c35140ad8cb602b2308c61104b5286e2ac81be943305bc4ca408f817e023c0ca4a178936155a473cc1b1472239a50ac1771329284e8688bcf21a513fe75d84fe83f72c9c591832483f307e40fd81ac94231a4449188f88b8316b460d85c30b8233dc2bb4a0f8e6632bc39b4a0d856e0acc0ca4a0b845a18a2504c16d0ced281e742822f1d0d28167c78a231f21280e0f185189403215c83449ff8662108a4fec78713f7241c42d46138c2613ca04ac0bb07f202524fcc20b0d8212ec1b649f78e022b2c4cf8ab693e714cc29c49f188be314c23049ed829a05841e24163896e16bc1da414f829e058c1e249e5891227920b2c16f02c9279e15f86b1182924463fe8c168aab05746078dd10fbe0a32136c26d02bb1554607414b829605741e2471b926e3e1a1dac54d0e3505463e385c5122205441e283b5183608b460c8c1b096e17b431449cd896e18a2182c305055a0f621dac14f029a052c4b7886b074227341da8c15033230642df89270cca14cc4d18c110f46303a4e6cc17147227ca2eec17504e509b613680f70fbe374a1dac649133e2b2c4e642698a6614f20a8c7c70b8a2d0c48889f11832305443f886b02a228e401b8c170332249c4f78c110f46303a0a8c87b02a2057460c8c1513ee1c4c1348c190be227b424b4269901617b44f38c1104d20afc2ee8701074109a60a88269076a0e824fbcc19182a27dc5cb887f110214224fbc80b0be227b424b49f5983212dc2f686c093e3306460d84b702ba058c11785ed13e227cc2d685a093e7305c561849c93e3306c25b88a50b5e08bc47147a3933e1e8a4f7c5bf0a9a05dc4d1853309d527b660c816102a2057415f83870bba0e845658649139909a660c84b70bda27b42a081550c9a09a24f6cc190a9612dc29e49eb8aa616524f4cb2f19ce2cc2354c92b0d51279e175822d05b5279660b83530c75278e608803d037d181e23a8a9f0c0d02260ca83510111278612d8ecb1dbd277e1fa819093bb115c64a8458938327042bd49db8412113a4ecc2e90d2d1dfe3bf8c1693af05b427249d5982e1ae412b49d38312168a12dc6f104b513ce37884f284cf1bc4133462b8de218aa10bc6f1042d0876378821c84a71bc412949d18b7e05dc2718c9d09c9270e5e3886b0af5095e60b8bb504ad270666c8578937f1bdc5658abe88b7175c05a845a8c0f181c0ca49bd8912305a4ddc5ed132126e649587c70d8a1efa1fdc3fb147a305a4dbcc19095e26d62a6853c852f0a6c14b81d69367062c287406b88c201ac22b468f85d61a3a4d8c1550a9a054c4d6c655182126ae01b819d0cf526a655b8cf51575269e56986550e5d26962b784968673306c51c8338934705dc1758705013e09c24d0cc1b17da29142bd499b8dea23fc47c499982ea145c27549978a223f3a394cecf09fe144c39449958b7e) (q (ReplayFast.packedGroup 6 0x5bc0bf43ef87de177a58ec137032d2c6e56180350bd1287625b8a1c92cf0c8c4b340c989be03240bf4b1982ea0acc137435d86ba143a555caab06e50cae050832a95cf247c5734a1d8bda1ac24a7c91f10f6253a1ebc3d714392a86221863487bb00d455a430587ae0f7418241f1954207c2540c4cd150111260c08194855f078c1f3897084233b04761844914d20abc1f38210945328bc57c4903920628a258bc74d10c2065a118cbed183612dc11846dd85fa1b72182c2b1060908c65f68c1b17e218a411887f8943b0d6c1e940f5954e28741f280f514d2184a0c6c2bf158606320bdc65302f52c564d3865510b61ad409b83b30207054c0814b0d954215c2092c1250ac10ce660d887117da0ce250bc5d5142d2c2e60d887116132ed42b9406783c6019c0ca4b078bae2c1a0b2c22302c92c1e1b389b2874706441d1816495a321ec36582d5058e17fc138494f9202253a0fec1fd032928a65688a28960b113c5438fec94532f8c5d885828483267c120417b9452271200bc16902f6005a57ccae50e1e151a542c5db184d25d60aa8540856b055429e42b1856a0ac40ca4617a10a13c22e5c06503650c56368831512ea2f3454244f389e6185a033c0a100cd04d609a813d1161056e0ad80828467172c50b4231846208cc2a840f1832a03c406c4ab1958600d455d49d58462061c4b747b985462752377c7b90ddd2a062b7849294fb017c1ee81b293ab05d40bf4973816e078a2b9c57719ee15ca4abcecb04cd1f5e467898114191cee49b8af88dcb215c7c386e48e3b19443ba8730863f09b418f46c998362fb4473433d867a3062307c01b003200743a145b19f3a18ca028c051183215bc60a45a59b7a303c6e88a7d0fbe1136309851307b10e761ec860f0a26184a10ccc110a9a086218fc5011559086660882eb04310c764b98c12863717b451c8c1a85bb27d460a421f896e1b0202ac8af00aa22da028cc1900a2087c2f68a39096e282a02ac11b00a9087e0288a39183508660bb81c482bf1c7c084c47712b103364c3819f12d5030e608854d02ee16c2048c85720a241a4832875b0899014660c80510a5614c40af8c1b182217c45e2871d1016244c58783a1133e1f5a028cc1902be306c60880510a9a2fb4558405596621714364819680a3304460c854d182230640af833d0b4a27545638c1b178a304c3e3805105d618740bb8803038a030c0df839d0cae14e433684b90b8a255c3828713181e0b844a1892b019a02444288a810a3e0c74330821f00a901466088c1902be275460d82eb02ee200c0e281bf021208bc53782e1004e033404880508213304460c815f0b4a0cf41758177037e07144018c1b178a304c3e38c151922044c08484b9166217142c085c3176a138c5a2873b033e22440cb88510e0a009c16e823f0a3e198460740558432065a028c31b00a2015418f49d59832057c60d8c1113aa15345f68ab1983621ec5e2854f0aee12f438e49d598223064178854d0f3e30540898533097212ec1158ab08cd31c144a545a59832159460a44ef8a9a05dc2df84ee85172b4c4ea42618516098224ec95f0cd106ee2e7830f0b49057e60884b70a9a1eaa091c5130c2103ee091815f093903e607c80fb0375096e074825a85f33fb417c41299826248c0944b0392723e1a372cf9d0dc92b3e567896a88030dac20040b19bd202c46f34aff8666271250ecf7b182a3dbc50e8f831eca0f7c5534afd88a2117a15dc7c70b89097612e82ba911f223c4084afb81ee0b0a57ccf8715ef3e745244adb95b63f0a57ac86513352bce7b28a1c95571ab444e494d8cb2253205fc0bf06b61162516ce991d42182c5164a439fba3fc250ec4f7149613ce7bd861487b33a642be8613146a13ca182c30505560f624d1cec11d86112450e4959955639ba00bc017002625624aac015001a268a43cc99d01c2255221cc4b5045210e2315c011001e21e2147c62b051d085e10b828e8c5b18ac31643b7842e18b2145c3b7051509761db825c8c67290c3194af194863f22524ca431f8d09461288a4883a3074452442679dca099a523ce7b148d12fe11384be93e727cc60c4a5999b2296222ac45518351a4e3f686929363152c4d8497f8e1e25fa577c4bd0be214fa434ca3b10d129363558a4c8f6b1f843da461f8c3e0822047c077011d294e529907290731b4441c480f8c2a185c7e245718b5e15c2279c80f09e52bae05280d8952b2a548384ae9923a2b9e43288f894cf3b2c308465f9fba197a12dcc0f01d6299a0dec1bd04b52b8e2d685a080d301a41374ae189d2182a094c66702512b763958406889b41dc180c4f1060211323dfcbcd0da224ac3e387be8dcb290c37288d88387071461c81c294973e6c5254adb9eda2aba56bc5131d950ebe1dc83ae8dd31a14374819695ab32fc0d84acf8342261a564c787141d101e838907308fe14a4293840684b309640cb418f82ce063c3a484ce957f0a548344ab396721e1a558c36d04152abe7c18aa6945b28b426a8eca94373f8c7f2847188e211e4612421983420862024cc110092286a505ca0b1835181e771826688f711ec3034aad9cf2291a22ac5b308a92aae2528e70853f02d414f48698d5e21a2553cf9914952a9660d8bc507420ef2551c2c309d12a86118823303212a7e56185e895333f0c7eb486990d2) (ReplayFast.packedGroup 6 0x195447e885b06e6047c3558103133a05040a986d511ea2c72081cacb1822195447e8b150d1a1ec43d783b3006a040a5c5c2d70ed230445978127182e0b4c16285bf161a09c43b48c11120219545bc8c130d62305234fc8cf0d3d29d653a81949107011c4414a3d912213aa46ec8dd1831049e16b82d3181e1da46088b8b147a28e40934b8b982a287c6098ac30e2218a44268bed0d4d0f060538a190cf505f66098923078217820b4c16902f920160b78804970b305c2d686949677305c0518b3a8383065433980430381163636d858c97070e1c4d2484599aa161a1a4c34910892df63c98b7b806a2ada4f2c9e5182d0c862e68320823722dc08d88ae96f305e40bb837896ef306415f853d0aca3052236c6bb12121ae4662846c96eb170c2df85af182e28e42b94b7398261984425831096e330642a886b096df30642a8849296db039401f88d083d7304c0f48c4303d529963a68a6503f9244605580a71222158a455c87b11551746522890a85e70bcc2e84b6b941a1fba4ffc81313fd2da660d81df08952d9e44889a096cb15342cc4b638abe15b46124b61832214cc51f437786960dda2cbc22f0b2d242e5e1890b19b215ea5aec2ed0e0a0b8a429c7c90f8e214a3d6c7ad0cf52d4625e86c08b2f165c2bd4aeb816a2baa5a4c381067a14f2505cc1b096e17b45054b298f0628a258acc110d1a16123fccc1907261fe2536c3550f551c9e0338c10829315340a44359854e0d62290c03718350d66290835883870bd43934173982205cc0f781c2944709b453646f18b7e2d220aec6f102ba30422b8c01f0032251451c8a2308b9049e2b88c1a823b049c08e88b08d17303c37b8ae5086909461288e6f03a207547238e4518de39c2281cb1518210af663c82bc8893112460941bd806a1a2a091c123037913b6276850292cf036c4b34b0789da2ca250fca1f183103d607a8c14936b24045a84903936a306226ec9011205032626e80c895eb15d458343d787ae3052540c567136d27565408c188d4f1bd43534017801e005a264c4c913a927ae4f58c1894fb29f460a428b8516305a518c91f15e920a651888288477132411d880488a7114c60d43138fd60c4a3d3ca510f4d294e5298c1082cb12ec0b247d791a61f5a43cc0dd10f12d6e05287289217242c60d4b57803a00640fe48ad8046007c0fe47338e660bdc45646718baa172403944eb89d619c40e243c98e82283a018c3d300620f225aacc1b178a111a131c1770ab2098a535ca6b18352a8e2a5853c94d70e841d24347868e305a45dc8bb18350af615e8a6a94db29b45514365982a0d9462183d28ae715cc60d4583921e160a5a9c5bf069621125a8c2f70a5d1d9e257819506e20d44277467190061d9a210cc1706a619c21a3c3470841079602f81e4969f0aa413947db98221ebc3ed4b49814a09ca5a3c57f0b860222398c655121e1cc2224c13903d2017c2244b3b88d2109259bc43f0a8d109e4a28a39084d2cd60c8806503d92cce1c38c14866b305421f833518860d92597c1550a7119de110816f0ced2a8e72d8c131822391429b8aa2965b1544254494785da16cc1168946931f037406b80db131d1e9e44087a696571e8c21d8192910b2b2c3c74325983621ac5e28324862722141894b298a062042586c0ab014e0dca56bc0650cf52b4608f875c959b2b7c613483f9472305c1a8883e922f208c15f89b51829212651c891689572b3460b83310e5210a42558848950b0f844b84a5f88ca0d6c3cb4a57857e14f240fca45103d1dfe60b8a390efd26d62b789b48a9f304c2b7854e943f15bc52f484582ee0dda118cc110a9a295a0b0c14d02c22cb210ac231143e08521a1c19106862342394cc17108a108a03bcea11d761ca2038c07700e2108a345c1930f261a2a52fc067136a3042529c54d0cf928d62f689128a0709b43028e65155a3a8c2818ad7037912b627884ac945b21bc2b146e5a0f624dc3729068824715f40914a2994a641c20e1c1c31821288625e84b70b01287604d8824934312bc1b883b4874714cc1d14599983212bc2b3853e895b186c256861917e209722c4cc15079632441b2420d87d61622102c09f0b3107f67378e71041a304429b8c13040a07f240bcc1b10f6205a481cc1105ee05dc0df48bb90f615ea1fdc3fb0bd1210e60d8bc3134120fe4a2846510791e7e198883c8c2308ac3f84601845e1fc22ffcc1105ea1e7a2a7c1f300be04e2274cbc50d8a22ea135c26b150906f613686051cca2ab416184e9145a3a642be81bd146a1842118c6e714420852033c067057e08c438187d3183612dc0338391072608c415f87030fa6306c1038a3d0bda2c32033ca1d1836019c1188a39161511b656986550e59019e0338c0e82f705d428b84e680cf28741188067097a153a01dc0650075019e59487e30ade125c3f3870f143a306c51c82310a7a210c0aa85450a922aac561884d10ee15cc5d685c314722b0c387884d0c02151c5768adf087e28a4481891f0d961e9c56882ed059e17ac16a85ff14be05d441f851900ce232c3eb817b184d019e2ec8067050e0a244b8835b08da1162594ca1d183608c44a74b278b6e0d624dfc035137d2c9635689a696472b7c03e46b58d6a1ce2590c7b900cd1a9e49186a6904b05dc4124b1f93460f841084aab8fd21f9c0d78aaa8bbf))) (q (ReplayFast.packedGroup 6 0x18ba4d2c9391f1124de49b862e933724dc7c442679d9a099a408cecd102109461288ea492e30944753400b84a2002a0e8c1d11d4924560e88ea68c170744005415d82ba182a306c15d0c1914060ae8ea284db09b4280460584da181207bc0f70a0115060aa833d0a81034e4ff8c16819f033c069491192e2305a436c0d71221219e436899a824f049c60d458d90ce1632383cb2718310f2638383c889db2cb460c412389da048a46fcbed11bd23ee3f1891511f623e219dc7e10675087e10f8c1892f3269460c401f803e25e22b8ca450ae1201611188048fb70fdc3ed4a41970630621acc5b706b127364e68c1a87130e245b645d18ba2306a4b3c87f12cd27064e08c1a8edf29043b7434d86b60d322cbc4bd0b2d2a065408c18893b305c3d181af093a064a516c62514592ea63038216945b28b410b4ba790e223fc4724ba581ee181243ecead0a2621f2432c6d1179a26323d7c86501be1f9c3d789668d372fb447e88650e061a6a2c5c58b1821114e2e185af08a52e8e05b84ea8b47061c2d147639832169c3b1444d8afa11325d0cacb0e0616822a1c54d0a8521064208c16973f1e5436f484188ca21025b1c26f056622da3b1cb630ec614fa4e5cc1116a617fc0c8456d939627241aa88208aaf15b42ab4b9b973213aa2f0cc13123a17825ccc0b709c9241611387248bc724142f148f18042006417681e30142088428c479f982e0fdc3cf484d91e221323cec79d18212e3632a811e971707dc6094aeb854a11a4575424b8bda092a5bdc0a713292d6e60a83e307a522964528b2f928a306a16cc7130e060b62297cbed17de14ba2c6c1930f5e1632525cc190bda124a30aca4b1ef618524dec71f08ee2622210cc17091210821a3c9bd068d266e3f5899a84ab24ac3e08254908b019c6094343832201041a1476f91021dba2c5c8450b1507be26185ed03dd2c9e29986c08d93306c19c8cf70d912c762e185ad064a2c561918c1a83df08b40f74395814e0e523c6c78d0e692b9e12e85f104c10cee3e0833a95373f8c54d8fe483df0fdc0f749eb8a9a27aa571cf7b182a18bc3188a79126d2b462a6817704e202ac3994aab845608a41b68a978322154401e88d094db0f8c5424a65806e0e9251dc99f0d2528de6098e5b0a6e23d2516c0770c0d06060c08c1287672b441d94a2385d60b6a4f5c4b714d90e1615f885884ef2b2c1c24087982205c4043827692f30064010806e92e30cc45ad819492d3288c306490b949e2842317c62f1ef63e1a472cacb0e062fb41cd838511c90b0e13682c281ff0afc07f48f59cca2ab2475cc17035a20f23dcc5bf0f711a6e48e869a869b008c00e834c887b0eac21e48e98fc626dc60840d381a625c4593410d98361734258810c8f4b0e1c3d2487d9d723b3a3ddc7bb12d1051660d83f7028921be5f688588e931a344a7471190c22992352c6ab0f4d126e24d8c188d4711ac60b41038756040a2b8c0b50ae1126e2b7838713d50d36198834d152d07ce24d8c2483df173443e4181830207bc0f541ed80be07cc0f64087810e022c0e2410391fe040a34bc0a504f519f60aa8112838f008c00f8c1102e219cc0e34679982a3dec4c386308c53236c2cd45a1956e33cc55a458595962dea2adc4bd10850b162ad8c0e805700ac16284b71831140e0bb8802858b0b1443d8c1a883305d44bc4049982205dc02443578f922482023cc110ab2011a16bcbed07922272023c04718210b4e60b83310e510b16388802b1832303c1ab84b718362fb464f82d3058a2b2c1cd82d70d4e30440bb81bf004e168429942d78e220b5c0158c19096e12e425d836d181e306c5f68acb073630541ab8c9f058a304c2b78497057e154442c8ab7070a305c20c8c1b17da12f447f891f064a1a8c4538c11069e05dc281441992aa3044480868d0b0a10622d0c19b00b6284447f82708b0b1d2412645038cae06fa1e4c8ff17da29443558a2d0792151a1abcc19096e306c5f68b74808f19f433c8331008e1a5a09bcad306ad00ae0158c1482071acc507402b85ae0b4c0158bed0c5100ae08182bf05ae1c4401585030056040c15f82d705a61c443528acb070a0e6c09b4503982e2b0c55a8a37147604de34688ea8057303c28182d705a61c4460c85a1182e1a9401585a1182e040c60c839105a60b141b688390e2204dc16b86c0826f304447e8ae6805700ac438899b0e92217c3608c1080570b4c16b8103072200ac38882c50b7e16141c382bf026d16160c8805b12aa2654608811302f2195448081550b0920e60538a188b43040c15f82d705a61c443e986288a07040c15f87111072040c15f82d705a61c445f688f511d2306c2d08c1902261b042d68387072205546088c1700ce2b0c0c6850318260db4607819d0f4606ba41ccacb156d1a965718c1a826f2b2c08986c102aa26c46088b15120219541b9811f139202ac0b786a5132a065c60b813711ea2aaa3edc5ad06411e962a587a4889307e42244081811a02040f5475f982607cc0f2414190f620e2093c3231215040e5c582d711ba1da46088b2f1832049c60b82d30e22303c0818bed18360fdc225410382061f8c60986b11829040e5658769182219540a088fd0b0a1f6c08186ab111606f43af8b7c82072b2c3b48c110caa23f439c8773020621bc60a86a70d62304a58acacb1822) (q (ReplayFast.packedGroup 6 0x2c2c561884d16ea0b54163854d02ee209402b854f1006221c0218c0f12461f8c0e4870f0bd209341098547100e0c44189875510da00d202bc1ff0bda00e460b831b0be22c2c60d8ac3109a2dd454882d50ae6179c2f581e306b629b402b85310a6a20dc3878c0e80e730440338c130fc62b0c4268c0f0e1e151c47d8adf15da309c5ac87c702f9015e0bb854d00e501360ff85f10bda306c01c8c1706362c2c561884d16ea15cc16a82c70bce17ac3818385009a1c0c05586ad04e221dc0bc817706262114608404d86e6015c608821909ba15340bb8a91009a078c1ad8a6d103a14c4039c2490cdd015e4d388bf0f3900e660781ff0bda306c43d80570ade304c0ff85310a560cf401c870f0bda306c16a82c70be200ac039819d0182306c2b78c1300e6004c0ce833d0e1e1fcc608816d147e06fc3e4812913560b5c025870f0a8e23fc44e8acb0da61aac05e40c1943220e40b780ab161a06fc252889d1596195c2a384b30bf102f63a0873880e7081433d405780721c3c0ff85ed18360b5416782c70be200ac03980bd166e03040698c1b02621c3c2a38aed15be2b2c411839b0a0e1c5409785c10ae615340aa8c110d4e19546098057030a1a0c59081e902f22ecc5d7807d0b1504c60ce870f05ae208c50c812f161a1c5a069c67b0f5a0fe42fe80ab10460dcc38b812e8183081429940bd817a081429940bd924e08141d181911356304c3d18c11141228ec609407383fe17b460d803905aa179c2f585f100560d6c38789270b7e08141d181910a66304c0b78073057e26744cf812f075226ac2a68545103a304415787f3161a09ca039c6931356208a01cc70f03fe17b460d82d5058e179c2f585f100560e4c01480390b7e1064037835b06a2030403980bd0c42212449e81b301a60f8c1578b0d1522304205ec56f182607fc298833d007216fc16a802b072600a4163841900de0304039835106b61c3c2f68c1b0be22b2c2528b37109a162435380bd09de3042039c0050726066438781ff058e01940128c1309ba2b2c0398131023e2e3432b879c82630cf42958bcb11c206fa039c35b0e1e07fc2f68c1b0bce17ac2f88acb07360ea450886a714a2304459b881d00e62a42060c1ff05aa00e4015839300520b1c2df841900de0d441ad80050e1e17b460d85e70bd617c41ca883f0bfe029c28c82a101820d6c1c9870f0ade019c03288410c4224f2060cb370182304c3f189230e1e0cf42ae879b0c7619544808ac30261030640e807396b60aba01cc1ff0be217b460d88710072066438780730d961b4a039cc1b10e20e9201cc1ff0bda306c43886c9072606643878927059e0b1c2f385eb0be200ac4528a51149e00dc1918039033229441918037001e00340158073149e2944438870f11fe2842039cc130ade019454b81d706ae304201cc8ff1422304c2b7806511a211240eb81390cae1f244908c110a9a06ac1a781b301561dc406080730b9216d42b8842306a200e20ffc02b0bc2089c1178235046e08e4160855118361b245f68c170cf606640148c0f05ca248c4bf8c110a9a2d4442184970d8207fc433803683ff25fc491870f17da00ac0ff8b370cba30443c8803d13c60f0c1dc881509ae136c4ee8331016a191232ec86705ad0b961138237046a1544609856f092d089e2f0802b044e0b941c9865d002612ec33b8c13181e25fc3838c1085cb1784113802b05ca197400984bb0cee304c34d87071821197611388710cba1b2460b82050cf50b962f0822700560b942f0822710e22fb438186b5123a1a72172cbed182217fc34782e51826303c11f83c910ce00d45d3465d896e173c32e45e18056178460b8727044e2fb42f08c1714722b1c110802b181e21343538b7518222a4414082e48e4f304c347872685cb0bac17245e18e06089c5f682210056249c10285e1057e0e4c2a883a3033a2b2c1cd82771826064c51d8c0e8bc3089c5f686b507e2303c4b985e116a230443538acb094a21322f0c6b507e2089c4b984a5148e089c5f68816894b293c52886910056088410285bf0e062fb45658a3b13560ea401b86a714221f0c60882190bfe0bdc2f08ad1003e1dcc25249738ade125a35acc130ade125a102c0bb07f20812124c5c30c0625cc1da4131849204c41d586b497ab00d43ab819297a7053c0a585b897a3113453b4bcd8caa1e8c5e44bcb9826248c3f18130979300d409b819293531bdc56589a897832b2c5034afd8c0e1c6a551c3930951291e11c824a8fa312bc2b283871545158654987a10a010d063e8802f0681089e60d822713990b162b082c515f913764808c110a9a13724b0c4bd120509b61368aad148e258416144498892304a5dfc61303fa2a3a5decae113c220445ddc4d517152ee66078dd10fbe13d2232caad0f6603da224c46908ca11225d0ca8f0f6618325adcc1506b62d6a3f6c035174104a660987ed0251115660d85cd08a92ede15783eb03c52a163038ae2855f2a141574ba985862a3a5c5cead151d2e0e32a8acb13912db675a895694bb297460b40f781ee2ab4523896115f52cb65d28e65148e28dc7238afa863f30447228537063d2c9e2808a931c8e14dc5c58e44945b21f430346238c4628b2578c60b122a189443e8ba884cb2e941324a499f3e29224ffcf9f15e118ce7cf863292733e74578462f9272) (ReplayFast.packedGroup 6 0x1eae48d8931184d178611c89ba8487090c2cf433995161b8a0c6c0470f5628bc6078ae5182a063419c8c190f5630540338c11008e303c5728a2f031a178219cc339097a287a349c4450d251ece5f886c08f57303c3d58047148a2fb457c47af842a1baa331c4fd0cc51eb631b8a430d111eae60c8c150ade306c25b8c170bda1fe424b839107ee2da23d2c7b311e90d8e1c883628f0b3f5c37280c484cb03dc3d982648ceb192c33a46938dc61a4a048c8d901211046208840d13ad1d2e2fb825c86ff0dfc3a1c64b0c8a0efc82e46c9901a13c4828875a8c73414431c46938c82236427e8a010cc7098483d86628d13111446c8641140219d627e907b04ba198e27885f68c87198c83c4295852a190a32dc29520d5191642b86428c73215c83546279fba3fca312cfdb0c71187e7ed8ff28c17182c313400b8016189a30dc60b0c491866005862489fb42e427e460fa172186a2fbd0b90c3116ee85d84fc8ac742ec30c45578156158a0f8cbed183503460f88c1a819f03440674317862e155a2d1c0f70c3d10a625b84288acf29b45db455f895e1e92054c8a50151040e2f3810283d307a46074225872600a2102c225040914063e88c1882bb122c0ae44b5896a201226ec0df12cd12b63228c14891709b4280444f812e0642132c2651559103e2218636877312f424942f382aa14f2162cead0a262db2057cb290f0a1372023c0af183212bc1628047182e2ed405784bd147220d2023c2c5008e1ebc0578c19096e23f425e8bed102e294452788190d1a22ac60740479822011c17882c510e20bcc3648bed183202bc25e8325178a170c51584b9108200ac64f81730c1e1d0c198883d09b6278c2998705012d011e608840f089e0bcc1628bed081e0d4c3818871015e12f45e28a2b064a170c36482c7008e0ee432b8674889f126c60a440f9832304438182c517da21c405784bd05e6205c607891f2092144c3648fbb217207dc723846b1eca103c01c8c14881f1a2456582c517da21c45278a5111fe284472e908520ba3f3c756876512d607546de826d122a0b0c54984ff1ff23dec25642f3815e12dc60c42c5983202bc25b8c1a838315142af853e820715242dd848b05e502be0578c1900723052057c7030f5602bc3d78103133e00d401b8a4d181d040e47e88710d2617da057cc19182202bc2a6844f0a7d02be60a8c19182215343d58871178a303c227812f123e1d9416a80af02e61eb460b82f10c1e0cc45f6870300562b2c48b89a904ee0fec21f8103182e249c60880970e962a5c08a823082070704002835b107e0eac3748b1d0cb60b12057cc11015e1b0460a40af8f56306460887030f5a305c16382cf05aa294c08185670b462a04607891f057e2f1447f8bed10e22b2c4d4888511ca0fec60a86e90ebe154400280af0be9040e60c87ab0bda42e472381d51b7a09b448a887d11fe2fb47fc8c110e0607dc3d68c1708d63eec2898ead10e241247e7905d210a040c60887ad04c6305a081cf65181e2b2c48b891f0792040c518839b128a30547bd840f0d22397425647f3923a23923e7c1df0fb51eb63d588710d9230643d585ed13ce1c0c43747ab9416306232ec7450cb91e7636f84e88bab154429e444f8ade3052104c209089d02f605e86128aaf17542ab46b58e9a218435a479195be2b0455b41038dea03b4081466b9f9e19aa3c5c36720b91e0e1b88af4881f1b942074771918a22da207c0f312d62b3c374840f08d22f3c427466b8cd6015c7ed472d9f9e18e431a8fdb08d63ee4310405780ae27fa23dcfe31fca1b4c372847a8e4f02d4234845c84133e0c55382088e2f3b0c4678ec08e2b008c01081848dcb039c074896a81e703bc079896a8da7006400d81848d6b26040fe44f79eca2bcc27b89fe835706ac22746a7830a29da350c8d70b350a6614c829d03ad0f965538615140a0f94388839c8d3b2fb401b8ab4835f06bc5ea44ad8016189c3168631088618d42228dbd0e3a0b0c23f8a930c823ad425689570dc91a6e03687c91062079a349cacb17da09dc1cd86a08d1f2b84252450b8c2a3f0a232ce6508c9040e077810287e71b7c1f945058a1614140eb44fb89f60dd21f9c3f3032d1a0e55389fe8cdf0554089465d830a2a9a322cb03096518867b680728c3f1b8428045db967a176a2feca9315c101ce4d280728bf3306c3fe8b0a8bef247c60745e1983212dc48145dd93c22b6a2e0c903182916d60158ed68ac317fc0c844f59cb6304c06084f50ac1162e51c8baa83d3396c6098dd11b7a1f7c27a81e88a07257c40f44ef9ff2236226ec78308fe1e2c51444b395ee1f3c52444a589aa2782214c4bd10850f0e2888fcf1fad02264cc8088877310a441e842301562b6447f872e8753004c007870682e730442a6817286e721f474c807686af3db44cd434f88b2326422f43138dee1232188c72d02322262172c1550b310b5e7b784f68583291c60b42af861e0c82124c54d0f55089e1fc89de84270afc55b41ff9822153440141e9981e37442fb856083573f3c30f4185930e30520bec0570c6504c61368a371c8d04a629b8afb151d034e15185dc8183396c59640bd8e222a3a039ca4900af3dec7c1404d98220bac281403983fe17b401c8c17063617c460d8ac3109a15cc5d88bad00e601340ff85f10bda306c01c8c170636))))) (q (q (q (ReplayFast.packedGroup 6 0x96e0138c0f182e00243b78a13158e1bdc343821d857e304c49587c7178628cc4c7821d133a00d45b983a10f6a0c540cb421d8db60fc40a18828835f2b4c343865520e241cc23f8b4110961dd433085f304b61cc42cf8907126a07820a0c9bd04390426370844c81ff1bf419140fda09236f41618ae10d5a290c3d6865d20e241cc32c8b45168614a422080cd17a102766de82528013009c60b8c19182a304c5638bc50f8e303c495876f0dee1a1c00484b713ea014432a87a30646044c0aa8bcd08a6128c07f814080a30e1c08440099f7236f43028e9903a204c460a8c17004e014476b862300ee181c6078ae308862b1c37b86871ef61dbc7fc908520ba304c29b90491d42396c0048f650caa1e8c19180fd0fc2114c0d787fb0fea39142f9843d058611fc0d08bbd013903f66de8e991f72009c60b80511dae42147fc8c0f182624ac7bd8ac70dee1a1c30281d10262188c03b860715c6110c3b787a306461f1c5e28a391f9e417429b90491d42396c5b980fd08fe0fc45ac8b5f040e2f841e386350d121b8c2568bbd0d4500260138c0f182e2b1c37b86870ede304c49587c7178a28e460a8c19070e152c336859507e2256c00482bb070203f433086db032e050c59f813d167217a455d849917c22b32229c6550fca184213cc6fd1649050632a8c1312561f1c5638b7301fa15045e684a3032e052c4f689c4821312dc2a5853880a3237c609402798323054608815f181e3064608854d02ee305c60a8c1312562f143e3810914660bac5a88219037e05045098ac70dee009c15f80510d81057e25786c082831f1c5e2887b0282114c43282a91521042660c8c110a9a05dc17581090b5e058c25b8249045a22445d141099f9e3ee46de86051d3207440988077182a306460b8c110a9a2d4410c817705d606fc60786f7021228e45e2887b17da081c1de84b70a71042676b86070c46304c75087df1ba2396c72382c302be18bc22180271d5a1a3c0848f6f00e618944d28ac70f8e2f1449590850d8201441c38af31ff219d2028cc110a9a05dc0df86571286304c1f885950b8a2cc409d805110a201540cb84d90a3e08bc09a873f15a1009e17581770442121c12f8027050209e402d87068277304c42a813a8d933dec38d45d390fe0952217c42f0ba5094e74c8a770e2a1b4c53482528d5b2bdc25987150da629a44f046859cb61a14609468f9b7a1a3a28ac637101a111428a42538dc2094a351cdbd177119fe2df867e88eb3a643a284750d5a2efa278c5b102fa0f7c3e64467a092417446c8a0105fe192c27e825d0bee13c43ad905108ce1a8c40646ad8e2e24fc4194675a0ba3f3c82486748d271c540798a828d1f303c6e887df12d1099e4ab8bbb04cd1a166088e450a6e2ea233ac66b1f863f5c23345e19f9e19ac31286888213178408446638d5a24a228ad0510a29119e22288d91402192c34484fd20e241cc12e8529168a17dc41986c8878f1bdc1e389fd08cd197646c90490c6e2034142837e8cb741c44c484d7054a1bc2237cc1108de098a215cc11099a10aa084ce5b0212304a308c7e11791178e4ab847712ae099c38f8959151d09fe23b827e8213169408486128bc31c7c30945d985d616fc2a6808705d605dc02688910ecd145632d82950cc5057e0af85150d1e1e840ae45a7888218322c5c773141d145e7b690491f9e1cb4335846b1fae111446c880d06fd01be03780c48a2b12940af44cd8b7e30442a6817716a60bac4aa804d037e009c29989ef0e0a139428a889110750dfe82490510cb61d6c27885f706fe2b9a237cc110a9616fc30e89550a6501be11083e90da623340374459935e2de2215c22114450e2623587ac82bf3ab475a89e102be2ef2098c60502610cde60d8a451385090639d80b283bf3e3c7c886e501e618f451387ab0dd10766516871a81673f3c23580b283072ed44358bc50b1505861a8863a82b711444a841078bee2b9a082c6ef032d04067b6872d0cd61a22059c6350d25027638d8fcf09663db43968f83088a19d450088d90dc619743354017802e30444fa8c14808b060c28b850e802f06343e88c0f1dae306484285ed0bc23ab4289860b07123d941db8c150ade005c4348ac3043e12dc0e084971c8a3fe43fc811313ce0e440aa854903be218c11f830d05fa374450d80f7122a21f43038937008a2f144358a39176a1d940d488950d0a17a44b58be71ef61c6c2d8809d1586258c3768757139e09043e7833702c102763748b1700061c6437d8101042a04140838a252092257c3f785d9116e178c72e84510da21f243e281e114522bec7e78985034e2a4c31a843f111e11147b68f83154e19ac46c8645013a0fdc2d681ad0f36029c215409d9f723f0c7eb880d20a2196c3ad830120ee419482e85cd06ce25f422c846f06e101165058c18802f063460c85ed045a005c26584cd06da0bb416d4017831a30642f6822d10c6305460c85ed02260bf41868c1707ee07042d681030b4e18443b1879b035a2cec24a84e1084a02745b880170b3a2e1405981d9039601140ad4763982e0fdc60c85ed038216b408188ea8c23306425b87628713063460c85ed182a0e241c386b106d6038c308423d8e1208f2402c39311a10c565728a2f06291d1e3a381bc83cb07e40f283308ffb17b424947d1974a37423d2c7a504d9) (q (ReplayFast.packedGroup 6 0x41748248c150c0a074403b813511be1e8c36d833d1dae0c8c1d08b730cca188c3038aa502363d945718fbb08fe1c6c06940df982208640bb854d05d60ed4272804d011a0d440ca80b7014a08bc5b5826e81a7110c35680b2813b3d947b689a51ff217c42f6905d20922bcc27b851701663f1420386e509e5007e06f887f074900266de86051d3207440988c13182a3064004801f181e01440a2809d00723b5c31180770c0e14047b289371d4214dc72d84af0d8239141618bbd1eda26940be9085096a08843ef85650b7e3fe47bd8dd101fa2bcc0698c151832002400f8c0f159605142b28a45140e0afc24b40d3948e175c0a08517013e0fe47e280d30e4e1a9a04ec01f182a140474c8dbd02623a846098c190012014429b88df1dae396c3518bbd1eca3db475684af0d8239142d28af30c0a074403b86070c4618bc4d2817d210a374460785651ef602747e284971ff23db44d282bf07260e444d48ae50f9e145a07ecc130a6e237c13c4051895e15942df8c110bb225542a182290aa1007e60c8a0b001216fc60c8c151826007c5e287c7181e24ac02884bd097604ec60c8051097612dc0048c151826007c60784a701fa3dec3ef8acb1ff241742df90491b7a181474c81d1026201dc72d853711be195409a8ed7210a0cf4311860715c605041158955013e374472283d902463dbc3e58b0302fa015c2f0907120e6135c5a28b43132a0bdc21e413b982213344aa8a6f0aa208641f88055827601520a0c551092d01460048c13003e303c25380fd08d63f3c7bd87df1d3236f40988ea11d5a3ad47fc905d1832412460a860503a201dc72d82490a6e237c76b90850d82188c3038e450d0a2b8c4088b0309e218d4222814120923fe4609801f181e129c07e8fcf182a36f43028e9903a204c403b8c190012092446f8ed70c0e188c5718ea11d5a3ad4360868510223dec58184f108d618d42228e45210a14dc49586f70fbe1f1c5e2905d1cb6087408d80511eca3db47c180f50cd62364500864b1ba2169404e81ab20a21d6c832830120ee190c23f898905be1b9413f41419ba216947b787cb00ae19ac2f088d906fe05040d541359826129c3d183230caa24ac37b8acb0f8e2f1459882bb07020e24330887f006a26a43aa8397026a096a1c4cc1312561f1c1c0866100a9087643f8b9d172e142207ecacb148a174c01a8a06803f3fe482e80090b7e30648248c151d3236f40988ea10c0a074403b861b1cb6304c110842b0a6e303c3ef86f7003e12f425b86a315c2099c0d7828f0c5e00e48428f7b160613c41c4848d17ce2f846e882791ede1f2c02b80fd148a2f0432a8acb0dee3f0c7dd89430ede08721c4cc151d3236f430281d1026201dc6098c19001210ac29b8ea11cb6007c3518ae104ce186c14781af0c5e303c7bd8b0309e200e48428acb096e1bdc3ef82211ff241742df90491f9e11ac31a8dd104f23dbc3e580570cd61784233865b1fae1a1c37c42799dae088472d8dbd07b23914548828104bd06be29b8bbd11be3b5a07ec3890cb602bc363868a803f303c6098c1518320024215853720ba3a646de81311d4218140e880771cb600e43608ed71ef63914311860705862b8c5de8b0309e210d45228bc1057e09e400485bf04420bdc20c801f030a36f43028e9903a204c403b8ed70c0e3a8460985371cb630543608e4505862ef458190850dee1f7c7fc905d18324124523846b11ba3d947b68f83154e015c6e8844d14ee3f141c480fd035e3eea13ccc0f1ef63a646de81311d42304c60a8c19001210ac29b80391dae396c3608e4505862ef432a905d0f4618140e880770c0e188c5718b0309e210d45228bc108b23d947b68f83044216fc565837d0156034c37b848d17ce2f8442d80af0ef62e348428ff92092291c5758185154e015c1c48fc31f7609e4191821c88b3116437944359ef62c0c3608e45210a10ac32a8acb0dee08847fc85bf1f9e291c2358635086a0bdc00f8419030a12647b2838711b9126658190491eda3e0c55381010a2e26247e189431f7510d62358dbd0caa2b2c37b87df1ff216fc824871d10b62e341be877b08fe02ac575868901a6061437189390f960f646e84205840a19ea07fc70101fd10ae01c842a84b70eac0cb81210e6909263608c1082c71b1c21a40099832002450540b7982205dc51e4027896e30441248163016e15340bb85af045a0bac51e4009982e306460a8c13004e002412d85af181e08b42af876f095e1594190840516de044c0ce8155179904260848af2862b08940ca425b983200242578c150aca305c51c8ac7181e096c50382bf0925096e60b8c0f0ede306400484af004e3054609824f04b619f4229425b9d3236f40988ea1004e304c46f8ed70a6e396c60a8c19182e0024607815f1c8a0b0c5de824f1eca3db47bd8f830c0a074403b8607134a42147dc86210caa3f3c311862f08862b1c37b86870ede24ac7fc825b1d3236f40988ea1004e304c46f8ed70a6e396c60a8c19182e0024607815f1c8a0b0c5de824f1eca3db4842860503a201dc3038fb90c423f3c311862f08861bdc3ef8a391ff212bc2b28b4b169a25d41038be7078e1b8c32e8fd71f862bcc2268dd084b72f34251896b154e3f0c3358fd70cba2dcc0dc4009982e00245198c0f04b62c3c58887d9158e2b945c886631309) (ReplayFast.packedGroup 6 0x8141aa80a5012106ae0d580b30d5a05746e841ab8dee41c4839821f16862d141d58730823f04040108313181d04265728a45137d008601081019416306207acf7b10221d3c07a40b7983215bc24b8cf5057e2f02010c90d17da00841158229182a002402dcc190ade0502010c00900420bac0bb8dbd0c0a3a6407e8f651dae0edc60787df20ba3dec60a904903a23fe45f78cf517c22f9c31f852f05c20ba460c9085026a25e436083a91d5a0c346e882bf0aa209945e0805b1d4201dc7e78a1504e23ad43038c171f7216f42698ae30e36110c35690710c4a02dc344860d0dc6391c1e381a51435018e7eb86d3018900867228dbd1d32303c3ef8009182a30446e8815d1ef63d9476b860503a209b403b86070e3603f41db8ae30caa41748248ff915961bdc5f78cf517c22f9c60c90850ade125c15f8391072626a45e0843f15be018c6078c15001230642b78bef092e0afc4d48adf19ea2f041c9908517ce2f8437b8acb1ff230446e88f7b1eca3b5c6de86051d320744722826d00ee181c38d80fd076e2b8c32a87df20ba41242d78b97172612dc089815513622e0c4e3835503763ab410281450c1a13c47b6872d0c2611143e580910cd600840cf88d90e22280432580a50ede042483d830120ee419482881ab14ee094c4b58e5d0f6a2f32031c21f016e183475684d5074614bc18b89b513c20bbc173811f09e23db40808f83154e3e3c1f68acf076223240318760816f3dec38d8c15102213c47b680b70201087e05789fb1451029660b83f7014a11a42114091843e190404841bb8b5e19dc0dd40919ef63d947b68f832092184c07a821d0cd6024210fc9891452241c5c6421d9f9e3d947bd8c150356276c53b8687159d08167608ec30a1a1d4446a81e0837f3a6407b8ea1051a05745de89e100ea268a0d7cc19070e04ea0a2c0f71d4236f475a89e110221c5c2d3413b983215bc25b87fc826b30642f6821e8247170c2df89931015042623f85f3120e243c51440fd83a2186a06fc33911b102260bb8b668013002460c40699eda1b8c7c188d9154e2a6428a402588e60d62004c025001217b42f884af18362b2c60786f700d200242f68c1b0be2303c37b8acb0736304c3d180891472015a044cc13181e00243d186550a6e17b460d85f10dee12347e78f7b0fbe2b2c7fc8025182a3a646de81311d4218140e880770c36396c60b8fbb08d6035c7228089058600e40d78ae104ce3b5c6e88b0309660a3c571857d09e2031a044cfbb1b7a181474c81d1026200242f68c1b1826237c76b8623181e01dc3038ae308863a847568eb50be21bdc2468c1708d630540128fcf1ef63fe43428811160612cc0634069982205dc2a682eb16ee01342f489a910b2251460b85bf029202242fa80a500d1035e2df84af0aca153433f89d112aa2ddc1aa85e9138e26ac1c98344818f1b8c7bd90850a0219747b28fd71eda3f0c05bcf8301e902764aa8550804b00240128c1b0bda3062012cc19001217c40128c170636034c2f68ad3181e17a44ce80578ede29aa012cc190012179c2f585bf182a031c02b852d0a6a14c425d802500ae00246078dbd0c0a3a640e8813100ee305406385f10dee123401c8ed70c0e188c5718acb07363dec11090851ff217b47508e5b182614dc32a87a30d4606bc5708b0309e212f437b905d2092305460987c7178a0e844958447154a1f843da8fbb16e61ab4059907120e6196c5a1825b09d1009660884cd02ee0bac5488205037e159c01281b280af031c11085bf00ae30440bb854d05d613941a880b680af304c60780090f4614dc6de86051d3207440988077182a031c2f886f7091a00e476b86070c462b8c565839b1ef61f7c8428ff90bda41748248ea11cb61f1c1d0892b1ba21a8c0d78b0309e202741c3854b04c61bcc5a48e4502f21984226832f1ede1f2c02b409d982a00246078dbd0c0a3a640e8813100ee031c2f886f7091a00e476b86070c462b8c6098ea11cb616fc1108acb07361e8c06f86a3035e3dec58184f11ba2195429b87df210a3fe404e8f651eda36f43028e9903a204c403b86071606304c49583a1178a1f1c29b80090bda41748248c151cb60cf429583810cc203f40bc8177065e391406b805681fb16fc27280fd05ee0df424f80ab169e263204ec09d1c8a25542a685d4813b3dec7b28f6d1f062c0c7fc85ed1d3236f42be844d01ea027428b86d3101d015e0c9805706de11fc05940fd932a25042068413050e0a2422e40df874206740b7896f032600dc14186cb0aae09ca06bcf651eda0422069c0db01ae1c0428440c7a10a00245658ff90bce17c42f585ed0b7e41748248c151d3236f40988ea10c0a074403b861b1cb6304c7568bc51d6a303c3ef86f71ef612341cd80d3097a14b429a8531083a28e47dd80c700122f1456585ed0be21bdc1cd841d14723eec2468f7b182624ac2538e991b7a04c475087c71ff24174824860503a201dc72d853711be1e8c36d8ed707422dcc3118607023611fc5718443016612b45de86a2818f3044723846f043201340bb895505d60b0c7b28533037e178c31689370e36009422181b3018e2c7c6e8868f14ce12cc04e80b315ba1822069cc13181e24ac00485f10bda16fc06f8acb0dee0e6c2468f7b182624ac2538e991b7a04c47508ead1d6a2f143e390851ff2))) (q (ReplayFast.packedGroup 6 0x305460c80690042306425785bf001210e400e8ad3182a24343fc805b00a20b944f3822b0caa303c4e389a90dee0d54530817b134e089c2fa82f700ba18fa034c0d3181e1bdc1cd8b37040e07bc12380650cf6066c535403381a21e0a00ec021003a00240198c150aea30641c38a7c803b008400e810d182d0076565801d0e062fb41cd8033182e008460a80091832303c2df84390056089433d819b12aa1d24608401d8066007400c8009183202240048021182e00cc60786f7182a02440348c19095e30541b384391596017c2df8575121a33d43fc805b00a2279c55d8227013e1954172843f104e15b2034cc1903de421423583671f9e1f7c7dd86d31ef636f43028e9901fa3d9476b83b70c62110c5658ff9077e41240e88655014a047c21f89f71ba2035c132805700ee181c034411f8bce17ac0f7846b182a0d9c3698f7b0c0a3a6407e83b70c62110c21c805f003a16fc2ba83bf03a2091c1e5855107ce08444aa8e451ba209b40ae81bf00ee255c03440a5983212bc5658c1500be15d420489e705ca084c5c1843f104d02266088673043100ce60a80330a020082019cc170112002460a8021183612c460c803318fa115204ec3670b9a143a034c4ad00d102260048c0f0042305c04e85bf183202945b282eb05aa0222052cc170012305460c8bed1822047c052409d982e00840868fbb1b7a181474c80fd1eca3b5c1db81d10012303c3ef8dd104ca01dc3038ae308863dec38d8ea1004230547fc80911f9e048c23b80d11d5a3ad435689e1182e11ac21c85bf1f76305474c8c19095e07bc063860d1c8a02744814123982a00840048c0f01223f3c7fc8fbb1b7a181474c80fd1eca3b5c1db81d10fbe374413280770c0e2b8c2218c1708d6181474c81d104ca01dc30385bf1f763dec60a8c19095e07bc4d087831c8a015c756860d095a031a068c5d704420c0c0c582a5053d01be1b8835d032900ce26484b10ff212c4068830906c5008660c8009182a00840378c1b028a303c0d78849087e1bdc42c82bf0ade0f5c51c814b12c224cc0bb82eb0ab2220c01981c7032a048c44841af8012052c0108c170b7e098c4aa82eb0ab205dc60a8c1909360e1c2b78349097614cc1a1806500820b440d98949039106ae37b89fd184d015e74c8e4504da3a84608815d051a015a0a5cc11006719540378c1b001230540108145181e1bdc565839b178a30641c3854b0ade165453e853d0bd6179c25e84bb097210dc0918a39128a06ac0a5870505a2019401983a7036506ae60b817509ae0d34488414b982e0d4c0048c15070e15bc53e854b09c625dc04783050e5206cc04f8ad6828b243452040918dee123448680b680df305401081af0011015e4f084771d322ef44f0871f0d6900860108c1b012217b460c4021812230642f6806f15a6008460786f714720e6c0698056810f3db47e180cd155d01be6078145159601bc60b8091182a30640438009182a303c0a28c170122008408f40878a9a1bd40bb85bf05aa0bac01c8603142a02ac43d891f178a1a7c0434145982e01bc2df895502ee024460a8009183215bc1bb85eb0bce05140b28a91074615442b385ca828b30540378135210a306460b8c0f00420c4c2358fcf1ff236f43028e9901fa3d9476b83b705d605dc7dd905d1ef641240e88ead03562f1460b85bf00de05dc60c8377182a00242b78135181e1bdc0108acb0736255417580910caa051411782d104520b243828551033201944b088d110a606cc5aa81b707aa24ac19787b50236201c404843d0666053c0a58417085d06ae72381ff04da3a8403b8eb50c0e2b8c38d84430d5a02cc3718407152a197437284770bba3f5a0a2c6550dee2b2c1cd85bf142a2b4405587a706fa1fdc40384dd0e8e1612037cc1100de303c60b809100423054004811f98321bd416a82c7059e00e45658b0d073628645e2874903361edc33d80f580ca214a037cc1708d63eec7b28dbd0c0a3a6407e81d11c8a09b403b862d1dae181c57184431ef61c6c2df80910042303c3ef905d182a412460c90850bda17ac7fc83131f9e03d475684d51ba2057435689e101661b8c7b6907120e60f3432e8f830a4a149c294806f1fad03d67e78c0f1f763d946de86051d3203f40e88e4504da01dc3168ed70c0e2b8c2218f7b0e363a843ef8c151d6a1ab4371865d1fae3f0c07a860d1ba102460488c15001208a4115805a812302444e68c188123024460c40879122021c4018a750e650246004811f181e024437a8c15035600240a28c14835725e415f886e828b305c4bc83a90aa2027c1758a14823f047c60c80911822303c0108009014a305208fc9cd1831029637a8acb073615bc24b82bf04ee1d22048c11f0042303c60a8009183204042b784970dee0afc1c987d3182e16fc04889550e0d02460108c0f0012305437b8101183215bc24b82bf0fa63eec60b8acb04262bb43c88ff9210a36f43028e9901fa3d9476b83b70fbe41747bd904903a23044722826d00ee181c571871b088606ac8248009182a3fe47e78021181e1bdc0808c190ade125c15f87d3182e11ac7dd8dbd0c0a3a6407e8f651dae0edc0e88e4504da01dc3038ae3088618d42228f7b0e36304432a85bf1596084c57687910a0e42143ef905d096e2e1c523853f1d5a37440aa89b10c1a27244e38583028a) (q (ReplayFast.packedGroup 6 0x153c18181f704ca15bc35184070302245454983310c3613fc1db8607126e04647dd8443025612f44b08a09025e084c2a883fb087e02ec22e89f107760a62095d0850e36153460d886b178a1e2482481370bce17ac0958c1b10d625941988367095e116c5a3412ba0ba02cc57b8f8f030a159c09541378606097a095c17705d61a5a08ccacb18360e6c51c83850faa258453d40b19596306c60b86b914722ed43ea8a590ae5027e0048c1b026e0574095846b02fa2f9c67a8acb1822242432a8073035221ac7e78bc5087600d47fc815f1ba6027c1918325176a3eec058409f92121954565809f00e61c0442f8abb0232059c5a586e7099e1c8444c40b195963044484865500e6306c21d803510d6421476b8dbd0c0a0c7c48a887d0c0e30640d48e450a263ab4191819306521e540c781b1111e122c22081af016106c676b8f651b7a181430583b7126e110c7b686210dc619747eb8fc3154e3e0c7bd41af96721eea0c7c7c70dca2a3448c895282bf2b2c484865500e610ec01a886b0dee0eb44d4874110bd04ae5658c1112121954039886b182e1dfc35c8bb512c6257c32488010db61634095824502bd05f6004813702ba306c5658c1112121954039886b087605ec3d18c0e82f7299460d415f87fa0fca0aecc15183204dc0048c0f02a7306c4358bc502763eec60b87c7210a2b2c76b8dbd0dee221449583ad13721fbc4a9847f1186054c22886f70a9a2b2c1b384af0aca0524360812f135224342f385eb07f610fc3a085f508ae117c42f878d041e13e42e384630cae08344ec8c2482a741747bd8153121a33d45f08be716a216042e28897111a2d6456441539eca3ab430285130c160edc60d8bc5137204344b5863108863fe4253904907362cac723826d016624540ec8af6826f30540048137029739746de8e4518223b5c7b28ead0c0a144c30583b718261e9448a887d0c0e24dc6078dd10fbe11b42d18c171f76223c2218f6d134a30648428ff91ef63e0c1f28fc30a2d04ee60d8a39176a16044898b50826f304c0fb8ed71eca3ab46de86050a26182c1db8e5d0f4a245443e8607126e3f3c0048c1b181e1a8c37b8a93111e3db44d2817d0e5a306409b890908da04d460b8fbb08d61884371810d209225ac14290851ff223647bd820906fd04de60c8ed71b7a18146098e5d0f4a245443e860703ee1a8c549888f1eca3ab4289860b076e24dc7b689a502fa303c3ef8dd10012391c1ce8af3026e305c7dd8fc3210a3fe428b41378a9a15bc60d886b14722ed42b98aef064904663c681530daa1b7c44c81190b56065c24886cd1602063a091cacb07f61e5c4d440ef81de035e43580d68113086c1a740098012000c60c8089182229c435d82c081133064004808902462e540018a4713d60a2a075c23b09d900260918003001204346074009800602240918b95181e293409b8c110012305415f808902462e4c001813b133e26742c68c12801304dc608865500062424607814b01d600220a5c0890bde303c00181371822306425b8acb0eda1acc0cb8c151362044a09bc9f5182904d6359858a8247306404485ef1399047e1868232815f11fc3599071015e134426b87328113022460a410d90d62f1456a87648203140c4b640898112000c09a8c110d76040407f8182820330642f689cc81fb36f427a86e08113305c60c824b0111035e3e3892b0f39034643888ff15960e6c1e48a1081132b2c001808901a2035c16e8c1112121954039843b0069035e60c84b70006034443580890bda27d460889090caa035c38082d9047e2f1407f87ef0876044c01b81551756224c1bc40d79822195413b8acb07361b6c089815513620eca068cc190bda305c1fb844a8113303c0688c13183217b425b89e7000621ac56585e9171e1bdc2b785ed159612dc09d89f513ce14fc1098c111212022442d8741036103466098c190bda2b2c60b844b096e22944f385e9181d031e36787ec814b15742a2853c813f1acc4608310811324243c789b1171a065a039c6ab073101a62358a4280bb303c572856880af1d344b540078942001c514405187562cfc55983aa8067027c16940218da60ac445c401d82de08a42ce4009959610f2001cc150006140401040038202303c0108009003a305451c86f71832000c0af805d1501000e01986d3003600646de86051d3203f47b28009182a008400e80511dae0edc33c8f7b03a2391413680770c0e1c6c2d88ad3181e1bdc60886870122000c60c84390b5e08b409d85ed07260aba001d085183228e47fc87df16ae000c8248dd100ae3db43968f83088a2a9c33588d906fe08741ec8e5d0ede1e8c1918bc500d224341cd843680d31dbc3d183230caa30642578ad30b32279c17289b1026e2f34229819707421bba02ec90d040d00ce0198a0b183100ce00e8021182a0024028801d14722b4c01980d3181e1bdc1cd8009182a007451c86f7040e04ec3b78a6a80a328e447682bf183212bc50f40338042306425780511f7236f43028e9901fa3d9476b83b71ff2002421c801d15a630540e8890d0ff22d9402d859913ce3044722822b181e37440aa8a130caa09b42aa87df0dee015c4e38fcf00ee3db430389a500e62b8c27880330b5e0aba019c03315a63f945458a5b0d8500ce0638ba100663ab2028c01d14720084004843915a6) (ReplayFast.packedGroup 6 0x7a068c0c1174a1192067d07d0c2d031e83d860e817741ec30b40b7a10a16ea05ad08509f902ce2d88624816318cc31240af8886189204fc6330c6d024630a89fe80e7050460c406f83823062030c0d5019d015e32386b6808f131c0c3822902d5002660a8047045a0022023c0470006306c5da805718221aec60d80ff0649015e004822d008e000c004822f18362f1409d40518be20142023cc19008e08b40044047808e088400440478006011c02b8c0e808f011c1108008808f303c37b8acb1836000c0048047121a0e6c16a806102a6306c001817d182101867568dbd0c0a000c289860b1eca011c0048c0f121a0b5476b83b705921bdc44287df1ba2305c7fc8fbb182639740a5856f04ca1a8c3af891506e62c9c303888f126e1884221806f1836303c00180470012243416a8c1302960b242b7875f0a9a17ac2f38acb182e12bc1b38485025e07944d483fb024617d4030850509f201941ba816d0cf501be82e8407209242140594047981e306c001804700de057c0a98c10808f305c60d8c0f1ef61f7c6e88ff91f76000c004822f1eca36f43028c131cba011c13286a31dae052c48a837315e22c9c303888f126e1c6c7b684431f062d445e2832506522ecc0ef8aa71f86421428b406f8dee000c5f680d0808b3f3c23586e280133064022800918363d946de860515962fb4381809f2092000c47f88711ff20e6c0688dd311be1fcc5748e47210a0afc4cf87eb0d2209b460a8f7b018e01cc1b78915015e024403780470ca2228c30d8373182e3eec82e847f0c5a18c407e8443058a0902057c0390089027e0048c1b008a2fb45658c13000623fc4388047148a156c0358917135a01ca048c7eb0bf101be2b288e8808b01140014051895e1b02010c7150041011660a8009183601145658091013e014460889090caa01cc0378be70162306c6088c1912122b2c5c6865500e61cbc037890d087600d42578565015e1f9412281f5032e26c429f40af98362f0c5228323015e1604445837902aa14fa058cc0f1596242432a807303521e8c19180b0815f2284337837880df306c522806a80a3002460d804500a20ffc60740518012306c0228091013e2b2c03780af17c22f9c4868b51181e2f0c5228bc1057e00d41f887c30b8a27a402886d10d1502c65e1885f02fa24b44bd8051078902be60d8a4500d5027e37b8c0e8123002460d804518260244607406f983215342578b770d8224342d0406b9836034c093405798362f1c43586cf15961bdc44286d100ae02446088c13121219540d4885f171a095444c87a306f604244618b4b17ce1e1a02bcae5183630641b4886b0d8212f419b80b70d52304a022cc150012306c0578c111596242432a80730352303c37b8885026a217c3bc806b19ea2f9c0228b2b0f462c3c4ce879506f60eac3ae805116961ef43d88629035501160048c1b00d6421460c890d015e3044607846d182e11ac7e78fbb1dae3d946de86051c8a09b448a861b076e37442d184ff0c0e24dc22186350dee2214484813508fe1f7c04f8c131cba15bc7fc84971ef60afc38d89a900ae10fc371804520ba41243444045982615bc1b385d7031612bc1a0804513ba02d4037406b815e304460786f710be242409a88850012306c565865500e606a40358b2b0f462c3c527837b13822d2c262406b801202bc04f8acb1822242432a8073181e1bdc60c8c130ade39742368fbb1dae3d946de86051c8a09b448a861b076e37442d184ff0c0e24dc2218885026a11fc60b876d0fbe41248428ff91ef61c6c058899f13ee0fec21f8057016641741b385d7095e26cc1a0804500d502c660d8323114e102a02bce451822188457b8057160d02be05d8009183602c45f08be7121a1b0460786f7110a2b2c60c80af095e41748428b511ef61f7c6e88ff91f9e3b5c7b28dbd0c0a21ac5e283290276412460b8fbb08d6035c058890d013e0c0c12f40d79cb604c40f4891509fe186c3168607126e1c6c22186350d121b8c57b81811f1e3e4431e8e47144e06aa05dc0b1121a027c609830304bd02c60048c1b181e3dec37b88850fbe37447fc809f15963b5c7b28dbd0c0a0e6c60c80b1023242140be8e4704da122c48a84ff0c0e1c6c0c7905d01762d4467b90490bce3d943028e4704da245430d848b09fe18b476b8607126e306c435816711ce3eec22180b315ee06041f487150da603cc72d80d7060608640f18acf0ce2073c14f40bb8012306c565809f181e1bdc60c81191eca3dec76b8dbd0c0a0e6c0be8e4704da24543ef8dd1091613fc303871b0c3618b449b80b1110a3fe409b8fbb088602ec76b8f651b7a18146e88c0f0fbe099448a861b076e027c18180090dee2b2c60d839b026e3eec60c854d023242140588f7b110a3fe45e29049086e29445958e47091613fc30389370e36110c095856f0bae062c257814902b904ae82e816701662bdc369839f025502ee72d8181210a306c4358bc502ce259482480bb20ba02ca0c7c565136e02ec4a28506830318141368915091613fc303862115ee1a4c58340bb93a6175c2b289b70426154405d87fe82fb2b2c484865500e62caa0b3d07120e611fc5a180d682bb15c40f6806e826f306c51c87d514f504660048c0f0dee02c404f8c190a9a3dec44287df1ba23fe45658ed71eca36f43028c131cba)))) (q (q (ReplayFast.packedGroup 6 0x33d45f08be7019a303c4358017182604fc09186c11136025a091c86b182604fc10a88c301aa129c4958bc5182210ec5958035161e1e5409580bd07121d743748cb1169620ac12140cd802e01446098565095e33d42f884090a7e0afc0aa812b181d02f6609843b006a21ac4958b2b027e2dcc5cf408f91b2011e60c8445018d008607f8873008d005e00b8c1b0042305c51c808f10d62ed460c818d0a96025c5e2832501fe244c3368aef071a0e2c38288631296076c4b7408f85da005c60d886b0042305c5da8c19031a28e45e28573064a244c5f08be70a5e12f44f3808f181e30444348c1506461fe408986b1072219340aa87050dae218c4a58215047e1d4c4b740a994860f0c3134097897a0c92047c6c118290206389882d181d01f651c8a9e808f306c07f88751635008660a8c19011e17ac010807d02ca005c60d8a51128a30642b78021008e025408183030aa219ec0cc8065124a00dc1918c110676075c2248297053a117203ecc19002e306c04785f1178a008460789c1003e2c3c3c9854715da2b7c0b2801718362f1460c85f1138212f44358a35175e2ecc493856f0042025460785510cf60db4040853d033201944688c1102aa0c8c02b813900961e9c03e889f1142161a047c021031a08844c84047981e008460a8017183206342b780470be2264424b8235046e1542010cc150042005c60d8bc5181e30642b780470be2125c1c88134808f306c52285d1003e2c3c4c54021802e306c4358c19024617c407f89e5002e306c4358c19024617c407f8fbb1ff217ac2358fcf020641247568dd1174a144c3058c0f021a063476b8f65076e30547bd892702760bc40fb854d026e24541b98607014e16fc0bb8aab126e1c6c443827b15422314222813f1cba011c82e809713c2118457d8e4715961954484808f11b2011457b80210199023e60786f7002e16fc60c85eb0be2412460d8bc510d6031c05e907120e60f3454a87750a4a023c15687390f36229c0548576812f005c60a813b008e417460c81231ff241242358c1b10d617c407f8fbb1f9e3d947568dd1174a144c305818d1dae0edc0fb8137122a0dcc3038937154211147bd871b181e04343a78149025e06a40b980cc80430aac0104047983215341788177110e249c55585bf1502011c4d0839306da15441138096826f306c4358dd1174a303c47a80f71cba04dc723413b9ef630547568dd1174a144c305818d1dae3d941db8017183621ac60c81230be203fc7dd8ff90bd611ac7e781032092303c0868c111c8a06a407b891506e6181c49b871b154211140a489e10296397457d84611cde39c45ab88ad10c201d40fc8201019a2bdc02288d90282303c00b8c1b0d4a029c60c892710d603fc5e2818d06ce10e41b6814f057e00d44cf8b11003e102c515889b07a204ec08a88d0829f2b2c4d483fb0f2e0f442e3879a8297306c43581368293306c43580ff1f7611ac7e79049178a0434310874f008a2364083880d1fae031436986e503be25ac05e8baf0f5207ec82e4141a0ba02f209fc92b0fdd04ee1b6870503222d740ad81cc8247005c60d8bc5183230542b78927092e0e4c0914137887600ca09ac393024504ae6088c1b10d6129c3d1892b16561f1c19187ef0f2a0c94446889312a6194c1bc4123802e306c4358c19031a0bb405385bf0e0a0b844a5823f097605bc4b7827b0f921dc2083cc19025618e482e83bf020d03fe60d8a39161102f660c84072092031a040c55112c101ae60d8a450d9e01aa02bc5f118362f1443583a5146a1e9c3658897131900ce60d87a300650136329859e8067129c0bd40058f46064a001c009183230541c381231836303c01980030a962424026856f14fa015c2df83530dee051409a8bc5017a21ac19289c1145614045208bb3114e226c2f585e701fe283c3bc87770ee6001460780091832152c001804d182a015c37b838706a600cc4848123183615bc09a8325114e283c3b987770ef203fc44d8bb3028a14044358bc5145602f42df8a7d06060204255876c800b04340cb8005122205d404084e305fa148c28e81ad184a12042134081978a06840ba819709c62d0c04082bb029e2d7c5ac826a826b12f429e4057809a000c0198c0f001230540918c1b182e2ed435c8057158e28e437b81450ae604fc4b6404d800600cc60781231836304c3528acb0f461db419188a7064900ce60c80091822154c60a812318362f1409a800304c605dc2df835310d612ec271813b0c3a086402680330cf5031e5008645018d04d660b8123183602f4001412f88d63f3c341804511b20bfc062812e826311d40468b04817b21ac5e28c1900122ed451c8b33146a04c2046c71501e603bc05e4033811a089c0194127815e3f5c3718445101a0be4093413194422372093c639024d04be7eb880d025d015e5638056825f04bc486812a820f0a54063c0bb018e041a093c12f024e0efc82e412b957e192c05a812b04c1049e14a8126825f2afc32580b504ba04ae2fb80cf20921cf2093c0b501761d2a091cc190bda306425b8009182a0e1c2a5853881ff193c07f411984a21862084c0d112e103fe3ba873681fb17f42528b8b102103be38a86d314d1015e380805681630b5c285409f813e265c05840e791b62cfc2cd40d7877e417439e40d581ce03ba00fcc1b01b6) (q (ReplayFast.packedGroup 6 0x30641c983910e0901b643d800b014e247c17685bf0116021440980d500da30440b8826f00fe0acc3f782cb03d501b643d891f17da0bb4045808510262f1411689330596293c528868d00da13743e280d680db2d540de87a300da0f5206bc17916c5035660c856f05aa0ee2045c2a3044209d2042c0850115033e382882f0321015e07b8c131cb614dc02b40b986ca00c405c40bb8e0a113a045c08b04dd02c61148a18814b182c30d85131d320742051cc1116a6158204bc0bb01ae033a043cf7b010d022672d80d51825005e0228016809b09744868260802f1d3c7e78016807f2a240588a79018900860528c18802f028c07480628017002c60a8017183217b41c3854b096e14e200bc00b182a0084280801701b23054005808910d600fc07f89e4802f005c6088089009a303a01fc90d1832152c1a98387091202544f9853b007e0ebc315402181b200840058353091218ea010c08914722ed46078c1513ea025c486802081bf3ee457b8c17013e031405980470a22197a06ccc17011221ac51c8bb51832002c2a58c15070e2f1451a8a210a7103566088e45025102265058c1880d710141c740639f9e3ee460b86e30c3e018c545400b8016305c0358089183621ac07f40bf81be1b94059406b80d63062051cfb90c421d3c04ecfb9182e1b8c30f8785037101ae505800b182e022400b8c1303062c3c0358a0b0112002c60b81830bda2d4460a406b982204d4607405795f603f2019c54d02ee2e6c1da400b801602240358c19006608e412540338016005c60987bf181d002e0058033183200e460a4033981e305460c80331836002c04a80171826015c0ce843b1395015e04e80890066306c06a80331832002c05f812300ae0bc404a89271836251401b81990cf614cc3858b6102da05a40ff8331014503565e289c080af306460d801718261e8c01b8056817f02740198c1b0112005c6098c110f4600dc5e289c0813b306400b8c13013a1e8c60882f10016025449381990cf605b40ff84bd0e1605a4198854d06ea08c451f803318362c3c3c98089014622942088b37053a0a4c14d828307b602fc07840a380160a7414d845c813b00cc60d80370066005c6098c190016015c09540338016291c60c400b80663064075854d02060274435808901fe3eec82480171cb6144c756800b08d63f3c7b28ff91826303c6e8814b021a04fc06a83ad182a129c06081091c8e25ac4628451124e0dcc57d862d014611845ab88ad12b2029c061833102160362051c0e712ae3b5c2da89370e062a847bd871b15ee011446c80fb0bd60b542fd80a3008e41742b289b7095e0e4c2a88b6102da13ea073ce5b0a263ab4005810901820dcc316896b01fe3eec824846b1f9e3fe43038937154211144f08621008a2364083880d1fae03143a78f7a814741c483983cd13121494051846901ce03640ab8c2481f72f144358b51012e22ec446890a81d700cc4fa8c14813b282c60c4033802e304c6088c19006617b4044814b181d00ce07580171826304421d886b011200cc075801718220fdc2d6822d0642013460740338066303a026cbc518261f1c21d886b03521e8c04e803706460e245af804c81d7282c60c40e7814611f409c40bd921a08bc479820a813b24ac0da4089921a04dc04480eb017a0224073809c81d7304409d8c1881cf005c6098101181d02765058c18811330644868137029e02245f68a0a8113303c05e80fb14162f9c5f08cf5002e304c0a4890d026e02f407d8a0b19ea2f9c5c98b971712291c50584b7002e304c21d87bd176a2b0c60a815301c61c4c0728c570282291c11c8017182610fc56f8863022615142a480890aca03ac27684df0139022642387b10f7a039c044832716b22ce4598408985f60c1c2e78239120a16bc187801d02de09f4148827b015616a44548471027a02220a0cabb15620afc357825706aa1004525895b168a16bc0a0415385da121a0a4c149133a04d20a4cc130f462ed456181490649053e608814f17da282a0a7c1231829037e04f8fcf0166011c36980de8293304c42387b10f7a039c21d8b0f06461e4c11e8abb0eaa1d6456f876b16b22c4c3508c26828305bc273409d8312027209dc13b11e610a43d98c148277048c60a4101887628bc561898f020210ec5178ac3131e1af42818b2a820321d4080413982b2036207dcc19017a005c09b85f1182a00e40918c1114162ed467a886b178a288409c80fb181d04ae11082ed0072249c431894b097604aa07dcbb5182604d407d8155022503ee561899d12be03ea09ccbb5002e304c5238c0f064a2c3c09a4137983217c405e8137141604e2059cfcf0d0602cc02388d9008a187c7dc8a8682732ed460a809793ea025c3604137802e304c6088a0b017a2f845f38c0f087621ac5618869027e2cac01a895f0f5d04d64348b2a817b306405e8c14825f3f3c2358a7e817b02f460b812f0be202f45f68c17026a12ec11a886305da04aa09acc17124e0db41768486825f291c60d412b803a05bc13e888882470bc436083a9090e12e41b640cd9452068c25040bd941630540668b8917262f9c5f08cf50be2005c4fa8c11182e048c607804d98260cec435810d094e035409f8389017a2cac01a88bd118608545ac881b10561e5461381970f020132091c92715461f3a066cc150be2) (ReplayFast.packedGroup 6 0x304c06b891d10f61c0c48088f88023000c03584b7045a17b460a801105da028400a8c15001e00e44a54015832200542c8803902de218c15e82da80d7038c03540158bda12fa008c5ed002a004420184be8143002c0014085810a305204ccc0f15ca058a042c0850bda0afc2544085810a303a049cbe1158a17a2042c08500060bb41168a390bda2b0c03e80eb15750216001800b05da17b46648c1515861f4c5c084a907220e4c2e681ef045a130c2f685af0e4a27d415784051822067421c80cf182602ac3d187a7100101ee3848c0e80f3088c2ef403f8e9e00fa038c2f502ee153405186810389018e2a6817717320ed2029ce99026100de67a8c1500a608a460c822b006e28e460b800305da029c117807b0442022c03885c304de0214159806280e330540298229183208ac2a88037178a28e460b800305da029c117807b0ade022c4a3857f097a124c16489270b7e021459a40638ade249c33d8b3500ca08fc3f781e680a728e460b808b00060bb45bd4037982a30642b7808b1472305c00180a705da014c01b8053183229445278a39000625140318a390b7e305a031c19901b630542b78c17014e0bb4045827100c608ac382809900f2024c4108071107a303c0508b7c806f00dc0ce80b90b7e305a05cc271045e08841158bc5124e01cc41f89ab06da0b2403282250d7e283445b88b3197e303a050c43f0171018e0cc856f182e029c176808b04e208a411587050aa20d1c1e782f306aa1052029c08b1472305c00180a705da16fc137404f809e014c08b404b808a018a019c0a1182614dc001800b0066012c5f68c19004e306a025c0a1182614dc60880331832012c001890d0bfe1c1c60a40a1983202840808003183200cc17680d317da18fc02582290222154460a4111806624340698bed1cde106c0e98496820312dc60d40d38006306405080e501c614ca050cc19141600cc5f680a100662434025805b182902860018033121a39bc114801d0396218a025c0030066243400980fa8067000c60c804b182614dc608800b02520bac3958b57026a034c117822d0202306c25e8a390aee170c0bb8033014209bc3eb822d18360884117813f181d034e005804b182614dc01381370096304c29b8c1100160bac0bb85ff01a6170c50e88910255034e094804b182614dc0848c1b026a15dc2bc812d01a6306c4ce899f0215034e3e9811101a61c8c52e41378252012c6098537001628e40138c1a826b012c609853700162f140138c1a825714cc01941298006305c0258c130a6e042460c41238f8e24ac36288b08213029c0058c1105d62d4c2df80b112aa1582025c04b1831040660d822f178a0ef2065ca45183501d660b85bf014e2dec28c84e10196108a025c0750006012a051c161182d01d600181f7182239bc03a88a50212040460780a318362f144058a35025a220458d40a383ee30447378c0f00ea042460d8bb1175a04a40514101981e39bc0fb8c1100ea04244528123097a040407280e30a65048e73781f7182201d40848c1b182a1ac415f807c821322942f6822d181e036425b810900ce3052084c86303a6081c24940758212048c03a85ed181e12dc4f3807c8247306c11684b711c501d603a8c0f014728e403e899d0a8e007c3c94075981e01d45628137147233242f480a3178a051c2bb87d5074101d60958137147204240458e6f1ce207dc608820100ea2d5c09a81a7181e332460a820702461ac42f385eb184a04e40fe871101422f1454e84c1141a176a09ac1f7182204d2085cbc5021504e660a835b07c20cd209bc1f718222ec45d681358252303a095ca3903ee30441178bc50aee2ec45d6812b0252303a095ca39045e2f14561857b0a8e2af40a3801f0f26303a094ce711cde2bb459141098b860424117822d183628e40944109982a07dc60880670b86282c51c81090e261fc42f68c0f10161c243868322821315bc5058a39040e04242e1857310fe220443b4129978a15da091c4bd101504362b785ed13aa124c265894a82170e842bb41098bda163c2494107892a07ca080cc1b178a15ec06a86008147306c5e285788097305400582ed182e029c05885bf16ae22b4198804b107a0fd41fc85610a6e304c051890d00b5028e5ab8c17115a16fc198883d114a1e7c051404b96ae305c00580a7115a282c4f282ed016216fc7388e6f06aa0d2c1a8836d03fa067c05d800d0bfe2f1429b8c1300ea080460a804b072615bc64f84db0a7609bc08382b1114a1a543cd85eb00b5028e60d8c19178a002c4f282ed182e029c05880a306aa0d2c1a8836d03fa067c05d81070095028e60c800b05da305c05380b10b7e2d5c4568331083e20f41fc83f5044e028c1b685371826040415f8c15022a2342083c4db0b2e2dea025c5ff0e9a14dc6098c150ade0e4c03281b30666012c15a8ceb12b9012e60a85ff0a6e1d34609856f00ca234415a81b300962bfa05dc36d044e02ea080c799181d00fe74c803e81ff243407f405d80ba096207fc4b90ed103ee00680150cd103c6389870f05b503ae38988f705b5039e11f891f10c50366389870f0fe100fe062808d007d035e3f180271831035660d8bc51175023e389870f05c501fe7e7804508d62a84047407b80f6022c03f85bf04dd022e005800280db303c001800b014e0bb42df881300da))) (q (ReplayFast.packedGroup 6 0x2c0a5806d08423d9401c8fbb00223b5c74c8ead006e05dc72281d500760294303862d126e30547bd871b1ba203dc36c86ad000601b460b82ed014e02c460c80cb182a249c1b685bf027600447fc814b0082017c112867b0e0a2d7401e804b00060bf460c8011182e0bb405380b1182a249c1b68041044a19a42f5805f003216fc60786f71596040c2108fbb0906045408784a1009e0afc109843f00c630541aa86eb20920fbc03f878b0b11018e41e88eb03f20fac041404f80060bf460c8011182e0bb400580a701623054493836d044a19a42f5870500be15bc08185bf03660fac36e88eb00ea136c29e404b884a013c21884330b1101060018c171832249c17680a7016216fc42081950d2a02ec08a800d0726019442e403b80163a640ea81d100ee03dc6e8403980da305c0848c18804f012c074809c8023000c050803b02ee0bd460c854d007201b40088c130082019c095813d01aa123c09a84bd0656018c01384ea80cf035c60a403b9822009c01cc003182e306401c8011016d00e62ff800318220bd42df80a7016204cc33d8c14802b036409f4011981e30540808041020a004408087e90fce05040ab40118006040409e80410e1e0bb460c8067182e029c2df8927007215bc09582bf133e267424b82d5059e04c404587e30fce1a340a08011002a2cdc15b803a81173064080803900ce305c4938003011604f4020870f05da040460c8067182e15bc15f849705aa2dec0bc82cf133e16fc0958113028205643db80f5002904063818c11027a04ac020815b028e040425e82bf0b81056e60b81091831035e01c8c188123024406b40b7812202da05ac0910169009e0488026824f02440934037812200da03fc09100fd042e048810a8257024409540df8122037a023c091008d031e04880c6817f024405f40b3812202ca03ec09100f90566048817a803f024400f4157812223b460d411f8122047a06ac09101a905560488a6a82270244089411181220442086c09102190416048810482a702444d58c1a8203024408040eb812203aa073c09101cd053e04883a48297024459740e18122038206dc09101b5052604880d7025610720a3c0910779036604880d88283024429040d38122034a05cc091017104fe0488b148197024406540ad812202b2051c0910145024e0488092810b0244042413d81220d7a038c09100e101b6048806c80d70244035402b812200aa09dc09119ea306a020c09103e100f604881cd1835002601e80410011045e4f28002813f027c07d40ff872203fa057c6ad015d02a657e86ac8123045c60c408185b6279c0404069815201a460b408d9d321a0c046809081fb29fc002404d809a304204bc221121a1f72002d0490c721d0c04b800480a73f3c01f874f1fae2534029880d08f629da01fce9901fa00fa04ecfcf008a027209cc0af132e103a094cc170212306207dcfbb182e11ac20740b78252304a05acb2f0842000a009c01301f5001600280b7016904de56583dc802b002c00a40cf8016033a063c0c7183101f603e8c1a826b16bc5ba8c1a821304240014029872600a2058c00b016104ce00589548263002c260412d801623c202bc0770c462a12026ce4500ad0016002804c8017002c00140058bee00142b14027804e306a01bc0371835042e0858c1a82572f1460d40b7800a02da094c8df1835047e3b78c1a822f0014505411389ba306a088c7a71835043640f8c1a820b253c60d41018fa6306a075c8771835039e2468c1a81c31fbc60d40db8266306a06cc4a71835035e1cd8c1a81a70e8460d40b9949e306a056ca511835028e5c88c1a81272dfc60d408590fe306a038c881183501b651c8c1a80d72f9c60d402b97c2306a013cc1911be304c0338c14802b066c3658557019d00160028c188023247c36588b4800b17b40028c0f00d6004460b8bed096e279c03e40118006001404585b3181e004403585ed014e30542b7802b128e231c49d811f02f20bf4565806d09ba01c400a808b004d005643d891f049a2fb4387839b178a021452886cb157222d45768adf11aa0ae400a8982810b06f45be8193006a1d5405688af116a1a6c15c87d704061e6a038c06d00d6303c5f6894f00e101b65658005011616cc05388c700d63054015801110f6303c48f8bed07ee01b43878bc50bda0e6c04287e70d1a1fa40cd8a510d961a7455c88b513ce0adc2c9836b14be0c52042c08b004d01c660883f7000a01c4116800300d6001404581c31822019c60a406b8116000c03585ed045a1fc407280e305da0f0460a406b8bda022c11680030fe20394071836b181e036400880e705da2f1460b8a3900d62bb460a8085057e0e1c10383910aa2024c5c08b971552044c2d786c1003a05bc0678c110f9205fc05588b70d3e2354465830b03c21bea042c005182a08b4086800280d728e42f68005045a000c60780d900d62b0c55d406b845a1fc407280e306d6279a00ac1a50f35001600a822d0bda000c17682db00d6000c005802705da08b460980110e2603940718c0f094e30541e080050156305c51c8c13094e2f143d18ac306462f4c04280e107362e0424e40859826129c191892b0f8e2f1436d83a103262dcc08d8104800b16bc1168271019e05e400086db09ba0012035c22d0bda02143ed8c16802b2fb4001800b004e) (q (ReplayFast.packedGroup 6 0x4c57288631f9e179c00280210a7a3d9450d854d0e36012c0268af7088a1d3c00b80c50031009e0048c17057e24bc1e9401991b203f200ac0030002004460a83610016088417682e30026026c140851880270004299819105260072004c003000200440968c15057e002c11082ed014e0e5404a80b10f7214641508c190cf6040c072822505c60cc40ca830706b60d442b383d30706146c08340059832152c1344001983230540028003000215bc00a8c0f0032304409485ff0a9a2b0c00480030022243401b40098bd2052425e8a56800b00540008019002600147228009007a2b0c1038961029100166078019002a004c7bd80e71f9e007c82480111dae3fe40058e991ba22e940e880331d5a03dc02b802708d6001400a8c0f00322b0c07587d501220444531810a800b3eec08b8aa11eca1114031804511b2001400a8c0f0032007c6e88afb1cba036409b4005807e04bc0024027981e006400a8013003e305c08f80ea8027000c000856f2092004476b8ff900163a646e88ba503a2006417680331d5a24340a2801300b63d94114816f09760ea4539886316f625bc037853f1c8a0c3460b8fb903ba152407b8ac31cba015c0318f7b01022bec7e7803f1436049a004c003000203940048804802b1bdc6074001982a000c0148c19121a009c6098011181e0e1c2a58049049e036401c87e50db614e434c800109760054117894a807300a4486802718320e1c60983f1007200a44868027049e0124607831d002900e60018029121a009c1278c0f182624ac0248b731ef6417482483df1cb63ab40058e991ba2030436c80111dae2e940e883730c0e00ec7fc812b045e028c04981510ea227944f08b030072037400080510112184c54480410006304c3e3800b181e24ac00c82ed0256048c08e88d30242146405385a8808311fc02780b2807300a4049890d004e093c0958c13014605440428c0f125601245b980d90f26064c33385e5032e1b1409281228053000c01389e51826303c03e899f133a034c0204027800600446098c0f1832009c6088c15005217fc01c890d00fa267c4ce80d3008100e6001803780261c1a014c129004f3dec60a80111dae3ab40058e991ba2030436c8065005600a45618037010a01c401a8c0f18261e8c069895f0dd6028c43c814d00d608144f08f650e9e2e940e883730c0e0d5c11780012092243472d803b1ff200cc0288e4515f6023404f8445009e009c46c800500a600e47dc4037982a3dec7b280111dae002c74c8dd1174a074406083730c0e1c6c01b9049005201944868e5b1d5a1b6401d8c131ff2303c01986a91f9e011c6098c0f0d523f3c3d180d9027e41240148065121a30647b28e5b1d5a002c74c8dd10182004476b8ba503a20dcc303803b12563fe4019800101fe249c0c986db1c8a3ee43778b7315f6019c0dc803f024d011e01c8fb900ce02bc22280511c8a013457d801700a6011a028c003183200444fc40398006004417680a70162252a01bc065121a303c609892b182a08ac1148c1900aa01ca014cfbb00ce305c0328c0f18261e8c60c8e5b1d5a002c74c8dd101821b640088ed7174a07441b9860700763fe4824802901a6305401b804d13c2014438b84770e3e417437f86a900fd00de6078f7b0dee304c3d1802901a63eec0338c171eca24ac3a7803700d201140628ae501b603cc02e40378006303c60a8c130f4600a40698c17001616fc72d8e991ba203040088ed7174a07441b9860700763eec03380fb014e3d944958ff9006e036435486db0072064a014cc170016396c74c8dd10182004476b8ba503a20dcc303803b1f76019c07d8c0f003226740148bc1008900a60018ff911b2305c176800b014e02c4000836d133a16fc8248fbb00ca30647b28c0f182624ac6e880c11cb6004476b803302563ab42228005182a1f1c7bd8075007e2bec72280bd00a205dc070811b00520cac4c44075982e3fe46078019178204ba033cf6500223b5c6e880c100c50196607801900ca02140388035159617a2032cc0f18261e8c02040639ef630540058e991ba22e940e88ead0db20dcc05440558ade304c2b287c7067a303c02a80150cce0e0202ac56f182615943e3833d181e04ac608821916a2015200acc0f0256304c00a838880bf01a414284ef018d00de00182ed0016204c58c80368093000c176804880830064020404f810a01c4069895f0219012e7b2813915ee1c6c7bd40438006304402180c2808f2364002404181b2053a01ec003182e029c17685bf007a04cc067403d98322d4c60b40299ff2417402340198032002c74c8e5b04a2004476b80290c0e01dc0608dd0806f08bc0704029805201b460b8109183100a6001802901ca038c00c8c13181e01b460c8c170f46054c60a402980da305c0658037008a004476b800b1d32006472d8119042e00a457180fa805301b405a80031d5a002c74c80191ba2030436c8c13181e24ac05c80ad0db63fe40368c17014e30647dd80cb00223b5c0a582ed02563d943d180d3028216fc42087c1116e2c6460a8927007201344f081c314d200a4382403b80223b5c0058e990232085c571403991b20bfc002812f027e1bbc043403780da02d400c806d1f76004476b800b1d323ab47b286211ba2030436c89e101de2bdc3644019803205d401b40198006) (ReplayFast.packedGroup 5 0x460c854b001100060038001000600441768005121a088460c8c1510c60e4c00582810526146404d85510a660072003c007001300040018c15000a3064486801104420bb416d800f05c1001e60a8013182a412400480030002003482e8f651ef6004400580051ba20bb404b8e991dae30642a6804d0e9e396c12880d100ee181c38d8c151f7212cc003800100062b0c008812d1dae002c74c82ed000a025c72d82511ba2034403b86071ef63d9438d8057182a04ec11087150da61b945678a9514062c8407680ab0b860c647fc80be800f000c000801100163a641768005012e396c1288dd101a23b5c02b8c190a9a01347bd8c151f7212cc09c8549025a303c609802b00d6243411080c5002a15ac07882e1000e3fe417d80df024e03344c48fcf0efa026200ac005121a125a009c009182d001e0028c190a9200ac0358a9b14aa001c02f400d800a3054486840880130004001801105da029c0588005183224341108927129500166078009182e001403e40098006000400580a704420bb428c828118320004001801105da029c058822105c60394071836d0a660d2c1e78c14800b0004001801100160884176800500da305c053851900120a0407282e280130004001806d182e025460c800b04420bb41e08c14800b30640028c150aca15bc6098c0f067a04ac00487c7003e03e4006400f81ca000c07182cd11dd003605581430222064a004c003000204ac19e800b04420bb42b7856518261f1c00f80f90286064c06986cb131a0aa428c40058002000c0028c0f00160bb4110801b0046280c055801f022200d2002cc190002000c0048c17025a305415f800b04420bb45618005054e17242db851900f202ac04d8017032a00640c8853306c200c400684790b720d54216833e801b0184064853c800b000c0008011182a004c09682bf04420bb4002899f133a0084006800f01ca089403982e3032a179c17d83e30029008660a802103360552010c0010006002c0098c0f04420bb4299853d0a92159c28c80ab0222055200cc00301ca089200bc0010b92009200ac3e1184900160018001057e06cc60a8013025a002460b8ac3030a005418182fb002e010c02c8004802f000400182bf182a04b40ca835b07a6267c4ce8b3700f6055200ac00300020afc0d98011182a004c607812d0012305c561818504420bb404782e301ca038c41b835b06c206541d18043005a00bc00282a10659004e00085eb060e285a002c0010006004460a802706c23fe476b800b1d3237445d281d1146e01dc3038057057e303c0048fb9182e41247bd8221002a1c4c0718ab90a66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49008006000008000002000000000000020048000000820040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49008006000008000002000000000000020048000000820040040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49008006000008000002000000000000020048000000820040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 53, 59, 87, 90, 101, 157, 183, 205, 206, 219, 228, 231, 234] 0x49008006000008000002000000000000020048000000820040040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
