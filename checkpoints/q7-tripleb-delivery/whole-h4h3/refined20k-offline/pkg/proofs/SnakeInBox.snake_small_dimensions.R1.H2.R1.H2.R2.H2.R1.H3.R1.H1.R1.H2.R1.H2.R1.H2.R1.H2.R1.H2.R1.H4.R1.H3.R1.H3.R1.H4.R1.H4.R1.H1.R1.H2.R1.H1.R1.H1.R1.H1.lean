import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21642a849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xd219c32849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xda19426845)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0xce19431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1922a444809) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb6565234)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10317b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3945a8a5)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x18620c21803)) (.fork (leaf 0x13e2644b893) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0xe618c29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc6d8623e)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b616c2984b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c4768d1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd219c32863)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234467851)) (.fork (leaf 0xea19431825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x4e01c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021c434831) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbf57723a)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043f841) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c31847) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21d432855) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1b61742d84b) (leaf 0x12581a))) (.fork (.fork (leaf 0x102139) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e43a859) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1161a7) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe61ac33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2444688b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10416f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xba56d236)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xc217c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21b43584d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ba354668c5)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235469895)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b22644a889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xca58d240)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1151c5)) (.fork (leaf 0xba16c2a81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61bc3584b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023fc4087f)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae35469853)) (.fork (leaf 0xea1a432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc29833) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842e859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14624c41803) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3582f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb255d2b8)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c62cc51883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433829) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c2b847)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd619431843) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x15623c45883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x125e44486))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb8569236)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10d1c7)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec578ab)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e636c698c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd214424809) (leaf 0x19222424809)) (.fork (leaf 0x13225c4a889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc8589310)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21742d855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1d61b43584b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1b434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x6604c)) (.fork (leaf 0x16224447889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc157b2f4)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da374668c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23dc738d7)) (.fork (leaf 0x20220438841) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1da1b43284d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc738e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc33847) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631c61883)) (.fork (leaf 0xf617c2d84b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de39c678af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22a453889) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c66891)) (.fork (leaf 0xe619c31823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5)) (.fork (leaf 0x19e27c4888f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c437869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbd5732e4)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe17c2d857) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac3282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de39c678c7)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ce1bc34867) (leaf 0x131832))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1d439865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x121812)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3545a895)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b635469853)) (.fork (leaf 0xea1b432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10218428821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1161f7)) (.fork (leaf 0x15224444809) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac3384f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee1cc33857) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd45a1246)) (leaf 0x3783f0600bd1742b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 10 3 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21642a819) (leaf 0x124898))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1c619c32863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x110a1f)) (.fork (leaf 0x13623445883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11b806)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ba1742a81d) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10817b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61ac2582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622bc568ab)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1322240c809)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc758730c)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c4688b1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6989b)) (.fork (leaf 0xf61b43584b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234467851)) (.fork (leaf 0x1ca19431845) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce12423843) (leaf 0x5b036)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc05792f0)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3446688d)) (.fork (leaf 0xbe15c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2022043c861) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1b43282d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc728e3)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc37867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18e31461883)) (.fork (leaf 0xbe16c2984b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e434859) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235464859)) (.fork (leaf 0xf21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc70881)) (.fork (leaf 0x13e2444788b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x108a0f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbc5712e0)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b435865) (leaf 0x1378be))) (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0x1ea3946a8c5)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1a433847) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x420740c815)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xcb58f240)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1be33c4f88f)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219422825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da3344684d)) (.fork (leaf 0x1021842c851) (leaf 0x12b826))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x18628c41803) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae34c63857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x123816)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61742d853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac738af)) (.fork (leaf 0x106a0b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718a3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb956b236)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2d857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021f43a83d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10e1dd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2ec5a8b3)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c69853)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x120890)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa33462845)) (.fork (leaf 0xba16c2a84d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61bc35863) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b4558a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x79072)) (.fork (leaf 0x16224446889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61d439833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3346284d)) (.fork (leaf 0x1021842f85d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14622c41803) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8dd)) (.fork (leaf 0xe21bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb155b2b4)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ce19c23827) (leaf 0x132834))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1c629451883) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd159b244)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de33c5786f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21a432829) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722a452889) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xe61ac31843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7)) (.fork (leaf 0x15e27c4788b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021c437831) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11d80a)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a23346284d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043f879) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1b43582d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce1a433847) (leaf 0x105603262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758e5)) (.fork (leaf 0xea1cc32855) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcd593242)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac3182b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1be36c4f89b)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635469893)) (.fork (leaf 0xea19422825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11f88e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd619c32863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15226444809) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb5563234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1161ed)) (.fork (leaf 0xee1cc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b21642a849) (leaf 0x124818))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd219c32829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea1942a845)) (.fork (leaf 0x10f1a5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be33c6388f)) (.fork (leaf 0xce19431823) (leaf 0x12c828))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x11e23445883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb6d66234)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x104a07) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de39c578a7)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca19422825) (leaf 0x130830))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc758723e)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12689c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c4768b1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61b435863) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e234467891)) (.fork (leaf 0xca18c22825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5a034)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1021c428831) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbfd782ee)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x2022043e879) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3ac728e3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d432855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021e43a839) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21c434865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb215c2a853)) (.fork (leaf 0x15229c52889) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44688b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x10716f) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbbd702de)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b43582d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1da394668c5)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1bc34867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xcad8e240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e324638c3)) (.fork (leaf 0xba16c2681d) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf61cc3585b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17e2bc4f88f)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x12e25449883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021842e851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x18624c41803) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10314b) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf61742d853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619431823) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15626c45883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb8d6a236)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1151c7)) (.fork (leaf 0x10615d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021f43d83d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1d61ac2582b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de3ac578ab)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e636c69893)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x120810)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742d81d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x13583a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x6a054)) (.fork (leaf 0x1a224447889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c63867)) (.fork (leaf 0xf61d439853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11e80c)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346288d)) (.fork (leaf 0xfe17c2781f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x12622c41803) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x116a2b)) (.fork (leaf 0xfa1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b857)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee19c1b827)) (.fork (leaf 0x14e29451883) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a432849) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622a452889) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1c61cc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x85)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c71867)) (.fork (leaf 0x1021c437851) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da344668c5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043f87d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1b235c6a8d3)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd219c23827) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1d439855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x121892)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc21742681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61ac3184b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec4f89b)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xda19422825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11620c05803)) (.fork (leaf 0x16a25449815) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc29833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11f80e)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19224444809) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb4d62234)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10e1ed)) (.fork (leaf 0xee1cc33837) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd4da2246)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf617c2e85b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a433849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe61ac32863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f4768dd)) (.fork (leaf 0x13623c45883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb7d68236)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfa1742681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021f43d875) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1da3ac568ab)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x15222414809)) (.fork (leaf 0x115197) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc7d8830e)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca31461845)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1ec3986b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61dc3a873) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3446684d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2022043c841) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de3ac738e3)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c23827) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21dc39867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x122814)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c631461883)) (.fork (leaf 0x1b617c2d853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e42c839) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722a453889) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678cd)) (.fork (leaf 0xe619c31843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e470881)) (.fork (leaf 0x15e2444788b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da39452865)) (.fork (leaf 0x1021c43786d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbcd722e2)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b234464889)) (.fork (leaf 0xbe16c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1ac3284d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x104151) (leaf 0x1be35c678c7)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba35462895)) (.fork (leaf 0xde1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1540e815)) (.fork (leaf 0x17627c4d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21d439855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcbd9031e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c69873)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de33c5788f)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1a432825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2644a893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842c821) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1101f7)) (.fork (leaf 0x13224444809) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11a804)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0xf61742d84b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a869) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x10d1a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619431823) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2444688b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x10116f) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb9d6c236)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0xc217c2d81f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1151dd)) (.fork (leaf 0xe21b435865) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1341680d)) (.fork (leaf 0x1722644a889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc9d8c240)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xfa1742d855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023f44087d)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae35469893)) (.fork (leaf 0xea1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x16228448889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3746688d)) (.fork (leaf 0x1021842f851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18622c41803) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0xe21bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c63857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c629c51883) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21dc33837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd1d9c244)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa324628c3)) (.fork (leaf 0xf616c2984b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61bc3686b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c234467891)) (.fork (leaf 0xe61ac31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x105145) (leaf 0x87)) (.fork (leaf 0x19e27c4788b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c434851) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da374688cd)) (.fork (leaf 0xbe16c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2022043f861) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0xda1ac2682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1bc33863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcdd94242)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e31c61847)) (.fork (leaf 0xba1542681d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x102a03) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2d4568a5)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e61ec39833) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc658523e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0xe619c32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x19226444809) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb5d64234)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1e4f289d0858b15a44f78aa88587049c12442c18a06049c26542bf8a06049c26642bd8556140415dc4f915d213ca139c35d04e50ae64a9895d15710a9e46586e1125908de4658236805f00bc550426784ce2aaa151c989130e04fa150ccc919bd0a7e4218a19110d09de23f8276853b3b540a88ed68533121c2e842879c660fb471a428595b203b2140ce051c35053e737814f1ce109fe50989da84fb3bdc13e425f84be3c0213ec25f1dfd09be1378aaa84f726d44d98ab8845f1c8c385822e84f329ac5328ab884ef17742e8427594d6202454942738bba172a138c79b0de509be1d98b03076909b650989d284d30544134426b9d4e141475442698a9e13f42b685a484cf3bac2f28eec84cb223c59b888c84bf3bec0ab8efc84b7217c44442598f521e9c09f42578e52276a12ac95f1261094e44a8897157109465338a6d1571092e41d88868493132c58184cc848f04ec2bd81ae847f2a9c39887e8847b13d458484f6847723044ab89348473200c3f24237919204fa11ac9ed0e52284c4e942338b962ab2044c089155508c626384cf00f614040a0421985be0862117c1490f461be4379422d827613ba115c3eb07ce0502114c009142a29ac5494227955a29245328220844b1ef410e422391122d644464221947e2ab210fc98b131a04fa10ec8991126050a10dca0b110d086616c8136842f2a942fd809703e10856385898d0de5084e07b80f9028107ee1ba8373026d07de55281fb15d607da106c36706c604da101c36b06d204da0ffc337067a05020facf1d1e5906160c28d7a83df06146bc41eb830a35da0f3c1851ae907960c28d7282bf057c64741e382be32320efc15f191507760af8c8883af057c643416782ce32020eac16718fd074e0b38c7c83a3059c63d41cf82ce31e20b7c16f18c507360b78c60837b05bc62f41bb82de31720d5c16f18b506260c48c0c834f062460541a5831230220d1c189180d05c60b88bee82f305e45ef41a182f22f720bdc17b17a105ae0bd8bce82cb2f040b2816b1765067e0b28bae833b2a6c417419b953e1c3202aca9d00a9066604e846501d5065e4608957125906166b780011ae100ae075802b01dd05de041807c82eb263c4c8813e80a32aa417f8051060d05be62b814918b1059e63a8c77027b04f4552416398ca2b94633415f99060534642400b9822002c0c381891882057c5ff8c0d183a002c6218c231859057e6198bf515ba2fda005c197033206246078187180206145f9817917ca05dc0b1816702de05d40af800b1e563ca45ba400b80162e0a0afc15f172105d60ba8b9a82df05bc5d4416782ce2ee20b1c163179105de0bb8bd6833330446104197984630c20b2c165173a05145cf416582ca2e820c4cc03029630120c3c171030a2fc20b8c187031205c40b5816517862f145de8bb117662eb45d08107173d06260bd8bd2830f05e45f04185830a05ec0bb8bd4830b05e45f1417b9796000c5e6417997b2051c5ed417782c605c45e3416382ce058c5db416782de059c5d3416f82ea05bc5cc417582ea05dc7948f2716e505de0058b8082eb057c5c7417182c605ac5da416382ce058c5d2416782de059c5cb416f82de05c47938f2516e105c60058b7e82df057c5c6416b82c605945d1416382ce058c5ca416782ce05ac7928f2316dd05ae0058b7c82cf057c5c5416582c62e4c0b281671e423c7c5b5416780162de20b2c15f170d058e0b181651e463c845b6416580162dea0b1cb8902bf2a745c2400b95322dda004c0091662002a0aec009165e002a0abc009165a002a0a8c0091656002a0a7c009163e002a003c00915fa002a002c0051592001a0a6c005158e001a0a5c005158a001a001c0051586001a000c0011582000a0a4c001157e000a0a3c001157a000a0a2c0011576000a0a1ca9f15362ad20a0ca9d15322aca09fca9b153e2ac209bca99153a2aba097ca8f001504ae544800a82472a1c005411d944a002a08dca2300150466510800a822f287c005411592de002a089c853000d044638a8006821b1bbc001410b8dda000a084c6ad000d041e3418002820b001c34080048203001c33f800481eb001c33c800481d3000c33a800081cf000c339800081cb000c337800081c3000c336800081bb000c335800081b3195400440d78ca6002206ac64d0011034e3238008818f184c00440c58c220022061c59f001102fe23a8008817b11bc00440bb8596001205bc2c9000902ce163800481630b1400240af85820012056c2bf000902ae15e800481530ae400240a785020002052c27f0001028e13d8000814309dc000408f84e20022046c26b001102160a880048103053c002407f829a001203dc14b000901e60a4800480ef051c0024075828a0012039c141000901be09f800480db0474000406b82360002034c0b30009019e058800480cb02bc0024063815a0012030c0a50009017e03a800080bb01bc002405b80da001202cc06b000901460348004809f019c002404980c60012021c061000900ae02f8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x33a467e400b8016335a0eac00b19a905960ea8165182d07566098c2883133c140c441cd9e0a3c220bcc179197d06860bc8cbc801705e40058cc082f706846534179889207340f181d502f605e46384449834232aa223c1a119510626783818884bf3be412f42679dce099a1c9cee307250a76760829c887b3afc14e43359d7a0cd21a2cebb06690cb6730832c83df397c0f7414f9cba053c1a28e68829f053c73a443b9b9e0e061988dba83cf36340f341df9b16077a0eecd8703b90d1e6c181d28663001c1c083471b020cc46c94347868e36821c0cdab1b5906166a8818483a3353c0e841bb9a9606ea0f2cd470345001e21b81e5000e35141c08d56800f001c6b244379a5e10be68c842b9a06107e677841799ba0d2e66383339966075e0d58ca0839f312c0cf41ab867a0ccc0eb81cf18d231240d543338666325219ecc3503eb304c612416b975a05aa0d3cbab02d506260fa8189034e3c4a0c4c1891e3507d60fa833d034e3c4219ec1891e310a7614e8ed3067a3b2a14ec29d1db90cd619a8ed1067a3b2219ac29d1db50cb619683451cd90cb60a78e7883df07bc1a28e6a83df053c73b41eb83d60d1473341eb829e39ca0f3c1e703d60cc46cd41eb868e36a20f3cdab1b69077e0ef81e7066236620f3c3471b4d077e6d58db283bb07740ef83311b2d077e1a38da483bb36ac6d841d383a607741988d9483bb0d1c6d141d39b5636ba0c2c18503a60e046af41d3800e35b20e8c1ef03a20e046ae41d1800e35aa0ddc1eb03760e046ad41bb800e35a20d1c1e703460e046ac41a3800e359a0d0c1a103be05ec63681d283430ccc64c419f833e07740e881bb18d5067e1998c9682d7068c1968335034205ac0cf834a882b00fc550441393061bec3d183d0823f05240b68135023d103e000883d10390dde553880306ed0d9e5278a5506ce133a1b8c5f906e10c9e0008326881b05242418125023d01f60a3809700f90a6655685dd053109ce1398aac8587140c161440b828e020c1af807c80130024549440794de29c41168aa484eb002413a440380122a4a1fec2db032d0fee5568a4f130228ea10ac14904290f7e1ee8b0907bd010e02c804301e50f861f08adb07b5054e0a68503026206c40938152850b0a14078422f931a08ba05ac14b01690fde2e38aac87eb174455643f38f6e2a8a1d7c3af15550fbe000881c82bb057432740cd819a2a821f6c7e7154d0f563f18aa684532574114428380020a0a1e9c87b15510ede0a4811e875b0eb455543b187622aaa1dac3b715550bfe1da8aaa81a3034455040c981922a82065c0cb1541033e0678aa085fb0bfc554402d828a00b20a8c2fd155101c60a885a48007000c03843d182921bca0f9c1f3154907e60fc8aa4860f0c1c5544305860a2aa2180c30115510f3e0ae8a8a879b28fc55643cb94722ab21e4c7e9154d0efe3d98aa28777290455643b3947a2ab21d5ca3b15590ea62e48aac874f051c35a43a58fca2a9a1d1c7e1154d06f60048658834b141c2858ab682f706f40bd8c4f188e311407f8aa082f706946118c27182205ea1d0caa70fc62d243f342e385c60ba409b439f8c0a04ec0b7439d99861e146624247891604da02ec05d0092091a1cdc1450d421a321cbca0d139d0d2e1a58bbe84cf099c778439384ce3bba0d2c1a518790cd619a8bea865b0cb45fc4391955200ec02e8300871b2a9404e825d03e10e2e43c8aa8870f378419f8de2870b21ec01f8aa0815f2aa417f80af06010e0e3c981c9028600140a043819aaa0be46a9437f9a4a3404684437d9bc2226c6f1430386062aa21bdc0c915410de640187e086ef1b7c3f04371856a13e21b4c13b09ed0d9e14a8aaa86c7279c4e8435782722a921aaca4b14922ae21a8caa5013a0d3e30281f0869b160c0ad854c85f3201c55341878e861d1409f4171890e155c263416f8b120be20b3c1450d19029e39f8737027d01b603680a7026d058e0768adb01e5057e1f483e5156d002e0b1834d02be059c0bc8c7302de002c60881711832308c615400b9846061c6168c3f001631521a6c3331939058e6578cad069a058c64f434d82f231bc0ea81e3039b0ccc64d4179839a0d340d28c3f02f2061c617434d98a6069461d8c3318a2311c5708c44834b05e46118c2a82f7059460a417982ca05c460d4165834a0d341a7817902f60d2c0b2434f866a2fb21a6c32d17f50d2e5dd86a51779001e6b080071ac50d1e6ce80051b3d0d1673284691cc50cf676182c51d89069e786815d1e1d062678a80091e2d061e0b88c1f03120cb40c38bfe82e3069c19e833502e10cf61968bfc866b2f9c5f4808915410cce6488aa70e8e324a198cd91056e363a0f8c1f115490cb65fa809f17ed0cae0a1814b02810c9e15682e305050c9600082d705160a0a190c7b915450c7e4f389d4863b0d4418dc89b15510c6623f850509e50c5e18a87bf04a504463b881110ee90c563e187c704390c4e1a983490281066e3b88775027a04440cd431193a22d2c4ec430d8b9a2ab2185caad14de261451c42fb87ae02ac1ee42f9856a13ba17bc97d12fe04fa17ac7e5154d02de554830700a2133c26380b700f60502179c7f5154200f406542f1827207c2177c5590912131a16ac5010a060502167c49f093a04da166c5530aba2ada165c5dd090e174a164c485139d)) (q (ReplayFast.packedGroup 6 0x72401582fb028118d66e68deb1bda0df46dc842e839303dc04980ee8383330c66281c103920502318c4650c5f02741eb4077831601dc0c6462b81f603f455b44e186b60ac427046258176050228dc8030a3517d604d840a888b10c42228934839f03fc0e745ef955205445868304875b2aac1d68b13075d17b64af86df125910262208469081224d211cc6df047112de14d83ee88eb281c44b8580889b12dc23a41eb8bea12dc0f5414f896e053a223c5ef088d07962bf81e483bb15fc0ee41df8afe077a0d5c57f089906862f781a082f717bc0bd416b82d617bc0d541798bde05e20d1c5ef0afe05ac0d1400782d617bc2bf800683a705ac2f7857f03a637f21a5c16b0bde0d2a199c16b0bde0ccc69841d78bde05ac0eb41778bde05ac0bb41cf8bde05ac0e741658bde05ac0b241e38016078a21ec5ed0879099e2f68266866b17b419a43458bda0d1223cc5f508f111de2fa847683df12dc0f7432d896e395419646238bea3a0230fc5f51d050a6e14d8aaa8c0318042bb846104c218b40de40d1954203e401b80d08c3304e41db46178db2232c496461585620f5a027c18b009e0642309caab052a10b41ac83ae86f30de4553461186fe33b467a460f8f921f140a140cf819e2b2c066432b9bc20cac6f143f98d46286444343f187e20fe455b460d85ae0b7409b460b955610c4137459f9556382c143859e8c132a94302813b03e517fe4ab89368bef0e1c6ea8db71b8116a62f68ea10b52127c13383450bd7097c1c9827d0bd507564f289d8801717bc0ea800b037232c2005c1a1001517d673d849b1cf917be632812918cd17b65098ecc82d705ac550457f8afe2aaa25bcaa1096d17ae78581888bd30e7464f45e5955a17e413b458b8b1615ec4e945df8872110c55b45d78b3214640a045d58b1615ec4ec45d185560f9c1f040ff988e03fc62245cf8862109a060c0c101720eba2e0c04d0b950ace14185c10566173650988868b9700c401645c98af615322e3c843136107b627a81ed09f115c650986a3110d029e09f80a70e0a15c22e0c2af050516ee01a802c8b670b5411e45b1810205022d5c5fb0ba5002653680088b5309ac7574211842227f22d3ce9b1d59169609885030479168e2f1815c8b43156c15d459f9c26069e7138e3a82cb308c0b2416b834e00fc0b5459d829608722cdcdc11ba91666555808707d609ba0dcccc3037233122cbc141098600dc0c9457182ea15c22cac4f3160e13da2c9ce8b1d35164604e80ea8b1f330c3c98cc48b1b03c417d82128013283c00444ff83e613dc27f82d509fa080455b42e185ce0b8409b4585812202d22c0c88916ae222a2bfcd7d053635fa25bce57096e39622adc4ff0ab515f610980ca8ae70f4409f4571827e1bd41e8456f8aea2ada2b5ce2b1c7d15a641b888e8ac7210c505888e8ab713f455b455599ea34222a8c85904c9153e27e857509ed150e552860502760e3229dc5e5155514e645288a1157114be413840e8a572aa42af803d05f914860ed81d90969147e4c78175030e059a28ec2b711fa0f5a08bc1170232274a28dc7f10e4a1faa14bc5dd052d064e0c68ae303251466555829307ce0ed228ac7390e6a04fa289c161026d143e22d84268a171cbc395813e8a0f1a4c0b344ed8906120409b449b9326126c55644eb8e76284c4e744e98286087441c888e89cf208c1f744e58bca17741d944e38bfa182c1e5429d9046103a14bc5e50755091e2448246833b2aac554829713f2067414e89fc89c30a2414144df85620a0a13bc2771559136e55685fd07ee13660ed81d9026d135e554803509811356146828287db1ffc3f683ec89a706c40da822a898b09141f64499826a0eda24bc499092e04da261c1b1036a0502260caa9052a159c17e44bf8e6227b44e844bd891e12ee2ee85d2807700ec0da818e86c71cc41b144b9806605cc01644b7888a2aaa25ac2eb05da04da259c981130604fa258c98110760fba220c4b108822aaa258c945155112be71f8e41050e389c7048e12895b2a9c39287f1079112ae55387390dc60e8a254caa101a22b5c06544a78c0a04e427744a5810e0332251ce891d3907ae73f8e5b03d5128671b8e488877383c71144379bce37f2003c0071ba110be6de8dd0868f36f46eb41e583ca0d1a215cd1b1a61107e6788d04882f33c468541d783ae337a0d5c1ab19750e066518cba869706ac65a4331994632d20e9c1a3087637a20d1c0070702374a003c3310346074c0038d8486630cc46df41a38696068c21b8d4886970ccc2178d3286670ccc2158d1c86670ccc20f8d0686670ccc20b8cf28667075c1a58ce08407000441e888f10b620720ebc1770666332a0bbc1ab03ae32da009c1470026080c0bb41ab839e06ac652432b86a62274453834906550e0e3c581c107050cf6553873910061b6c3f042718e6a25e40a4870b0df609c214ec96b106108464b5894e83eb2a0c4fd419f8c7e08420b2c165186e067c19e8c4c839f05940e781f51871099e14e8266887b10f4133449f9d4a3ad224ecea31d6912167528eb288f73a8c75944799d0a3a5223bce851d2511d6729832c88e738c472244719c5e3912237ce311c8511b67178e4288c7381470e445d9bba37ca22ccddf1be511466ef8df4889b079c6e441859a7a0612225cd3f030911266898d2883c7) (ReplayFast.packedGroup 6 0xc5e39d89e512f609fa112c317044a094a016c04100590ea655683f515f20ea201ac0350df91e1609483be83a72aa4219852a83471d6c3348c11034610dc3b981d28bd71d7c13385ea86af0d5c326478384562aaa3c0c6050dad0e5e4c283968ee304f43b8477f807a062a34fc2c513a10f665568a4f0d3d0d86234895b07b1062e092856703150bfe1b082fe8efb27944bd89d08ef70ac41ed43b7817602140a0406780ce016c059406f80de13ea096c12d02420eda3bccaa90ace05423b9c4a11b991d7e77986071de90dfe687837e844326b44d082208ebb1774556853b052e2da41d9420b84162a9224cc12509311d6e66c86bd19b518466808d0d0c211d6655685dd06ca0ea21fbcaad06de17f41fb47238d4216021fbcaad0e460fda02cc05902811d5633b8e9e8ea72ab42438751955a17f41394033887e00ca0fac1f513f11d3e39d8396861310fc184451382d2144a3a6c42b03c91d2e14a85dd099d0c2601c83088e9310ec0f547478d42222a3a0cd15040e345a39cc20b19da345c67a867e8e6f2a84043843f019d1cce6088c3301fe05da397c5fd0719073e60881ce8e5b33dc68486e48d7b1af4553472b8c463762393c8bf07dd1c8e592830c85eb1e6c3ce813e825704ac17a472182820a4c118471f954203e437a462f8c0a18ba318c2b50c0a18c238ecaa70f3e0e8238dcde10626378a38cc09d0e111c5e0dd8d1f1a691c561ad81368e270d74383471189d62a9a384c70907ad1c3616187068e132c4c1ec43d3882a0f4a08cc11907951c1e11585d107ba024c0a0457f824a131a206c6a5009a222a031c3af00c60ed209cc139081906ee2bf81ba83cb15fc0f241d18afe0742225c57f089506162bf8184834715fc0d140078afe001a0e9c57f03a50f7e22d8359013a0f7c015822a8afb177423f84ce87770ad4132419d954201dc2be4119969e0eea089c11902260672382c137024a13b416a82488e07261450589d88e030f741ed8469056e223a37fc07300de064237ec04b00591bde15a837100ea13ba2edc5db02b91bd6550803709510d861b08aaa8de72a9c39a83768de304ec27d46ef8bf2181c1e646ed955a23041e546eb92fe0d8a374c60f15451b9e6f088a71bc51b966908ced083d1b7635088868db71b8c0cb451b8f3e146a0b8c1710aae1b6603d84ce8daf04ec33a46d581221a3a369c7ed0ffa0f22368c9df1406276a367c7a30f4a04fa366ce8b0b4d1b2e16289d08d93162411646c7813a116c1eb457f9a8609146a041798afe05e43628cb882f305e466846c59986331457a8cb08cd337e46fb83611555141675385051d5102ae2188668815302a405582fe8d8702ec05882fe854b0a94141422d8bf608b2360c973141a27944ed45c182d2170235fcaa1087e00f41bd46bd8f422a8a0dbc6d70db604fa0d9c1b703662ada35dc9d9168e273a35cc45b005505be0b78589056a2c8427846b5955210b414a80508d67327c1c08ccd199e06e465883308c3f284c12b44ff86c22aaa23ccead066911262248d011a1911de27f8aa4865b0cb423c41dd865a11da0ddc1bb03b906860d08cd08aff05e466944798c3e11e20f3c61f1d21053e0a78e371c99077e0ef857f03ce372a358c1df1b8d188e0ef8dc4829f053c31141ef9ca207ba122c24515411abe3d087310fe20f522c2c0210b091ab6556879f07f518f6090863c804b009406d84a88a3b181c28e452f92ee14ba1f6c3ed154d12c646284b0853b25dc14e44b985be12e2240c48105621352349c5fb06d10e161c28aa88027003400944e180961a4a244c2d9092613821b6c48906b60a34193400992c60022192c48106da0ac41924381888e0e02252c4a515411aae04880ee8d5329bc1dd46a78926125409b469f8f3e0eaa34ece4f03dd1a662b084fd099d1a5e4c28aac891b12342478136897b12ec25e848d026d117e22f84268d2b03bc56880f0889b113423b469382b2172a348c17703ae0a840dc8cb08d1f03bc56980f28d1b38ec345c6231c96053a06cc46901dd035e06c80d701dd1a261be8aa8894337845888de283d712840f5468786ba2aaa342c6e30dc20a8a2b4c9570ad11a0e3a18989139d1a0628181330b29033e0678aa0816702cc0a0467f9a12347a0e7caa11846073a2c2c2130b0902b627780ad09ed19f645f88c3027d00ce01982fc8cf72a9c09f82590dc20e8a0d2c0fb01fa0694109467986ba17f416544df8926137a11cc239154d191668a860f1a2d0c0e554830315fe0c020e3c21f0c89070e0e181c7156d0e460578391028119de30f8e8e879f1fcc4f983ce8ceb15ec27746738af613da338c6e30dc204fa337caab05260ec2331caa70dc6198a336c2b707c119ae1ee8b0507b50ec655583b515ae0ec2331c0e501ba198c5534669888224ba333c09d07b9199602382848113022455046638fe2142c1ea46198426058a0b0c5b90b7e04940b086191549198602281408cbf0274552465d95520a5405b465b90820fba32cca4f14850a7e4ab829e8caf2aa421f852a8cab2a9c3cf87f10741194e0e181c702bd19464f689da8c9b0be43268aa48c9f1c9411c464d813a07c2325c5150745192632186408c8f25d4322ca6f1485190e07c8aa08c832a843fa8037019518fe3f887f5031918f60968161076d18ee093850309a118e637182368c6f))) (q (q (ReplayFast.packedGroup 6 0x41c49888611111112e3cf800110a2212c225461792be185c427485b846e24b242bc95312610c9e00b8011002a0c9a323ca4f0c8d21561aa8a42838f1e7c09f821f038e1ebc4244853851a2aaa2c2c5850402082455b48518f3e04fc25986fb0895191e4608646909f2a9c28a8376909b2a9c3cf83a10caa091403b484b82520bba424c70b0895209e4138aac908f091435f456588861592422cb6713a1210600f8019012608ac1ee483f92ae210c4434839848a1af41ea483786b60ac41f040b587d6024c07b80b487730a541dc48358c0a0f8a3c0c1cf088e32e43dd872c89270ac424987808c5f0ac4317445f8862117a0fccd0103f120ce61980ff069520c641e84e6905f2ab411b83aa8ceb124433a4193810a01d40f94059832601dc02c430b955a2304185482d80a60a14552482b955a29bc376482989fe0f9c1d8470384560ec22d1c3dd08d2221a039c07300fe07ca2b2c5650b45093e16285590e05040e16a855b008a093c08180ec8bd73a5c7468e9b1d6217aa12fce9704bd05ce0b983348a9b144c2af854c904f17ec119482585aa0aa427c434f954a04ec1a746d98db2131a411c13b15492086140846c903f098c0de481d82b6206e26181ae9033170409b48178552050240ac2b709f119ce09d86728bd717ac0b983348b4f256c36f892c82e73a5c13585a682db05cc0b6481385f20f22408c51100e107c6552825d03e11bde2fc86f6901f014c12e8808826304c4339480d826206ba0f8caa50bf604ec0f842f58fe20bd41ea467f99ea19fc0dd434d8abe0d3236ac0f70da9202e09885030b292026232879c82db05b409b480787662da41d546ab81ee1aaa400c25d013a116c31b47ff87aa2cec1e447fb9a3e07423fcc49b139d1f5e4c787d68fef061c4e947f59542308c39947ef8036006400e85968fd737bc23147e9955a11fc2fc82328fcf0df46dc47e592560e8a0e6c7f3079106260e6818881e3024c078418f824e132c040818e8f1b076409c442f86de10ba1fcc84312ca0fe2333c2b710861b1a217c45b085d176e3588dd880fb076c03e45738486176a225c5150ae510be2fe8666871b2a942fe81d90719074e55482db03a50d266dc8aa90f6e1e346f08de3069210ba017c44b005d1f8e12084a88fc3059419847df9bde1cba3eec03d086603223edc51506f11e8e1ae815f07b91e2612081928dfb38b471f46e5813a1a520e2ccc3038a33122eccaa5006a04dc10bc1db042d163e120855a842f2a9412e821688973404552858f0bb21b9212fc1e71d3e09ac757849f0f45077e22581de830b06140ef41ab830a06aa0e6c25f0399118e37e84628f0f1bf470c472f8dfa385a0d0c1a10f1105e60bc878883a334ec0e84701999e1e1a0dbc1b7154d1b3e3358700814f1b3c053437986f22a9a24cca0b093118f63978aa4806700cc554451b8dbe146a22bc3eb0c0a0d6422b8095056a0f8a2c2c01f0b09125623e815b0ab2172218ac48f0629057630e815c8903125431e43b786b61202034c069076d07be01b80f9036a011400141e583de07923ecc7ed04a51e6e075879a8faf061c4e947d58c5603ba332c0f90cc91f4e12283d4806b0b7401a47d183b2076c306433382b2055409b41f98666079201ac159006901860f8806103f11cb6680872c8ac7255c2b147cf8542105a0f7cced0665069e0d381ee8f971c7c11547c783222b2c0c746b38d661e1a3c6cded0f191f1617983c881a7084c34a40c581a6031455b4739855605022b8c95f0ae1176615080050e72070221ac4cf15c613220aec5650bb210d4121815c8f870a8c4e7478b84a62222373cd151a2e081e103878a862b055418a43f788b6199a036caad06de0fdc26d81db00d9191604e825d01d5163e6808d1f0dca163c322442b83ce3a7a1a4c89d069207940a187b308550e4e6f08de30dce0e4a2c7c58f054118d615b870889431e3425086348f8300c455047bf9baa1eda3decd3903a118562fc813703f618523ddcccd0f0d1ee64e98b63139d1ede6f5878c871b04d41c647b5854233da3d9c2a1083d1ec66e18dd48f5b37ac3c68e12829709e45214143998633140e0814b02851eae713868c837734d40dd47a5854233dc68447a3868a17aa183caa9060e2b3c18241d592e6282c0ea44df86e6137a25cc04b097112664c284988f431fb41f944998e62194218ac1d90931089618a8224864f0c9c09b479d813a03aa3cdc2f9074510de3528162870f1fc455141b7836e0de64018379169a0e92003c007034610dc1c38db68f3310bc21b42fd955210cc17e420b9a2a082c68b4797954e1cc43cf83d48f0b133c265853b0f091e565348ab88f272a9c39883d48f231af41ea475b99620d2c3ad447988f619dc23c478f866a17aa3c5c20b02811d7e4f289da8eb70a842f4866888f33a7c7458eaf1d3611e42f541438f161e4c0a1402f9a2a347a016c02f00591a460038436872722740a1432783f60c9a13ec39304f9015635280548cd31d6c60886908b531d7c2d444378cd210da231c66908c50a06334828082d730440b5400798221d6c003434b98220d2a199cc110eb60cca0ebcc110eb6075a0bbcc1102ed0596608816485431d6c15041e38eb6078a005c75b001633a467f425f8ebe097a13ec75f04f91e363348e008f131d6c67247878eb6338a37ec6691c05) (ReplayFast.packedGroup 6 0x4240638005033e026c551411b954e19c433d812b074a059c3ab854303361dd4387811b03e9038e35286a104b21e6a04dc60f041d01b64c78aa7132219c439d8a1306ee08e435188030f52091428f806d082a038c065406d8a861dc41a8400d954e109421085bf001a2ab41d485dd155500362df873b001a106c210806d056a0b8404d8149143a0c8c4e7898f0ce2096c40183a30f3e2a8a12dc19905f211cc551409b85c20b9439d82e709da0e5c253406d8e761df42758a13131e26444e9867100da23044ab893704b61a9435186a10f3a096456c879a80db0b143388a130c0a1cec36382b70ae201b417c867b07361a84432888a80db18142db870d155500362128421001a00540a38aa70e7601b43028649154e0054212800d00da106c04d85bd0f3e2a8a04dc421002a1094006806d08361cec2df8397056a1814340809b106a1e0a324c4eb1426263c4c881750fae19c41cd86a110ca222c39182b70d8d16fe24d84ea8b7b1cec1bb8665154116de04e86b88b6325ec1ec40518aae01422d7c53b075d163e4038aac8aa7284c32844f99d5a3b7c3c744f589f22bac27a41839542140410981830486163a2a8c045103910d63fe876b0f150026402800885270a4c21a45458f3e293c1e6404f809e16c2252c41506010e66044808705aa1e121cac3950732133a0c1c6f5094a0b520c0c18303020322298c47d0ab60922292c0f7094902a636180a909e9139e555843101060eba26fc6a11426221a264c55f060512ce14684c8896300e40a843dd930a0f72102c213040a18aa23aca0b0d0a273a239c3a5169a0e8a225c84513a50bd6553879f0cc60bd203ec08300f90fce24b82a90d910fbe7168473089a11ec21e818904fa0d147578e9f0cee1a741438e3e87bb282c35d43bf802e00440fd85fd07ad0c464f2831087631eec1ce86b2864f1cf45534319856e210c1ed42e381fa114c077429d904a050210ac7a704290a460a0829104610a0e553879f0959092e550803901f2032a0e3c1330c6d063e3c081ba82c311a44ab83dc8263050416a8130828b255c11d883b0aa20fba086c9570495042e3cf865881e3097436a40a3852a05c2037c137051a131a013c1370096058a007c00f1545004e553873b06ed003e2ac8aa101462aac14180a30b7e2a9c0138aa10dbe01bc55580130a2616f42db85d1001e1e7c01880f1095a039c122873b0791039e550807701cd03c62e88aa105f219345528133013a084c31b816308d21a94020822b0cda284c4434027804e2aaa021c2f9008501663528886804f009c1498559014616fc55080130a262a9c3cf83a10caa03c41228031095203dc02c40c38dc61b8406140f18b7e004c0b0813681cf084c25440c3843e04fc11b840e8133021c067406f80de009c5548295155501be0618633001e2a9c36d89571182009c14d879f0b5e16dc594823b125a250c49d8aab08820a9c07380e90e6a0f2412287ed038e0264527806f0966214437d8a6d14ce094409e825313e209944cc82b70631039e550895705361e7c338883b0e4e12c41328a2d1462156414982bf0426033c04480870e4219240734099954216bc594855905260afc10984a50131039e1f982251436100a061c6331542003c55389571182009c14d879f0b5e2ca440280e7047624b44a1893b155611043e680f1100a1ff45a48aa111821e7c06184130ab20a4c0868a2d02160afc10980cf01120efa086cb490f3e1ff4402810d0da20d52086c9571182290c533825311fa0992078c67110761c9c2588265145a08942ac8293057e084c067808907e5039e0138aa9052a2aaa061c767021a11d4060c25110a9003e5558aa1014616fc009807b001e0a0a04cc2130dea050203dc2e3103101d62ac857e80df293c2598a42804f009c555402981ee03c2013c099154216fc2a980990a8a14c429286331542028c2de85af0b6e16fc30d86271652137c013802900de02640148027028a15143198aa1154e1e7c2de85af0b6e16fc30d86271652232446588290762185c28a83e900ea1f2c10982451026058a037caa107622a9c2f681450f3e0f9c1f483e508960c9c073806f0182084c0df8127032901be0b182f9095a030c073818f037e12cc27387c7056e01ec03740c38456194c00180c3086a12cc14e881509cd154e554816100260862277c083019d0c9e5508aa7064e084c03a86e110990c9e553879f0952058c12282f9064d137e2df801302c204da04ccaa11556195c5538aa1014616f42d785bf1652137c0b48aa1005a0ec418b809889bf004c0b08136850716fc009828288972a840188ab70c561f8a04cc4350ab2131c03d822a80eb2a84553879f0a2a01d432684ad0792091425480770aa618aa03ac13d00ea214421a40138132004a05bc063016d0a0e0b081368147214c26f82831652189c30d85b70b5e16f455188531556028c29285310a8a197c277813d09f201d455380010456194c55080370c7e1c7437186e10e3e2144120844a8cbf0ec4550444b8d32057a193c71d07921b8428a4283965218cc2df85b70b5e16f4551885315560c9c14182d901462aa40008aa70f3e112c553813d0e162a94338809d032e193438484ab08d2216a225c65f089611a44ab83d68897286400082a70a2a212c10f844a85072ca42de885305620a0a425c6e30736)) (q (ReplayFast.packedGroup 6 0xd7438144ef89de2a82250c4a10f6d19e6007867880b723240f640498092016c142467b955a186c29544e9931e2742156c10905590abe15786c8863f25cc18f4401843a088c50c869b09d10ffe20083ff03650c0e29c825306050c26099850309e507fe14a855708fa1b6411881ff06110fc64ff89df13b50bc622d80ee85b7041437441cb83960fc2130caa50bf60bc20dec261037902be554803d0abe10cc16d80ae86ef0ddc553466b99620e7432c430d8c221ef2119c30d165208ca160c47d058113ee234895f01d50ac62bd86a7056213ea20fc75b083d199e0c389ce8cbf1cec50689da855b0ab426c46538e761b0222cc84314321b72154c2a90a0213d2228c409019d0efe22884590ee637621c5c5f90e250ab6232809d055a0efa198c1cf06610a860e786b30ca6327c1c58cb106620a8455183830cbd0e2e359865303720a845538c9f0d7a2a84611873306ef1cec1bb438587160e1232fcd0119da34ac33f402f805e06ea32cccb90f75194e39681bb1a55194615185ba8c9f193c5534649800a143a321caa905be00ca1e8c14908260f4409b812905dd00760108023003a17741b5460f834a1a522ffc9850e9d17d617c81f2821f057c1158241021e1bd2028c0511551179633881968ba7284c4e945c994261ee22e0cdcd06fa1efa295caad06ba17920e6c2cf0399148e144852a832327944ed407f80f201fc0c843378936148c34f428f866e0a3a1f7cee107dd16fe4988b5f125d035606a8aac8b7b292453383b28b771cec50689ce899727b426545b38a7617740a5450d955210fc01e84c08a1317741ae85fd0ba5038e10f80e284bf1a74345832d04bd06960d285090a1a18aa1c1ccc51986345468b820b0f920e0a2b9caab0a1717742eb438b96a60e2a17ac8c911962a9c28582f48ae32aac29d8295075915965508245007a0322182c13309ed0a3e14783048a8315b427e84f48a530b0c210851f8042026228ec35d04560f8a0ccc80305f2066455244e382d20b7c2dd44e188fe156c26644bb86ca12ea26dcaad12ea0f62265c7310895120e4c389d8870f2a9c35e83870235117e0928483099503564bd845e818f2a8407b8736811b023406380d5156d135e15583e707b512de01884a885ef284c17b44a58bf20d742e8447386ba0eaa176c2ed0059117e527814a85ef0bdc3af443588620262210c2c30525106e23e857b0b4a0af40988213082b01140b144118c0e1392205c2ed09c1086e2af82190435000e0da804501f200dc02e800285df0a3417743bb856e0eea1eac47d0b650d3655685dd08fe209a0b3c5fb08fe1a02083c2c50aae112a06ec8c112ae041c49b8985020e0374554873f067e0ff4220884312ae282c4ed82c50d42059a19fc9850647282c4e741679552221c4488167067e1292083c6e3154d038e53780e3169e0f2a072ca1d110d03765538985118229bc37185ff15562a8c3cf86db0796255c1ea8aa101ca03744378861020e0d34191822287ab1b8c3a2839a864718cc1728322874b0be40a343978f3e2a8a1b5c47f05250d4649a844101310d3e15a846507c50a4e0a082d505250d3650587f686470d9422f42e984ba014c0d742e78ab20b0a04ccaa1042602640a042e1954e17b4168c6f3046d0a4655482df09ad09d62fe84e304b708dc5564259824e06c43e3423d856a129a10dc15b0b91085600f801909fe1e0c335420f801e0b2a0d0c1a1198605e40bd8c9f15e633120fbcaab15422aa421f894a83eb0b144fc41838a06060a0ebc76d086903860708848831f075c0c741ed92ee20c20e6c2d30699067e221857283370734553414b955a0f345b083aa828f11cc553407d86d601f209ec735042902d604380b48257090c2b2411b8ffe2a9a084c2e90b81038e3548aac8137007400c81c0811f36e44338db680db25845048274807f00fc064406b8c0a0af2032c15f1555013e266804f0321015e1aa83b2801b1b4c5534005954e001416d8aa905da0bac21284210a6e152c29485411426136c18b80570dc61b844958175001a001416d8aa9154e1cec1728a1305da109421082eb0a82136c02b86e30dc205d44ed89e90da21b7c04e89291256106c101867104b2212427186670436099455186a5112a03ac17c83c90fda1ebc0a5400d95461e7c00681490f1a129c338882f056e14ec25b857e801b0014176842508420bac26d879f0c0a0274495841b096a003428e80650795003600284b515421b7c49482e50836221c35282850052190c00685f51555019655581db0975015e550809d000a015c2a58139096a102c5554057800a0b9455382db15520bb4212842105d6150426d873b0a6e106c35e852106ee0e8c1ea8aa305f220143fe87f3013a16dc07780eb15421a94355800d130a089c368805584a60ae4111400d85aa07b411e82ab0266084a002c4250842003455482dd05ae284c553873b09d60b2426d898f132219c400286bd10720f5455187f115421f7402f860d00d61dfa002c421083600345548aa709d60b7421282d714261cec16484db131e2644338809d082201b407184210822106c0068aa905a22a9c27582dd084a0b5c509873b0592136c4c789910ce22614302806d013a274c16287b902360be41ab864d069e07dc2db80ef01d6183409e813300ca023c02a81470eee0a440a080570a3e) (q (ReplayFast.packedGroup 6 0x12e40e646f1955200f421f82950a1a2c2c3bc45c58dc21712374c06110351b4e6ea82a11b811b2e3e781ba86ab32e41aa407b80fa01ea364c79f1559164612e85908cf3340433c46b18d621d32363c46912be1642362c79f0c8d07463da81d0825f04bc3ca43ff955610b41ff46c394161f0a35ac7b70a490c1e50582a313b50a76405829c81672aa421682950d820ed435a80b3060d07466808d090d6207422f9c5f308c2207a360c2950bba018a35dcaab087e020c34f45458bb6151211ecdc104791ae650586ba87ff2aac14a85dd076a018c1ff46798f6a19e2359c7b50f9d05be302816e847b148411e46b199da1eca354c2d909b11a9e505868283932aa414a8291039115fe4408930891f123c2bf43b1955a25d41d843b595560a542ee83b48d3f2aac14a85dd075d1a6e04880f701e51a662208431126913262648aa88d130b144e945f7900612b464f81ce879b0f3455345458fbe17dc2a246799a1206ea2f3c5f30bce2ada1bccaa70dbe0de21f1c22b06b20f8a335c55904b119a6505883e839711fc15e41c5998633140e281cb038109ce2ee83a8841f0d74243820f04e5142e555855904b2142a069c45b01a5165e2cc873b02e2165a085caa915561774216810a868f370c1a34571887e15c232fc35f0e290a3e1478aa88cb706fc408458d94321d1a2bcc57b0de10a9609b820d0549115e38d868885bb073c3358c9e80670a5416e803286c30ad430284650e310d3e658858c847b1f7c2a287731ba9085604e802a839304dc123807480530ad423e862500520b540e484650cca2a820e4caa70dbe1cec1bc8aa2812b07245504029812a00642bc847d047a181415a830915560db411580291556115c23e8605056a0c2400c822b012a0d8432d8215125a1b7c553402988ca0d3c1af8137009a00a4550465b88fa09cc35e801288131024210465182ea13aa20ac0f9082919261d586bd0a850cc635e82f90745073e0e787bb0e021b141984645954e1cec1bc41bb99da06ec68087b28adf161c2b743ff87fe130a1e6c0010e390d560dc87ba84f30d5413c83cc8baf2aac1ac85d68c4b15e427a41f1954a13640f8426183b209820dec4670379188e2348957071517164ab88c31259170e234845b125916d62bd881c8b631d2c36c86248b571cec1d1416582ca1eec38086c50fc116361568cb90e0219ac64f87e0861b0e043da839d193d078e0f1830c87b7111c0bc84490c220f6a087c10f154105ae156816a8a8b37c439745259be21e1a231cdf108c50efe35883be8a431ac46ed44e38c460efa0e8cd2103a106ee69081ba8343068467c44b5834233ea005c1a1001505e60bc8cfa888f05e400544178cd2105a1c0c66919ed073e0e783808563073c223416582ca0e020ebc80503ad0516587814483ff0b4c0ff4015802a0ac2071c0e31559103e5528193060910364c3865a8813156436543cf8cf21d4a1c2c38515510bee1ac82fa8763151455642db8a4a2a8211cca5d079d08564608214846716c4556415982b22a9a08cc119155907b655685fd03b60dd411940f581ea0b6a0c2cc23033a073c0c286b30fe21c9411c4185839e111c0bc8d2b0309067669581cf088e05e40ce83b1030b07b40c243e7927624c21ebc45b0c890c36224830c830b06141eb87bc87b71ef40c2430d861a06121ebccfb0c210f464c78670871f1cec2e442ad82ca111a0b7c13b02dd07b60058cfb0891067661980ff02d505c6122811a82b31fc43cb41458a4216aa085caa915560a541b280b681d32aa414a803281c31434555406f8bba09640ac848d00dd030e09287c68087010c555405b84b2084a021c3e70cdd00065558aa30186042c0218aa506ba0ab40078aa105f61b7c37086e3043e286404e85fd088210fc554823b0002016c1388670800319e424385dd01c20004464840f09b210240b882c50cbd038637086e3043e1e7c33880e10252093c12484c7071e13741ed4043954a0d74156800f15420bec37086e3043e19e42ee804300022324207819d03da2a9415684870dc21b8c10f86df143217f407480011192103c0a284d909c6093c0b8419d89b20a6c55485670c85010e55282ad0bba0d7455086e10dc6087c28c84870dbe01f43cf809d0ce21454070870b045e0f44094824f02d200c4124819d0f8e091404083c9008615ca085c6e10dc6087c138863902150bee2188648855b261427541ed954a2a840f68aab00fa19e41b681d900f507b64c285ba81872a840618651154a12d2061caa50b8a194400780c308b614842e78aaa81870ab45378aa50dbe1944338800109b22da451985c30b6a17140618a190c0e138c0b882c50cbd05c614d809d05f61a6414d809d07ae0adc34d81ed10ba05c4206858c8d37190c5554699955207b436c8aab10820b2a271c67108d21194061883d143224d4132888710b21a942718aa88ca31b843718650896b19e4555436f86de2002165c1410426010414242ad8c0e29bc519874302922a9451a8b6914d6299434d800f15560d741658aa300fa0ab450589db0d3e086425a8aa907e227a434c8469126a24ec00682788d3f29bc552800f06ba181c16582ad14162da4519874313b628d45518a6b14ca14341f889e90d3211a422d89351276003413c469b8e8611d234cc09d0e120adc006868184a60ae4447467f9556) (ReplayFast.packedGroup 6 0x4ec03a826b1d0e3a5c70f828719da1b2c2ed87eb08da1134705801504123b7c7158e3f0d3a11e4345859f0b8234043584069811a2aac08d8aa9154200f4035855f154a203c04e801102b601b44ba8a4f0c0a1e7c239806909b60ec420989ab134e06a444384d3124a18fc38e411b8ca601b203ac25d04161544373406d80da1fc40358aa5023611f4008879f15422aac03a855702da198c12e86550dc2087c36f8295013a182420a8399040e15c419086490df208da03ac01100da1264554406d80d62a9408d813b0af600443cf8aa100ea01ac552811b00221e7c5508aa903aa06bc0b8806c83ab2aa4555806b1542056c552811b0ab200443cf880f002a097402d8a0b130a1cec11383f113b627a400682b903ae08a421b805480eb2aac14a843f02b619ac12e84b900ea16642a88140835f2aac0ad866b08620d642cb411b88fa181415585010af101b63cf86df07da01b439d83d7130a046c11383f10fe62ae20b8caab0dbe0d740d782010e7605c20d7c441086209520b6c01100020562034c06b154212e4552838d0395005618a807d03a9004600881ed0fe2193a008caa515422aac55684a500fa027412e813b0bf201ac0f9816d002220dc00a841500d105b61c6813b0c7a09742bd816d09b2009c02580f7098606ba090c6630f261b8409041ed83da14ac55541ed954a2ab4035863302b62a843c68aab0bba07b40ea86df15560f3c35e835d04aa110410082450741075612e81d48403056c3f7850a833f15740cf407b8b06056c03d813505d10756555835d02b6156433585dd0086016c013828d082a19fa0e5c07d087e08642918136836f2ab41ae829882a713641e741218e6227b4183407589fe197c3ae848b00e9047e09b82cf0242047a035caa500d6203c046c73b06f101be4be82c68033008400f8019086a2a82035c06f00d62aa44f687310ba501ae0378aa500d62aac04681530e620e1c35c849b0ea1054e5508a0b155a2aac398825d063e041c4e7849b0bba0a5436c84150cfd0236552806b155a2aac1ae806f0e621fc4550808d070e0d32046c73104ba054c20a808d06c61bac4be8670811b2aac21f835d0bba0a54360847f0ae60b5404641ab8e76284c3dc41538f22150a037c153036e072c554815303aa2a84555806b155a2a9418a85fd04ba027403e81ab02ba0dbc22d842f05f6049c07783e90c52097c03741ab95560a1c70f81cb15520df46e68d2b1b6e327c0bd84471846073c0bc84490356117455080ff18660e041bf87bd0e561fac236806b0fea054c0ea8e8703723b8475b8e47040211346e08dd50f6e149471584af0d3a19dc2d48e8b0d16167a12fc5610c55054e6e681cb15520df46958db7193e05ec0e7817900d62ab4555835d154a3b8470f834d0c221af415087bd1b821cac6ea87b70a4a38ac257837702a5096639d826c82a70a1c70f8aa906fa37346958db7193e05ec22381cf02f211240d5845d0fd611b45508eb702a6391c12f859e82a711fc0ae85fd06de097404e845b02a60c24077420182ca34ac33c41cb9556072c0db8aa504ba01ac556835d154210fc2ee8519052a159c23f863b0ca1072e0358aad154a04ec18a81cb064a17620e5c1cb0dbe19120e5c06b155a0a2c552813b0c7a16b4555856700d62ab423f82950c762a9418a85fd0396097412c813b0a9e080212cc4ff0bda0962145c06b0a562aaa12cc37306ea2a84199805b004d06de353873b09d6261c0db41ad85ae06b2063c567018e1082104cdcd0bb61c2a0d6c03d0ace0a2c17e406b80d61cec19f406b80d62a941cf849b0e21042e3e8810a80d701ac4c285ba83530c642d140e58446222c234863480d701ac3cf8376811b16941c984ce80d701ac3988aa50c0a04ec19b81a900d61cc45528aab066e284c1648aa1011a06b407241a9955227b425f84e90b16126c4c8867107ce169428382370b862a8410986e4811b2a8421f825d013a0b8c20a86050276153c27b85a501ca0b54115804b05b61aac05a808708ce06a404683b883530d7c32f83c709da129a035c06b1192232c0c38aa5155613fc19b81a9093613aa0d4c6050ba22a8409d854f01ca06a4100c25d1542105404e81410c6e194405a82010412119c2ef406b8e762aac552833700d6126c275406b9542027412e806b01ca11440d4c25903521692228caa10426194434a8ad708a11946550841501310c26302813b0a9e01ac10982050b0e1692072c25d082a01ac04e86050d3613ec0a083090b4a0adc072437188fe0dc2239c4ff08e512866e18dd5094116463f3869089e30d6422d8706866f1a8c19b43e78556140427843d792aa0f9a19bc3371192232c0c3876f139e1a840ba43378d4a0cdc1eb8aa487270b142c54337866e11a449682a70dc6194219bc6a50b222a9201dc03b05a9096612c82c5066e162c2d240f59a2e03d468a41058046008422b4101820204141c9401b8032006c22b43a388fe072c1d1470d876611f430380ac87ab16641ea470b8fbe1f9c11e47038436104e55687690ec61a84209823704651c063b486a110a11bee556879f01a91ac63588dc28de72aac70582870e910e8e39885a50426058c17c83c88473250c11c421b84362aa44f285430d7a1d8c3b789db12fe25f43b586710745086e2a18aa503b60764379849104351bce3b185c8839b))))) (q (q (q (ReplayFast.packedGroup 6 0x41c554843f0aae0a5405183b5023616c401c85ef0626017a083c027154a2aac02e87530d7a041a090c1b90cb1041e3f88120815b1dac1e440a182ba062202ecaad15560d745568aa5004e2aac24385dd075215ec11685fb0276153c12e86930a0602b4109862700b901ee3b585cc804f2aac0138aa5155a1b7c35786870699009e5558aad004e132c554843f00f61a1c08d407b955a1a1c5528aad1556009c2658aa9087e1cc400b8011076a203c5548295087e17744218a0b12ae223c3fc81070db216c418984b0804f2aac556835d004e2aa45568aab087e046c1da8011009711fc2fc83c3078a0f0415d869501f20b52022c1b900f5009e39889ed0b162ab423f8aab004e27b4398858b155a11fc55585dd0fe216942fc87e90d7a0e8c02580450cfe028426c8aa4804f2a9409d85fb069a01f40ec825d0d2602b42818213076e009a0dec26b036106be74581ae8367373422e87e709c5053e71d814e836319dc24241af8cee3a820d4ce2b08e1067e22384488017002c22441719dbe10f20b7cedf04cd05b676f827c82d73b8421e41619dc2099a0aecee104f9055604483a6828b09e4556413f8b1e1c3202cc6d500b1042e0858aa881cb160407241358922051208fc5f7154d046e3608aaa821b18a42f941098ab21a22081c7290aa503ae30d819e811b023455340d98c0606f2069c5610cb5030e1308aa4817f02cc20b40bd8a8a0822059c1cf070102be556879f0296159c1b340a986a60c6a01acaab00320b5414a8567006a117c10680af006a2aac00c82d50ace0a5422f820d0862031c16185e30bc20264059808309de02a407d80fd0add0166355869b08d20162059c60d054902be24d84ed0b66139a045c629163611fc5548567007a057421985dd052a130403f874b02a21064041860f0772022c05f8102812f005c2ee8011003a0d3415f852904261cec35e81ef0c820f2444d876b0b0102562c4829c80ff2aa414a85dd0a1a159c03f4049827617ec23f85dd08621cec50986890a5207bc44d8049017a11a40c18265056e13ca042c28d09b101fe247860c80f705ac3dd406d850211ba00bc017071d01865548aab06ca14342b386bb07fe0b5c30683330185005e00b8061002218cc37d406180221bec2438495002e004417280610436210c4ab8a0b110d018600b82eb081615ec552813b0bf602b4036405f84461dbc447400382b609740014017802e017c4f2873b0ba5017e00b86530022017c36f85a7117e230c3ed405f80c2042402f8aa504ba0184029813b0af60044556879f149e230438685b50122119407540618022005c03d86e30dc2018417b407b8022255c2e2819700c22ab455284910af608b40a382b70ed61db444340758dbe1b5200bc017071d017e0298aa504ba017c552813b042d017e1f98aa500be04ec2fd858902aa0764374405f892e0abc09b401780221bec02f8aa9092212e42bd8aa5027617ec056806d002e072c555406d954a09742fd813b02b615ec0f884d90122025c374811f0cc1018628a87630eca043202fcaa500be00443628aad00c2189c30d8aab04ba014c55484b9007a0b4c2c1843f0cae0a3c26481cb05120cec19c813500f620740d98087080a1612030c0110d8a2ab402f8aa9039a01f4555405f80221b145568aab0b8a09c455484b9087e00f44218957154a04ec2fd825d03960764030848108b2099433e813f062614bc2f7403b955a01b416b8aab0ace0a542168aad06ca177423f87590d3e1b0402f860d0666049401d84d080db0d942b385dd052a11fc31d80b280d72ab41b2827280d32aa414a8642802701fc0f9401180d611f4035857b00262a943028011037a01a409d80ad0dae097455085a50a9e084c02ecaab013a106c17186e507d6021c1e3805d04dd004e035847d00222a94302813b00d2153c035857b0b4a02b4550821300262a84035857b00d21694552813b0c0a02b410986d7078e1b92009caa504ba01a4302806b00da2a82008c0110a36004a036c09d1556106c17180d70b320fac043805d8886161200ac359000a173a009c0110f3e004c550806d155206146dc8011002a293c64f817b00d606e40348e97154a04ec302857b1a56387c619880f0fea05946e687b502f20dfc3de84e3012a391c4bd805d1dbe19245558e0b09fe0a1c21f85d1050211b403a8ced0d9637041048dd51c5638fc34e832d1a021ecc1a4874d0b3e1a2c0f38e9f093e17ac0f5843b0f32006c1ea405d80da2aa402e8aa100d612e4552809d04ba203c00a8069092604ec302857b092219d426c8673015a0adc38181fd010a084c06c85cc80bb01b45528aa1101e0044554806b013a097401e855f002a056c03486050af602bc27f88cb11922aac380843f0a8e14fc18086d7081e017415b822b02c21732057c06b0022003c1198014812b2a9404e825d154201b4554806b0abe056c05780d303621f1c03c860880db004418b801580d22a9403580110f3e2a840368aab154201ac00a8aa9007a01a4552860508fa0af42bd85a5013a034c12e815b052a10fc3bc805d026208ac04382ff06a211a404a406d92be1b7c23e8605057a06bc49688c90c2d0056555806b1a56327c0bd8c3302ca05e40dc87f50f6a0dfc3de84470892077c0348aa502de37341be845d0c0a11f415e8aa10af6169404e80d31c8e) (ReplayFast.packedGroup 6 0x373403d403b82e2008401d416182ba09ac0104045856201140bc86111a0205dc06381d107061fea056c72b0b36028635a87ad02c202b405040b3850e02ca0b0c28700d90286226869d0eaa06c40b0802101410486158812100bd063e1a782ad06a905be757816e82c33abc0b040219d5e00820c3ce8b094505fe6e1852082d73adc0b541719d6e05c20bec7eb035105ce14081a882cb1fac236415b88c611b209dc7eb08dd02ce231846e80c302cc1bf403f807e2a82003c00700c1009e09d8026827f06b4554413b808a0c32098c1df036504963de81e30365048e35281178bf2188c1c5822b08ca19b444341158e720f8a089c5bd15590116022805e80932a940998193009207ca086c5670585041e35286c6820b1ff455c41038e821c5a053c6a1014d04063cc80ec81e7387c143856a81e325ec18840ed9c3e1bca071caad07962d941d940898562073c0bc80b306fe1ef411e87df0112063a063c0b31a1102fe3a6838303c9009e365839d0706327c01340b19c3e0a1c0d340af824a1382056c2870df9025e28a87e4812b158426384cd016214440a04093889e10a4213408b8e76277c50189d281130414080814280ff37343de872b0e161f7c38b80f5065501ee2508e1280f33a3403c404b9d5e012a03cce97093a3a6c758816f031205cc0b6406b942625ec4f3825680c337342c881a280bf0ac416e405b955a23241fd4057896a1842029c1370cbe1dea025c1b109f100ce0198aa8809301e4124403b82da062201ac55b065213d2013c0bf0e2d008675b8344802f3abc19a4011918213fc1a64003802211f4001801109361d3a008c08d154a203c001801107f2000c00886690d4a2aac00b80210f3e093c18582c3003a084c0b1825d1549008600180110cd21a945558017155a0074010857b154a04ec12e869b1039008600180111086255c505888f0cd2009c00b8021155a2aac552807d002e000c505843106ca01fc04b873b0211008601085c514161a0c4218957111e1d140c3867d0546120c2068935058a080c0918112804311d422581170afe048c08a885f03ee08440fa4003811a000c24d847d09d5000e010800308ca03e441640039556000c00888c1006a02ac37186e102ea004400188c1002e1e7c5558297004200ec0788aa480771cec20440358042000c3cf801111822aac00b80351556005c00e8099003e008404a85fb154900d602480950c0e139401a803a8093007c28f403b80a616243cf8011012a0a4c30380230dda016c39d898f132219c41d240358a522b8c0be817f05b60dec16a808309660cca010c0030f3e004401d802102b615640248037036a18fc01a40218022255c5558003118211143cf802101f2190401a4021800600ec0104049802223044ab8017155611143cf82e70ab215ec29480990a76208c09f403583de02a44ab8a1311121cec0564021802223044ab8aab088a1e7c00b802105aa01245748035002e2aac00889571182111401082d50f3e012450e85750b0e012c008879f00922874294873b021100d65548035015e1b6c03d404b8a76178c2f085b309ca18ac4c789910c0e29b453380cf0ce20aec0448937056e250c4478253044a1e82024c8c112ae008416a80490095008600f802100320d42025c529058a1cec2e9404989ca2a943038368807700444ab8aab00062304222804b0022255c55580031182111401d80f90c8207bc054879f00922874447883b07421b8c370805680930044001895700be2aac013803b01f21bd41218017021a01840248aa480bf1b6c03d84ea80af05d4333403b8022005c001803b0b0e28744608957155617742228529018e0b140848aa90baa1d1403d8049154900ee46089571556007422285a50131000e0018aad00ae2aac001858900762ab202dc4c3101a050202bc1ef06860d040298aab08ca0ad407c86f501da090412182630bce168201dc3710bf21bdc23282b50a3a024c16a4003802e009c01d815b15562ab400e855900b6015c0018aa480af2ab42ac857b0022255c2ee8421154a0974116809101e60adc35285cc8097012c0018aa48097005c55585590bba14a201dcaad009600ec7238e0b004e327c0bd8c3302ca05e40dc87f50f6a0dfc0cf8d2b0f7a077c0d982811d6e005c1358e9715563a1c0088aa500d613fc1a682a10412017c21f8db71b82015a02fc0110076171400b8aab154a01ac45f818712ae017c50981ef113623d4447405f955a2aac00b805e80972aa4555843f00220d742cc804b076901ae556825d12ae111439d841500bf177429482c50ba5015e2e08e1307dd00ee55680271556005c01d8aab002e2a94556806b0c52012201dcaa9011600ea028c25100ad009e0138011002e017c02888c115561e7c3ae8aa9052a10fc1ee80dd08fa155c07183fd0cba021c1d6407b854e05d202ec5c50db605d2028c0171556017c5548295087e009c3cf801111821fc4081847d0af62a9412e805d05a60aa41d0805100ea07fc208813080bb00444ab8aa5004e1e7c3f881030af611f411f805d020e15ec11682b700f5041e3768407056e01ea081c02700ba13aa071c8c10dc2000407140a39076179202fc027020601763cf866302b21b840ba4027804e1fc43274027804e203c552402795562ab41ae8aad155600444ab805d1086005c01384870bba)) (q (ReplayFast.packedGroup 6 0xdc02e8aa71426027424885fb16920be4007819112fe25f43388aab094a06dc1e785470a6a20e41db840f09b2084c25b402d805a048c0b140379556003c553805d062e00e42ac8a130922200c17c835d0bba0b9c07b804101d601f41ae82f9013a030c24885fb00a6013409b83e907ca0ef4115846709aa150401b81c30a961e240af404182c61a940208116807327b401c861e809b0be4553809d018617ec40181fb0c2a076c026405d80520172023c5fb154e200c17c86f708ca027440482b5008e1474555405d892217ec5538b4910060be4007809d0186018c555807d0b8a01a417b83cf0bba1af402e867b036e151c2a485350c4e149c1db81af026e05cc01684770e42078405a406992ae1b8c26f88f51259018e31982fb155501762e288050ffa2d24460823b0db605d44a1893b0da2030201ec6010c6612442fd807d0bba10c41b284bb026a024c0c185590afa14a4146851305da1362007caa700c6003c55684ff04662aa4509873b0ace01744e787f91322263c338871d007a2aaa031caab06ba003a02ec05d154900f61228aa9007a003c42384a9071203da02ecaab154e018c0078aad09fe08cc3cf805d155200f439d843f0a1a0a44052854b06be197c0e481490272062c14b83d11071018e555835d001d0176555800f155210fc27f8aa706ba0d6c1af8aad046607243cf8039052d016e09785c6801f003c552405980ba13aa013caa7000632c441980ff186634ac6768026809b027417c81c70c9900e6553819f0ca9003e00786f11555006e553804d0331003e5538003001e1cec00d8dcd15522aac21f8e0b030a36e46588d2b06460cfc1c785d3011a11d424d8aad1d0e0b1461982950bba0ed408d86d9069e05946808ced075216c405b84570c22155401c842508ba1ef403f85631c8e1cac0798e1f02fa07743a881710f221eb43f886d2801f2aa4555800f155a1aec3a981d904320382019caa70f3e28644ba82710c0a0ec426d805b044e29ac46582370c721454350871d001a03943f98538801f2a9c0018cb11846048402f879f003637345548aab087e382c6dc8d2b001e2a9c001879f0036286455586470c0a027401983cd0fe21fcc39d80768067293c553827112e61e7c50c83b109b6016c1108a6b1356232c11b86390a2a1a8436e858d0e3a00343bb8953023a1fcc0a2400f9d0e155c23e800f19da184409287bd0e5600cc5548aab052a074a019ce4700d230cc41980ff0066327c1738089004e166c059844d00b203cc2cc86050d3a115c2e887ad038205e40fc810102d5016641585c501b900ce5548295154e1e7c50c843f045e0a0c32a82f90ce218e441e875d00b2041c01c823080372a9c0018cb1155233b40d08aab00660d3421f8aad023611fc2ee826b052a018c39d8e971b9a382c6dc8d2b071e02342e98e8718660b1461180ff069e042c118834b0c22391c04d801b0f7a04940ae80ac80c700cc5568aa915560d3435d81d904321432019caa9155610fc553879f0066181404e80a3154e000c658803318462aac0348833013a1814554843f0b320a1c695812100be33b430887bd024a09ac14a8e471d2e37347058db90aae018c70f84d7104207040ae859b041203cc34e832d01aa2a9c00180331846017c6588121155233b43088d2b024a2aac1438e0b00d2018c70f88210f7a20cc21f8599013a181426b81c102ba08240798e470d3a0cb423e80ff18663a5c6e68db900d6021c64f850d03f214dc03d81af02f2115c215810100f10356743800f0eaa012c2c981790f5a0b0422b40a3871e13ac24d898f1322179433884d707420bcc086821280d32a9c3cf833d05c1018e23e8aa90aae255c55386db15560a543cf843f0b8a05d42d983af00c6020c0348231016e00e410c82650292028a034caa70f3e181404380d4801f2aac554855700d210fc2fd800f0d76046c25e86a901d1021e5558aa90aae01a400786bb097a136416c850c80ef135c5548489154e1e7c21f800f092201f4289807705be086426c812d06ae084c3e240779552122428980eb0922157c01e843f0a9a15dc2b68077154e0034122824107921e8c0af880508a61b3c55b8157060501de0c6807706f6021c1c8403395560444553873b0b9200ca088caa9052a074a019caa70e761e7c554843f0ba613ac162898f132200cc33883a1048a159412582db010604fc38240a98e3e00642ee8420814f284c053811080732aa401c80a902a106be2818304835b0e1448f83ba835305e42c941a7834a069a01dce9704d600ea0d3c5950c4a04cc40b4173813a0b8a074c5dd0cba03a424640219c8e117405e81730ad60082083c265020e222a010c44d004103de07c80f70841063e3a786850b7e1cec225886f0b8a0e6c36140c780be32c41a580c6817f32c40c780be834728dc311892c833f1b843718174818f031c2f487a4831f03fc20f4187837e1f1a0bcce1f050e1eaa06ec0dd043d00d622a803482d706bc0bc415b9b9a176c0ad407f8f7a01fa081c1c5000d005e366801680ff0824081807e801712d40054121824212d20b2c18f0969057635981ba82b737340ad81650fce166a010c47b0d3a1d540b5802102ba06220bcc18704d6012a0b8ce87050e387c058817082ef2614388403b8eaa06c401d41719c4e1a340b0c1af037a05ac0b0818880f7) (ReplayFast.packedGroup 6 0x25a008c047155a2a8c3cf8aa1013a009c22d80130b1e0eac1d9849b0c0e1804018814d004604cc555801505ce188435689830ce20e841228021154210c40078155074e1afc008803f01921adc0d2821d035a13ca010c84f00420be42fa840f05e215b410240358f3e116c01984ab02e900ce17c8803042900c60238aad15461e7c01380130766181c04e8aab08b6006408a4013955a1e7c04e845b09fe232446088cb1256010c17a8aab0a2a1e6c3e987e505f20f7c550809d05e203ec0b9845b002a18843168aad0c0a0fdc384807303260fa40af82cd0062004c29e8533081e01c4187803280271bfc0094031824e092429e87c6804f011c5528025955a014429d8397004a09141d086df004e16dc17c873b0791009e5508aad15560e5c12283a10dbe090422d80150c4218b455184310ab2175c093802700a60a0a013caa1155610c42eb8127155a0e5c12283a10dbe090422d80150c4218b41ac855900622aac5508aa3048a090421885d7004e049c5508aad072e0e8436f845b002a1884316855902d2014c256847d0069009e0938aad072e0e8436f845b002a1884316855900a6049c5508aad072e0e8437184310ab202741e48027064e1cd413a80350f8e01cc12380db09dd00c63ce828505f202e41e4860b064e061c0324025955a2a84555853b00a22a8c22d80150c4218b42188559013a001438f85d7024e01640b480310b960094065819501be06fc03985f10fa90166555853b154210c438f85d7024e0bbc310862d06b216642ac845b00b2020c2898247006a092404a82830a36145c17c87d480b314ec5508aab08621c7c2eb81270c4218b41ac85990ab216bc30586130192033c14d83e90c5606fc04a853d0a5a1f1c0698655063a248c1e9405385f205cc2984051949e2a8a027c559155619bc05d8394809b0b9c55540498b1e052c1d9849b0c0e069a023caa100022a8a002c005154901160288aac8087200c25582d08083230455640358ab2049c3e380810491009e24d82e68007000c5504021954e2604325401d8b562a9a008c4310199000e0018aa680032a94555801106ba18c4555801106ba2a9c001800f000202340d585dd008611fc7438287013a17f470f804d1c1632c46198165069e03fc39d8d2b1b9a08d412c8c9f13d200742ff84750ea2051c1988ced18460a846808057008a201402481250412056c016807b01e602c471381dd02c205c40a78e47087610bc314861d020500760008aa70006003c12c82c5009a08d41be8dcd155600441ae808d03561774021847f1d0e0a1c70f8e0b196230cc1a7800b02ca34ac74b826b057e03dc00e85dd06ba02742fe807d083a10bc314861d01de210431782cb07ca09340578136803b007455384eb0f3e28dc4c8898f0ce20e840d180ab0c8100763a8861105421ef40ef802080232a9c000800f00a6063c55380031962003c000808d1866013c0298c23033a016c723816501fe34ac74b826b008e3a1c02e8c9f00c2009c3de83bf00d22a9c02d847f15561cec00880410e3e11ac1978243048200d2008caa700020234026805300b61cec509810912ae059c5558047003a084c2fd847f0bba0d4402c85290022024403a84430872035c12681e900c501a62df804902fe382c555837d04b202844388db7068d018e2ad859480bb2a9c3f8805b02ce013c5558047003a084c23f873b00ba023417c809d0d1d01761e486bd0ea1011e553800f000211fc39d83110f7201bc4bf8a1d0ce2011c0a3405b954e000c0078001011a014c611819d1c8e013c7058aab196230cc0b280ff1a5637341be823503560964509818f08ba327c7438e97003a018413580270f7a176c050859b0f62023c2b48ced028607e2029c04d084a2aac20e8423009e255c02940598bba059c1c7836a80a700045538259058a06ac23f85dd011a00641a6801d057e03dc165828509b21a9414682b2809f2a9c0008059000201342dc8aab154e003c078879f0e7613ac12c8991131e0b1433887d3015101365558aa70002003c39d85dd08fe17f4284835d05f60fd407884eb04b226444c782c5058619c407b81a310721bd2024cd0101fe2a9c0018d2b19da02fa000caa70e76000201ec34f023e30ca00fc57701b100065538001028e1b8c370800f05ee121c2fe8001155601f41ae85dd041e010c35e83c9095a09142ac803d003e049c02782ef0a2501061bc8664807b2aac10986bd0bba0f24122871f095219fc018808480030004555401b817a1dcc3ef40018002006c1b68152806f24ec42b402d9432003c68a8d1701ea1f24112840101ca1a9427d40019556010401e8aa7100612441ae85dd0bfa000413b807d05f2027406180371432156417380f70a8e15241db802d026d0106553800f0ca600da000c03d094a1244553803700020f3432a82450ab20104553800f0ca600da020c2e7008205a43e080e68083091403e82f9013a030c2fe87cb00a500f60078aa712ae00dc4218265112e225414f87670d4a286440287fd10060be42fd849100822aac2ee803d036e02741ae85270086012430c403d954e003c3fe8805006e286414f876712ae210c1328895112e0104000803d032d01064b9823904f6016a01bcaab008200dc02e8aa7142612442fd880305f20d7425282e7036e0f3c10985470a920edc01684d88083))) (q (q (ReplayFast.packedGroup 5 0x2a9c364819b001e0ae455c825312760eec49a84ff07c218145524009954e1b2400e86e100321cec00783ab0dde11cc01389250ba20f8402981410b3a0eea003caa70e76003c00c86d10d9200340048036800b0004553803b1b9a34ac0018cb10002009455380570f7a200c6198aa101fe308c1a58d01018e00bc2ed800b02622a9440282f9001e00cc135873b0d920034743837d050e02743028005007200647238c9f0da209fc4f48e0b041204ec226803701e633b434e804900f605e400a816b1d2e03b40168051000e01543b08cc4807700642754037954e1b240078041006224ec02240179c162aac143806c802b11ec2158033002a3a1c00b402b80560004551402b954e00642754025954e1b2401e401980560064338801b8036003c551401b804a2a8470f804f193e05ec07f80331d0e2a946808aab1c160a1c0218aa319da013401e83770c221554695801d0742308c3fa8c33005e1cec3de83db009220143f983bf02fe208400d80f303ba00ec006803680773a5c135836100f600ea01bc697008e0fc40088037028900ee058803b0eaa00440258e470351013e0278aa2804b255c020893700b224ec4a1802500222a8c3648113003a0024045810480b3003c5514049800602fc550403d800600f200ac049002a05ba029c003014e2ab2028c001044d013e0ac8aac809301240c4404d99da2a8c0018cb10341003e0078aa0809300540b6401380262ab201cc0391559011e0bb8aac80870e5c556403f85c22ab2004c009155900d609e8aac80670c5c556403184762ab2015c98f1559009e4648aac804b065c556402394922ab2010ca4b155900664c88aac802b00045514013900a08a2000c001154100465538005954200145568001154500165508005155610c4008863306ca143a008caab06b22a845558013154a2a8c3cf802515461e7c0098011002a2404071401595562a84002801908622a8c3cf8021083a008c00a8aa108621e7c20e802308fa004c008804d0132013c48084e4804b116c01283ab004e1c7c01980350dc21312013caab00261e7c01283b30c0e0eac24d84f104660b9a011caa10022027c07c864107421b7c01582f90e760f22010c00515562a8422d85ce803318b423085ce802b2a8455584311546033c07e80fb08fa006455280130022001422d85cf0c4200542ac826f058610842988067018a060413440158f3e003c52782390d5a0f640718049130623ec5368a6711ee19c41d087d904c9004e55084ff000a2aac218850f0c662a940098aa280232a94013845b1542011c5568aa30f3e004401980150dc2232c0aa84c501a1005601a83ab1192) (ReplayFast.packedGroup 3 0x1cec00c800d0da204644d58680804b00ac0058e0b1a56000c6588c2300be015c3de8aa1154e0004364801b001e004401f88331866340407f80c7005e082400380f30d3a0074743837d1b9a0ac41ed845d002e113401c8c9f001205e41358014800f00ac0078001002200c44a18006803b003c0008033154d006e0008aa70dc6006a005c0111c8d002655080ff184634ac03d8ced009100165538a130e76007400080050016002200ec53f0ff1002e5538011003213aa004caa70e76000436483c9048a066c509800f00660424161800d1542006438f86d1000e1f2c004853b004614a415c800b0d32100c5148aac8017)) (q (ReplayFast.packedGroup 2 0x1b245508e0b0056002c008803f186620cc07f80c7005e082400b844d000e03cc34e80090002006c006825b09fe001c5508aa7005600742ac800502562a9474b847d003e181401a82c30252092427e84dd021e0f82004c039193e00240bc85050029003600080251d2e2a9c364858f004600840098a19001e) (q (ReplayFast.packedGroup 1 0xac0148aa48003000418540058d9200060008aa280072aac00e8e87001e0df46e68d2b0006308c02f82b107b6117465880570f7a340400d8001154e) (ReplayFast.packedGroup 0 0x154e2a8c002800700022a8c552800306c22aaa003caa30006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800081084000040800010000000000000a0008000000410200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800081084000040800010000000000000a0008000000410200084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800081084000040800010000000000000a0008000000410200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 52, 58, 87, 101, 103, 156, 175, 182, 202, 207, 212, 219, 235, 250] 0x4000800081084000040800010000000000000a0008000000410200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j16.mp hpred)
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
