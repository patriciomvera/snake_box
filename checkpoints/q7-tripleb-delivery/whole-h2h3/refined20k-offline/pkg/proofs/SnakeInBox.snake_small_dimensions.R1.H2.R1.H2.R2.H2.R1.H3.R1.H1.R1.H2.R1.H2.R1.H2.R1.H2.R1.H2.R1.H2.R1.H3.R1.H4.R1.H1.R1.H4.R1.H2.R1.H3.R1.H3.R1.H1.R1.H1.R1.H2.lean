import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xd219422825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc9d8c240)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21b43282d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10f18d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xea1942a845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021f43d86d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd8daa248)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1d439863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb9d6c236)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf0dda256)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635c69893)) (.fork (leaf 0xee1a433847) (leaf 0x131832))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744681d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e43b869) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd1d9c244)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe95cb252)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f89d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4778e9)) (.fork (leaf 0x15226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b724c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea39452865)) (.fork (leaf 0x1e61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc2d7e23c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x610a212422843084)) (.fork (leaf 0x110197) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf95eb25a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744d88d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcdd94242)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe6dc6250)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x20238440861)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23bc758af)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdc5b124a)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11d88a)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf4de2258)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b235462895)) (.fork (leaf 0xce18c23827) (leaf 0x10760740c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd55a3246)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x10616f) (leaf 0x139842))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb5d64234)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1a626c49883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822844e891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19626c45883) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12781e)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc658523e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4e89b) (leaf 0x160eba572))) (.fork (.fork (leaf 0xda19431825) (leaf 0xfc5f13e0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xcbd9031e)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1da1b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1288a0)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10e1ed)) (.fork (leaf 0x1021fc3b86f) (leaf 0x142854))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12589a)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2644b893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12c828)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde19c31827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e42c839) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc214427811) (leaf 0x123816)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11a804)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a22c448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe05b924c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de39c71867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xc4581300)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfb5ef25c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a473869)) (.fork (leaf 0xee1cc33837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x122814)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738e3)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12223c46889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1de3ac7386f)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdd5b324a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e61ec39863) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf75e725a)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea35462855)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2844f88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124818)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021c437851) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb7d68236)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x10ea1b)) (.fork (leaf 0x16a2744a893) (leaf 0x148860))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xeedd63aa)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1b43584d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1c22844e821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc7d8830e)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x19222424809)) (.fork (leaf 0x1b62744d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x10f1cb)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21d432835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xcad8e240)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b43282d) (leaf 0x13683c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe45c1380)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xa213c2684b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc778bf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xf1ddc256)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021e43a839) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd259d338)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0xde19c2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb2d5e2ba)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16228448889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xdfdb824c)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc357f2fc)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12e8ac)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635469893)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xced96242)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac728e3)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11318f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe75c7250)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21e434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xda1ac32863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14624c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbfd782ee)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf5de4258)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ce19c31827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2844f897) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd5da4346)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb6d66234)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x14227448821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e634c59873)) (.fork (leaf 0x13a2444688b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe25bd24e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de39c63867)) (.fork (leaf 0xf21d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc758723e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d81b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xea19431845) (leaf 0xfcdf23e2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x121892)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1da1b42682d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xba16c2a853)) (.fork (leaf 0x1be27c4781f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1131ed)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdbdb024a)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5)) (.fork (leaf 0x1ae2644b893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf3de0258)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3646a855)) (.fork (leaf 0xee19c31847) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd45a1246)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb4d62234)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16625449883) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c22844e899) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe0dba24c)) (leaf 0x3703e0600b916c2d054038)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x11f80e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d893) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd219431845) (leaf 0xfbdf025c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 7 (by decide))⟩,(low h 92 [91, 90, 96, 84, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635c69853)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd0d9a244)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb0d5a2b2)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x129822)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239434865)) (.fork (leaf 0x14227c4e899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15224444809) (leaf 0x143856))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12681c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec39833) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x79072)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf85e925a)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce19c23827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba15426845)) (.fork (leaf 0x17e2844f81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10317b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd7da8248)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb8d6a236)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1aa2d44a893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12b8a6)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be36c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x16629c51883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xea1cc32855) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x120810)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfedf625e)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10d1cb)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc2a835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xca58d240)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43284d) (leaf 0x115623444))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4d88f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd95ab248)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf15db256)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e43b839) (leaf 0x140850))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd1d9c336)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb255d2b8)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a224446889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe9dcc252)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x110619430))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f89d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4778b1)) (.fork (leaf 0x19226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xdf5b736c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x115197) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12e82c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc33837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xce595242)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe21bc2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c728e3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x11018f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe6dc638a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd219c32863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23bc738af)) (.fork (leaf 0x18622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdc5b1360)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1e61dc39863) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbf57723a)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf55e3258)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce19c31847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4d897) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd5da4246)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce394718c3)) (.fork (leaf 0x10a16f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb6565234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xeddd4254)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c22844e891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e638c59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12789e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc6d8623e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xfcdf225c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d432845) (leaf 0x130830))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1942a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x121812)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1b42682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e27c4781f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10f1ed)) (.fork (leaf 0x1021fc3785f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdb5af24a)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbd5732e4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023e478881)) (.fork (leaf 0x16e2644b893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ce1bc33863) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x123896)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb4561234)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a824)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844e899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe05b9370)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc4d82302)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11620c05803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xfb5ef3dc)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c64869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122894)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc838e)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61bc3686b) (leaf 0x134838))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdd5b3364)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc157b2f4)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf7de825a)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ce1dc33847) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c437831) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb8569236)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12b826)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43582d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16629451883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc8589310)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba1340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfe5f525e)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d432835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcb58f240)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1942682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x128820)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd219c32829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba16c2684b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12581a)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1d639c71863)) (.fork (leaf 0xf61d439863) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbc5712e0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2744a815) (leaf 0x149862))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf25dd256)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba35469855)) (.fork (leaf 0x1ce1a433827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021e434839) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd2d9e33a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1141df)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb355f2bc)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a228448889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023c4748b1)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdfdb836e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644b889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfadee25c)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744a88d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc39837) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcf597242)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728e3)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11518f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xea1cc32863)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1de3ac738af)) (.fork (leaf 0x18624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdcdb2362)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3a472865)) (.fork (leaf 0xf61cc31833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc05792f0)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12d8aa)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4b81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd65a5348)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021c437869) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11b806)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2644a893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee5d53a8)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be3746d8cb)) (.fork (leaf 0xda1ac3282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da394568a5)) (.fork (leaf 0x1822844e821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15222414809)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x12f82e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae35469853)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21dc39867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcd593242)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe65c5388)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d21c434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdbdb035e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61dc39863) (leaf 0x13b846))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11d80a)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf45e1258)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd4da2246)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x10416f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb5563234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xecdd2254)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43584d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1422744c821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19623c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe0dba372)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f88e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xfbdf03de)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744a81d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1de3b4758cb)) (.fork (leaf 0x106a0b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd159b244)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb155b2b4)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224446889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1298a2)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4e891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x114a27)) (.fork (leaf 0x19224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da39462865)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2102202402803004)) (.fork (leaf 0x10d197) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf8dea25a)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda19426845)) (.fork (leaf 0x1be2844f81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x104a07) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd85a9248)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x13a844))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb956b236)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f4768bd)) (.fork (leaf 0x16a2744c895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf05d9256)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe3dc024e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc32835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x120890)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xfedf63ea)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe42157c7270e4a05d2150c82105410ab63c685f10c4d0aae3c687af0be21de2151c8c1135623da150c81f02e90a6e36189d6852327740f684ff09d50a3e3d78778851b276c1458a43061d0a2e18989da850f139c4ee4285858e0b040b9428388221064036844502ed09fe0a3822c84fb060c343867e84f7216c543885884f326ac405885284ef2324465817484df225444d89e884bf218c12f42699112221c4f4426387460e2c130c345068e05ca0afc15f1086097e433817884bb1a94465867e84b31b9453c86de84ab0404081817684a3267c4c784ea848f20244068174848708b4513822882bf20fc0af8842847b0cfc19d817283770b2c0dd423b86860d040b9422186320c7c0bb421f9cfa3a320d0c1a11979086e0d08cba8433068465c4215834232da106c1a1196906460c88bd4841306445e9420783222f420fcc191179d07c60c88bcc8327064c5e341e783262f120f2c1931785078e0c98bc083c3064c5df4195832a2ea20efc195174d07760ca8ba483b306545d141d7832a2e820eac00b1731074e0d58b4283a306ac5a041cd83562cfa0e5c1ab167907260698b20834b069458841c7834a2c3a0d3c1a7160506c60d38b0083332bcc0d8819915c907160d88ae08383273c3ed41bf939e1a520dec9d30bb906ee1cd838a83731a7c37141b78dd21a3436441b5830216f440a85b4835b03dc4ea41a9999e1f9c66841a199620004659402f93aa03cc01780f8833f2334467817480770bc401d82f88337275c3648a670d8d065e58c85c7163506565ce8183173d064e5dd8bbd0d5506465e48187179503965c48b8714322d7206ecb7101ca2dca005c00b17062dc45b980e7001606740d58b8301ba2ccc5a18b55001606ac0698b8301ba2e145b48b6b16ba2d445a081b51661039e5a38a17169103765b98b7116522834595400b836e03740d58b45033a2cdc0d48b27034a2c5c0738193032a065c0cd819100163a2c7448aa68017002c55a419183222b0a0cdc19f1599065e0cd8ada832b065c575419383262bea073c1a1161103760d5819d01a606940d38b5916b62d1c5a48b4316662cd45948b2b16462c4458180e7033206545718ae515be2b4c06e8ad081cf2bcc5768aef01ce06b20dbc1ab033a034c5b68b6f16ba06cc5aa8b43166a06d65908b19140e2c6a0d9cb5d168e284c5a441b183622b3c0bf8ad08363065456941ad8c8227520d5cb39030a2cea0cec0d303522c92069c1ab035a06740cc819515ea2bdc5778ae315ca2b7c56980d315a106b60d38b048357069458941a98352069c0d08b068353069458a41a795fa000c57f41a59616060458641a18326067457c4193832e064c57441978336065c56c419b833e066c565419f833e06847448e87154906860058ab2833f0644560419d832606645734193832e064c56b41978336065c564419b833606747438e85154506760058ab08337064455f41998326065456a4193832e064c5634197832e06647428e83154106660058aae832f064455e419583262b140ca81971d0239fc54e419780162aaa0cac1911571064e0c981951d063a0454f419580162ab20c9cabb0323274455b400b939a2aa2004c00914ca002a0c7c00914c6002a0c6c00914c2002a0c5c00914be002a0c4c00914a2002a003c0091476002a002c00513f2001a0c3c00513ee001a0c2c00513ea001a001c00513e6001a000c00113e2000a0c1c00113de000a0c0c00113da000a0bfc00113d6000a0bcc9d3139e27920bbc9d1139a278a0bac9cf13a627820b9c9cd13a2277a0b8c9c7001505b64e1800a82d7259c005416992ca002a0b3c963001505963fb800682c71fd400341618fe6001a0afc7f1000d05763f7800682b71fb400341598fd6001a0abc7e9000d05563e88002829f1f3400141498f96000a0a1c7c7001504fe35b800682771ad400341398d66001a09ac6b1000d04ce3578006825b1ab400341298cfa000a093c5e9000d04962f380068247179400341218b66000a08fc5af000504762d380068237169400341118b46001a078c5a1000d03be2cf800681db167400340eb8b36001a070c599000d037e2b8800281bb15a400140d38ace000a068c0070aca0012067c0070ac60012066c0070ac20012065c0070abe0012064c0070aba0012063c0070ab60012059c0030ab20002058c0030aae0002057c0030aaa0002056c0030aa60002055c0030aa20002054c0030a9e0002053c54b001102962a480088147151400440a18a82002204bc5210011025625b8008812712d4004408d857a0012041c2bb0009020615b800480fb0ac4002407b855e001203cc2ad000901de155800480eb0a0c000407384f60022038c16d000901be0b5800480db059c002406b82ca0012034c1610009019e0af800480cb0484000406381660012030c0b10009017e057800480bb02b4002404981520012023c0a50009010e051800480830284002403d80d6001201dc069000900de03280048063018c002402f80c20012016c05f000900ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x33a2103c43319ed07e60fc820703523362103c43519cd07e62198cf483cb07940fc81a919ad07e621a8ce483cb10cc67941e383c607940d48cd483cb10d467141e3886633c20d0c1a103c6114c65041e3886e32ba0ecc21b03b2114c64f41d9886e32b20e5c2190396114c64e41cb886e32aa0e3c215038e114c64d41c7886e32a20e2c1c5040e02f45d981e4838b2f5c5ee41b1836207e40f181d9176106c65eb8bda832f072c2128197038e06c40e284388783228c4ea83c113b506ce27f850d03650eee0c0809d077504ae0c1817b029a04aa282c1810b6e16d2205c6e9081501fe0c0808500fd101e1d18406881b275c376840c89d7060405b809d00fd0f261e489dc8707051c1c143738bee0dca0dbc1b713ad09760c1825c836b182c38c81b48013126c00483b50a6e1532273c62914d618ba07dc9dd09d6293c27340f781ee03ea05ac1850169140627589dc89c7138c4ee44ed89da277227cc6cb13ad13a600087d2831b06344db44e5800a1fe20c7c18f0a85135e0c285ea837b027c0de428980020a22265c0030b55131e0c1812a898b061c35d44c1830201fa25ec17f00650afe00282be82df061c0b744bb830619fa140c00705010c3618689da89731b1c4eb44b78d92275a25ac6c313ad12ce0c789c0862b0c544ed430b8616276a258c009139112be4bb89dc895b26044ee44ab92fa2772253c97913b903d607a89d481e703cc4ea44a389ca2772250c65513a9121e0c085b483bb19644ea41cd8ca227520d3c65313a9039e004854c817b077405e8b9101ca2e1c5c48b930cca2dcc5bb8b61034e2d1c3008b48817b121c0e68b7316e2039c0e68b71090e02f40d38b631696072c2128197038e06c421c81c515ba27f456f40e796ba2d8407381a6817b2d1c05e8b4886df1e341b7449f93ba26b439183f684f30aa413c4499818a030c0b944958f161714315449398161bc4606449188ea12244ab8932891b0f640b940f981f227520dcc6e903710ce612c83390dda05e221cc43915e107360e68b7a86db0db4728448b86da393a243c1cd16f9065e0cb8b1c884b10945964485929e24ca240c2c313b508161008a21040911f671589591c5911ee69183211a4911de62d875b18b911c66b888691ae51156002817688a7325c3d98c9488a331a46358c5b18ba313c51c8c46889f0e245088392889b1ebc3ba444985f210f64fd82f488770984277432d93b60b0c1db83e686230a74285841083ab219443089e883a30a64222841483930a7427e84108367202c4be41ab8d521b6a0cec14106f1065618889da83270f5423a8410832305fc2b940dd902a20440ba40d39a460cb4692400b887610f40c88193034a2ee40ca81d10392002c069819d03562e645c38b9b168e06cc06e8b491712183c58d40dd96422cd406e8b49168e2e245c38b291656038c31989d481bb2d0c5988b4116ae2da406e8b7e839307245a881d501ca2d920e8c1d501ca07445b48b8100162e6a21ecbd717c110ee5f98be283bf2f5c5ef41a583be10ec0e68b81034a07445b5443b972e07345bd8b7116e62e545c48a1b170d07360d28b6716ca06cc0d3c199169906960cc81c916a506660e6843b087a06940d38439033110f60cb8b1e88771094597443988722754577858915d910e6576805b15dd10de6518007194910d666e800519bd10ce67582cf19d90ef621989d51b560ef46d644339b56228c6d644299c421224711436d86da39342808e4a86db0db44ee44279cda063c73741d39cea002473b41d183922d5c0e98425033a2cca0e4c1d1084e065c0e44427884a2cc212bcc5b04ae3172212cb29013e2caa211cb87171219d43378178883f15e4313441b830a05da206c57b0d95102e34f86e08593000416482930511101e1d285c10c55100e6ff844f1c01100649f893087fb1aac04f875304490ce636d812d0dbd0cce19c833302ed0fde4ee8977151a25fa1f8c041008e07fa1f7c4e913b90f9e4ed822102ee013c14643e593ba26ac460897687c71b144eb439d93aa194c1ce83e18cbe05e21e5c1e903d605ca1e3c2f9007610642088083078d0f264c588b113010f1e0368176878b1e444eb43c388de11e44f343bb83d601fa1dcc445088e05da1d6c9db06220c5450088a313a90ea64218a8510890e764ea8653024619421c2c22105e50e0e118822a80cf08941148067070308cc0bb437d9bfe2434700437b90e621d40bc437983fe2814101405b80b6276a1b9c5bb0c4d0dbe392877686cb1e341b2436d9c96264472643678f1a1dda1b2c5f10f5e1de21afc90f122a27a21acc8c5118605d2187c30f13b50d5e6088c2686ab316c11b8c5c86a71f941a8c85d14da215a07dc0fb13a90d061ea8290866f11544f343358d1219fa0c5ce35031638da198cdff1c02246c48e817881fb275413880fc865f03f44ea4327913a09ea07bc9d5141603da189c38d149a0e2204fc09f0bb62752184cd471ab106266dc81891b750bb672b82ec8607097c42b42fd87aa139217dc9db093a0c3a177c81910460e22159c2b31cc10bb61598e5e85d3241c48289e885bb0f3c15e42db93ae1e3409ac9d70d8a04d436142d591f22a6c47e42c78e2e19fa160c50309d10af64ee851905210aee3d186eb0dc50ae636282b78dd61bbc4f442b59bfe112470042b39cb6063472e42b1949e)) (q (ReplayFast.packedGroup 6 0x65c07245538016154a2a8c00b0aa1152623e8548831711f40c5454d88fa153221cc47d0871151e23e85468ae7087c2b94571843e15c210cc64d0431086e3268d9904351a6610f8dd08d2f087c6e946958bee17ec0ba419f8bee17ec0cf469186aa31a21cec9d5019616141ce467d93ae10342bd86ed0cf91a2e3b4876702f11a263d787808d0b2244259467f93ae13e433eca7707c518e644586388cf7255c499466993ba1c8c4d784ae8ba7174c42b4667971219945c345f5968e17d45a4412390ce048c42c466193ae15e43cb84b48cb7065c30a81d706ae124a32cc2f30caf0c6c18e89e68cab088415283148ca71de43be8607055d19464ed847b1a61193e23d8d2c8c9311f46fc86210b1615342a3816b8566152c176864a82cf059c0b588fe801718545f186490015087e6e388c71b91065e4eb81970afa087a326cd9d1126366a325ce6b03a519260d280bc8097125c2354035809600d425e46458fc213a231bc63711fd18fe0ba83590d4e09f231cc5c5107d0a565358846823b0a5415382888223047408886248c6f057447b44ef8a3213ba319c6e902f1188e6fc858b0b7e18867058e0d056a37ac6f941b18faa13a20cccc15092503960cc80e50361187e696861b9a02345a30cc5cf07c5185e12f835104f61f8c2e881788c2b2eb40a08baa8c1f1a7c47f813f0dc5181643385d110b117be6ef8df28bdb1f8c0bc45eb838a079a076c1ab0d5203b22f4cc331875179e27f84ee86f735c41bd8d7285b30b6416981728bcb026c05a45b9997e0a7c6604443888616e2092c85d024a214a2f1c6a912ae06ac076c0ed0dc517866b48d7e8bbb35fc6c945db876e2752154c2a90511173e49d894113d117264ab81aa8b8737dc70545bf8a92151c159854b038a0bb40f345b98882279a2dbc75902f10e3e1c78a49071516d661d8c4e8b6700040ba41a783ba29b40d345b193aa19742e884a08b5f140c251448f891e11aa2d6c5c50f2e189a2d5c7890efd16a605f80c102e508a61138a2304510f4e1e983d102e5169e1798a3f05ed169635586a7044d168e2e0865d0c551686304888b0b8219743c6862a8b3f242448581788b3b1724282459b86ce275a2ccc93f126d165e16580c10b1d12361eb848c8b2b09ac13989e68b271e943c2877883eb07dc0fa81728b230534263458f807205f425e458d8c06121a0aac14f02aa23da2a1c7890ef9150670184248a7f376c6fa453d9bb637ba10acdcd1b42085229dcd771b1514ae6a68d668a5335346b045279a5234fa292ccfd1a2510de67e8d18886710dc219452398c231d2290cc6118f507c60f88c4a8a3f30dc6254515986e3142287cbe9180500ce0198bfc8a132fa45fe4453886a38142a18dec886b0ef42a18df0877b0ef421a85411b9d0ef61de8ddc886b10a410a853f1b4510a6214853d1b1910a6106853b1af108360f1852b1ac5078e0f185291a9d078e0e385271a81071e0e384531a55071e0d484351a2906a60d481c703c6083466341a9835233fa0e3c285038e14946464285850a148c63b4285850a1484631428583e2147c62641f183e2145461c41f183e2143c61441f183ae142460941d7806607c45ff403383c2075c5f5400f801e00340bf8055050a00ca163c8b503061a9434582c6866b060c45f87250669109e4af894c86db26ec2f0420993721a5a0ccc199041106c60cc8b77036210a45c741e1833207842138b788317062c1b6454d831615322a4c5490a99162e6fe8e108b0337ec708457f9bfa383a2bbcdfb1c1d15ce6ea8de88ae337546f3456f9b2e086a2b6cd6f1b0915ae6b68d848ad335bc6c145679ada360a2b2cd471ab5158e68f8d348ac3348469a455f9a4234da2aec2071a11068664081a08ab7320c0d0455998b231b22abcc5718d9155662c8c6e8aa730bc621455198623112005c00b183d08265bb81e0833308240cc8b4e84132d2c5b141d39cca074a0f3ce6303a5077e7328e68838b398c73440bd817a301a005c0bd001630220d2c1c517d902f62a881df0412079c05e81a5176d15460e28bf08a9f07145f741d39cce074a159ce5905650db6724836c8a9b391c1b6448b9c8a122a2a5ce430915062e70f818a8a9338740c544399c3610e22a3ce190871109670b84248a8b385421245439bb20ef62a08dca843736a410d42199b4e08620c4cda503120ef46d94189831237022a0c53f0a82367c1de8dae8a8306246de453f9b1214f66ba853b9abe14ae6a585299a7a149e69384539a2210d60d48cfa840f333410341f9999607e20f2ccc903c910ce66281e2835308342198435198606a46694435886a3382219c43319dd068664981a083b332440ec41cb991e072a21bcc8b038d0836292820d086e32242298c98886f10dc653452598e6148e62f85219892147e61a8515984a143e607850997f607c60eb8be683c32e340d841d7885214240f881e1175e2e2c0eb450997ae2f62214cb75084f2d2c5af419795be065a10fcadd032d074e10f81d3084e39ca0e9c1d31cf5087e10f8429084e39c2214c1d31cf1062e0c58e33085238a20c5c18b1c7910e621c8e310852389a21cc18b1c7510962128e2f08523892212c18b1c71086e10d83bd1b6d086e0c48dc4843308641de8db4843306246e14215842a0ef46d84215831236fa103c207042a06a466d4215886a) (q (ReplayFast.packedGroup 6 0x213e2e2883c909b1ec44f4412189fa0f5417e8a3509d9041608280f6823f048408f885690971c5c38c8174849708841258656909320f45458840905f04f40ff41e183c203943338b7290571e343bc4829922a1c040ad818c904b1fec2cc482191fa2a1c47f481d82f605f4130439987620e641c6481b93ba0f7c39a4817806e00f417a41d18532074451084188d2f0e5c34b48158f161dda408c71b0eed0cce69183331a4920160e58c6518f1200e3b28dde839715cc0e542078ae6081a219c573086507662b981d88ab715cc2ad41a18ae606820e3c573038d2006246847508d5188e6f582151bee188c2c58ddf0b7e375c1be8e0a8fff031402984bc8ff3347432847f793ba206425745e9827a111c20b447798d2114423b85e88de71a7c37986e28feb0d5463244fb89f6063a3dcc7b90d521d523e7ce071c120df46eb853c8f1f37fc700891d0f9d1af64c586bc8f0b1e143c789e88ddf1fb40ce46eb8dd61bbc13747f38c661a4c0cd40d981b2036c17847f1832611d40364203840607fc19d85c70c4d01b603684188f3f170436547098e12057a2f2c08b0bc918b62c3862c8e1f218c3cf45ed8e1e167c34f85ed12011fbe2cf87e312011fb611a822f13cd004600b801104c11fae04d80468b9b173428246c78462052c36347e993b60c5450081948fbb276c252805906151f6e4ab845b12651f4e0c9813d0879168e4ee8823095d15662ac8a670b4519ae3358671066115ce643833b190902f62b980bd0fa2300205ec0bd18311f466058c0d145e2fda3e7cdff0dba38023e6c5c50f16189a3e5c11b02f11ace4eb87890d650d061a089dc8f93180c30381748f8f276c02c83b7061502d645b82af130501762dd84868093214c54488548083012402e804101691f161cd829d00751f0e1d288428cb30b0c32c47c188e235ea373c9570c661b9a3dfc9570db51ef64eb86e90d1e12da2c4c89d07820e3202dc58900b627523ddc6a912ae23da3cfc7d905291b2e12f81790fc6217234bc3a113cd19661cd83928c5b1ee40d545598b82197431645558ab2155462d8c5d18a628e462341278c52049c31345f58a1a262c39a457193aa2dc42fa80e488530f0c32c421b843610a20f2c21b0ae1072e0e581e48ae702f460d44298d2e15ca10ac6971bc906260c48d771b21081e10a85b9032e185421441f983f216e41038d0a8d4707e4683469983f234120c4c1890d3108666ca82188b7b15f4365433b8f3e275a169c7fd0e890476169833b0239163e3d786a2873b03241ce458d8e3216f42c642d185a2163a36ec4590db91a1e38b86870975070614f81c083330664287c54f0a1d03e64ea809b01f11ede3fe87fb02e91eb64d584ac8f4f263c25547a18e36129a3cacd9304311e4646388c109451e0e40685d504f51dc62be82f08edf275c2bc86b28edb18dc0bc476b933612ca389c7e30bc605e231fc63f02e915d61ed83dd02e506462ba8190872b0edc1ca463f815e02ac389863e8adf15bc2b847698d560cbe1c086c6808f275407c8a01065d0106020804704011d9e6bd87658d32363c0c44761804200643bc87770f662a0404d80668ccb1e343ac41db8eba1dd2087cc0b03b63032031c10f0cca275202fc57d05e9017602e806304010126024805f04011d7e3158a670c5918ce37686328ebb1c8438f81748bcb008400f80190702179239fc09f0e7d1d6e5c48b87021e199c4ea474f80921d3a1e2c3c50eb31de454087768bbb35a42ee82188a7714ec10a47538f521df23a8cdd71bbd1d3e02f81fe8e9b183430583588e97222c44247498eea29c43be474792ae2314499474592ae24aa3a1cc4f18c91d0670585468bcb09542f2438184620e0239fc23301691a76374869d0dc51cd64ee851903da03ea38ec817103605d238ac03905e11c3e458859f11fd100e4d583c884cf099c14743379bfe380420183368d17316c3458c5c85e70bd451e82f28d7709dc35d438588ea0e1205bc0b7017205ca36ec45702ee246c36e470d9afe382c6c98df704321c2e34b8de28e1317040bc47078c1a182c0ba470581e6283c07a443d88ea0b14110843d078d1c0e02c82fa8e03240453c88fa8dff013c07b46fb8f16171431346f98e36263c4c146f58e4626b44c14385858a0e12372c12f04620de236ec00302f11b3614e83c68d931f9427446ad8d5a1df439186c78456282c11346c5826e1042361c3ab03f91b062bc82ae8d7f1f8c42b46bd91621aee4d589828d731ea42a146b7835a010c07946b58a7206ea236c46d091d0f8632e83e083fb0a7423a82f080d707f40358200820f0a5c17c4105820a041c4f346b393ae1a4c49f84b485fb277427e82fc8d6311d418846af89fe13ba356c7b30f5208aa147c609051d0a5614a88408d4f17fc3bb462388fa188a351c5f10efd16fe23e85be886b193410f81970b72185421a456f8c9a15ba10ac21f0c9a08522a0c47d0a81151623e8544877b185410f864d032e16e41de8df4831319340c4454f8c2a153a219c5b9086506a630a85b9032e06a468c41e58b7207920fcc5b903f115762dc855c834b18540d240bd8c2a02f20f1c1970b7218540f18d6083e318540cb81f0841b065c2dc86150419071e0cb86150b72071c69f4033832e185401942858c2a065c14241d78c2a065c0eb41e18c2a065c0f040e58c2a) (ReplayFast.packedGroup 6 0x5e21cec9d50e1e22a438481dd87c20e742c28a6d03b91cae3db889d110906460c881748cb71a5c395464d81d6046c36f45af93ba0cf42d7414b829605ba324c4e7114a188e42a862a8c2b1cdc1c945eb81d618922dfc913123227a220ec41d0831152e21c854d0a960acc17685ea8b7317644d980488ae737ac6f987ce89e3152c176447d93ba13c4288850088a314344ce8410884f14344c58410840f1144311415b884e1fd40ad820688a71144324443582b61fd432d442588a216fa10fc15b0fea109c2b98434832f109c0ad87f50ae611f430a821f0c9a16e40cb845308490ef6213815b0fea15cc1de4527884e149a0d4c15b0fea15cc0d44565884e1592184c4270611078e21387f502b615cc0f141f18fea056c0f8420d884e056c3fa8573041900ce3fa8032850b1fd40ad828483af1fd40eb40e58fea03921abc15b06ad154e0ad85528017056c0058c2f18890ace22882b285db114417648b9884e350a45bc15b185922d60ad8c2a9167109c6a2408385f200ec0418380915b23044d584ad0792143420848778f16125443b84e689db27742768a35094522ae4ea83b70711042608483b7017603da1c5c38b142a0e4a454c69f121620822dbc7570b6d225e04d80f4910f17143c585f107c218bc24a8877914a215644982f0909f26cc3dd484989fe1042085c26d021603e241ec145098d1d1624c83888e0717fc3c041c782b6109c3fa8d0f038d05ae228854d02d5093612689e68d2314840e545db8d561b6a2a8c8c1093d12064608957126d114672989b51ca9109e69c880f1a750d7e0ad8c2d0aa10bf662a845084d31c0c4ed41e18c0217c42ed83128377201c445884282b730840f78c228253311c6298690823f277429c833d05f9037e3f187bb18e2057413489dd0376037c0ac89db05860d7c1a481e103de033c06587e30e02167c6238dd71aba35240ad8d731caa0cc46f5842702ba047c0ab826913ba120406f81bb02b629f44ed835f069204a41db89d50f5e181c3bc44278a9e02f46108c2d0aa234e472089dd1b0e3494619835509fe30fc2ab84a318a606841ea8c691c2631f40ec81f9084e0d542a780bd185a30cc61f8c5318d231f40ec8cf90d31109e2b083090ace15bc2bb85bf1c1637dc38587951afe35a46aa8d451a62343c68d435f82b6055c14a412987260e9442740df8fc61c046ae811f02ae09a44ee8e41037635240ae8d8702b234940ad8d7303de308472a80cf01960cc46f58539149e384c63887451a72255c3dd8cf9059e037c4998c4713b6343c0f0842714fa1de43d187b10b8a20f4448888f06bd047e0ab81bb023e056c42481750252255c31b484990120a52414c41914421052398c11301e9194e7038d651be615c66bd880283c31fd42b8864b16ba0782325c3a310e9109e619855306aa155c0d0855d0ac60c242b3854f017a30b461f8c5318d231f40ec86991a3634c46a28d551ad235fc3ca821b0aee1524159864b05da152c2a38e0b1bee1c2c6eb893f13ad09a60dd815b02ae202c14a41bb84d206ec40584ac837709a40dd8957019e032c3f187010b3e246c0ae815b067a25d41cd89db10ba0b0c1e0839309b2228c244893284d3033c06587e30e02167c4ee829d02ba0e6c27e833d0376255c31b81290d561eec487891b023e056c0f7800504d21204499848908321f1426783dd07b6194c4ab8601093227543d784268ca70e441e08855013e0e0411342698376033c06587e30e02167c4ee815d073613f419e89570c6e04a43dd890f023e07bc25183dd07b609a4300849913aa1ebc2134269871e276a0ddc7e30e0209a40dd8539101612b2134c88713b906ee0dd87e302b609a41e08a1510ba207c4ea87af0ca61e344eb426982ba1cc4134839b07251cde18282f88e63208c19e84ac837706ec411833d095906ee0dd8539101612b2322c7af0ca506ee0ae81ba84d30b5c4ed411f82b6047a0aec15b023e056c0ab80cf01960344322826902ba201c42388770d951ca63858df682bb225c0ae89dd110e1f8c38046458252255c31b4269912e055c0ae89dd02b621240ae889712ae18dc354815b0e521cdc4038731105227741ea847502b6055c06780cb01a2191438386cb0fc6226c380859f1236243c3bc88a30f4609a2424c849110e1f8c3804887819e032c2cf891b08ea221a395c8a505e109a613488468e5307bc394872b06da033c3f188070379225e0ad88a9023e225a38ac3ab0e2922a64ab892a82bb057423a848912ae24ca08fc7e3023d229e291843282bb05743f18700870b05dc01f838482bb2064256815b019e032c2cf815d1236229c45183d512ae24ac08f8896914f20640ad81570529228e14e88a2914b15f44eb48a389fa106244fc29d05f1225e4ab87b7025218da0b1c14502ed05660ac81630e01221e27e829d07aa1062120cc5b048231720b2cc3306aa30ec3a1415b82b6059438048818fc61c040b2835090f70edc05d838c90eb0edc05d83909057215c54788548e5b17fc415471d82ea1c7427441bd86a206f442b442792661de42448a7d0f261e343948947084e1cb2074c3490711038e3fa80e901c62dcc5c381d690e7215c04f80f2825704dc09548718fea27545b8866703ad21b61c0822c90d707843facb470c022d220b0cc3d189e1fd20abc15702c21c02428c6991a35)))) (q (q (ReplayFast.packedGroup 6 0x1dda013c20d08e214ea012cdeb1bc215cc6f9854a800f276c01289d708c2001c22d8893007623043c6877911160be417887711122223c22f861506320c1441188bb06ca1e8c3d8802713aa0adc4c383070eee0e040f784d504c21d840b186ac8643026c0bb4307934212b215bc9d7056e1862180c2ed0a82122a11ac137098d08be2058178836315ec32f84e6816b1f840d84083846a08bc34b8082800f275c3c6800703de1dda003c9d70f1a275c22d845d004a02d4180868d0642109c0a0840d12ae117c23085d3027a143446086eb1356202c4ed848113aa196c00383071a92293441d877110f6189a183c3010d1a118422d845d004a202c05a89d71182255c2e98321084e050409e89ab13b61034375850d0902196c0038d871bae3574238847b1a1e2f8c0d280bd06be22dc2498bf71802305445a8c410aaa263c6198c3b05fa156c67c855d0ac60c242b3856f1c7e2dcc072850906ae37ac24f89db19f2097c6eb84711aba311c1aa81610a3e31fc29081d903961a6430f8d0111721fe46a888b31aca35546bd8d690eca35fc6ef87951be61c2c6fb858b0c4205ac21c8e07066206142e0843d060e189a240c881090205e40c2843c8643255c22d80250ba6117446086eb1356202c19084cd067a104427281410b8210340bc825f02ae211a2e9c8c1101619f44c587f5067a174a375c79f0c9a20a2346c49713b5196e4b787768c9b275c49f87bc860312744ed40b5860202d21cec7710c4d0c063c689d6816b255c1ce80251182116c22e845f08c202d42e988290f3e275c0038321084e050409b840d13b605044d5880b0c2a0e8c24089d5076e0e2424c877905520a2447b83010d9e16f417a4481910215640bc4321804a23044d5880b0959001e22f846308c2116c01285d3135623044eb880b08ba22b425689db0282288409e89871312123c24d840d08320c84240888512762274375826f13aa16f427c800705ea196c11080970ec1174e4d5880b07910e7624b89da82bb027c04d885710ce1b7205ac9d70f1a276c012846308be1174230845b009626ac460880b12ae0e741db864d12ae0094231845f08ba118422d804b1182275c4d5880b016a13fc20884190fe205043cf840d06421204442893b1282226c44a815d130e25bc2e9415d9356260c0ae81790e1206142be464d8eee25bc06f864d0cfa19643fa464d89fe104420c81410f3e103432c87088c470f0444e844e8bdb06e40bc85850671174e4f487a30e0515f61cd86cc816b23041b5898b104a1ff405a439d804a118c22f845d08c2116c02589ab118215f440589d51102174c4ea88c113ae255c34487af0e4a1c9c4b781b907c217b44ea87af12ae0e741b545ed89fe10440a0840d02f2101c30a45d3804a26ac40588c11102275c22e845b12ae22744428605124a18cc1a684b70bda0504424457d893a276a012c9d70f1a00922a5ce0d0a950da648d88f8860f1dc42be836906c60e8c17a862304420c1c0c2806302f203dc2ccc7e306a113964eb884302be2184432857b069a18c449d89410ce219343d889e8883b212c40a42bd93ae1ba434684f8804b00940f787768537219c2e9405d8e4201720a2c9dd09fe1074280402588be11744ee8025069213fc276402588be117415e802480bf277422f845d09fe13b2012c45f08ba16bc4ee845b12ae017c4eb845f08ba00944ee845b08c2118c449877105e20a6c4eb88930ee227744ab893f0cfa22bc25a814113b6224c17c82f10c2a0c1445d802704c2131c35581450fa6208214dc34109fe146c2088419078e05042de8185081a0a6c37481791246097c272405f80be16ec2e0819d068213fc28d84a3082210640a08137081a09840bf83590f3e097c272817880bf275c22f845d0b5e277422d846108c6255c096834109fe146c25184110832050409b840d04c21664491879f04be21140ab8179030a017c4ed419d93ae24fc3de867d115e05e43f1819c89cb1f8c48d815702b21392464c9a313d11f4e11081850b3d017e27f8411027a1f4c110805f0c4d1e7e34f891d104116664eb84b50ee215f41b482f5097a0c1c4ed412d93ae24fc33e812c833b27740bc859f0e1e0674480412d915e0ea412f89d712161a3c410812d03350dae4578598869b275c376857b07c5067628d850d0a010096403802513ae255c1b589dd03da275c49f878d08ba117c33e87bd033a1434280851b0f3d06764eb878d127e276c3de867d08c6117c22e846108b61fec3fe892912ae1ddc02589d70f1a212c4ee81ed1116275c3fa85030a02128c28d834d02ba1dc417c803b02f20a6c18c8381033a049a1b5c8af0b310a460f78776804b275c3c6888b13ba117422d846108be07b415e829109fe128c2088419028204dc09e851b13b61034190888506fe0dac1ba8261113a1dc417883c700720094273806301ed0c864eb845b08c224a449284b5096e15f437482f504be0c84110818502f2055c3f188bf923613923cfc25f111616bc43e879f075103be077862a87670ecc1cb838c8c3f343c4ed8cf908f6187a02ec5d700b922f612f85c1075122ae2f885ff115522ee449888b0719228621c816a8d7b202c35e464f9a1e276c6818d170c9d215645084b0845b08bc11647f591521f3e38787088dfb1f5c41f439d92ae1edc30a889307360e7237bc6f70dfa) (ReplayFast.packedGroup 6 0xb0c1ca48f181ca1422477cd1b11d334c444b48e7867a0e6c1c542c1867a0b02472c99d0f9d23866f08df31c1a151c0c581df03a6176c2a282b51c0d1b166198c3b0a2a1b1246fcd6b1afd0bb670382ec8e6b0f3c27f873491bb2754300832690b7219c42d424b8a1a0a52124c24b0492195a45bc021116b026c03347098bfe1ff43fd841c84af0334063870880bb17dc02e424d98b6317412b824c8def302c37b8c0c8ae3161436f455b8fea15c2158c88b056112064628717090107e62ad81f8834306840fc455d8ab61572459c1a10ab9077e15981de838b0acc0e2456591661592455c8b31aad225e4598d54817b02f445b41d998fe07623edcc1711691e6e30088aa8e5707bc3bb45bd8e56277215cc2b913b907862ff81e0824304844ee40b98f36225a007c0b9001d10ce24487da87a305042de411d87a204720dfc141037d07c60f8843291b71d942958d7a8dff275408186fe8de71e8c3794245936609122dfc5bf1c01064627f84a281d71a54075819091b3027407943bb81120eea46bc65b1c15081e72082068c970b0c1d1864b11ab293c43d465b8cb637fa468c63b0f6a18d40ea827a912f22443b5406393aa018c44b44fb9c16390427d48cb8f761a523c0c7a90e221e020b1c9b102c50ac61d282b111751a4663286908217042c4ea48b9867a187a103cd6b1afe1e5410d8207115b1d946bd8d5d1ac921c615786bc83bb275406581dc90931f54422483d89fe20962ba84a28feb354c6ae8d648d7f01f414542458c1e091226bc5d109ad16de4d985b704be1afa3f8c4fd04761e42247c577091d1f862ba84ec8c27219c422435786ae1452291cd651afe184a0cec0cd033907c60f883550a45196619e86588e57262425645f3911617cc39547d98a8e0bb23ddc9b30fca230c3dd47d39a5e22e23d0c7b30ef91db62f88326892b223c24a444384da110a30fc39b0721122e45c8c4f100a187a089cb8902262e1a176c18b0a8a0acc24581df05da074a389c78b0d2a1dda08bcb87022a045a22cc7130865106e6ff8e010662116422b841a8ea709c40794737842a37da389c5f50a45105620a8a57081d09f667c89db1a1e11ec13e470d9bee086438540ef81de189a382c2c313b51b7648e86dc8dd7345c2e546c586aa319235dc48910511ab60c381768d3731f40ec46978e221e2c3bd468d8f521d743a44687982a22d2341c92f152a24aa083c319020d172e69688b88a0b172c282465f8a120d5a32dc2d11c01194639187488c271e546bd8612884b34c42b388b30ade35542bb8d690849038e5ae80e310e1193e1ab8c3c8c330e0c0bb461591be237441f46138eca081a2fac3570a3d15462a889dc8bb7122c17645d39a06345a113c5db044d170e28f88a68b5f1d946808d7b1a2e35942c6cd2d117235422a5c64f117112c607684b0884b1c3421245418f521d22293cd650ecd072e63c81ca8a4305dc11082be8a030d5c61e8c4e89f7151c0b544f5891224ca08bc11713cd139630f88b8850b0a1421944b18c1e1db224fc5770e16123e2e1842485a3115c22c817680a7014c05c82d089031a0c34d84ba88bf174413d400f8072003a1d7c265075e13ea22ec6a50d0d113627f86c4887b266c4cb89e886d31f24193435f8baa1632193c7af089a29f43bc43058c2e181406585ec831f0e9c0c742e5918226ac37c42b98a2213d4280427d8a4a149a122c9b30e261eea0cec0c704be1744193419987460bc20b0c7d911c5055e38289d4828b27744c787a0825b0e3418987c2814b1f5414a409793ba0cf4090409598b6091462e405f8d4a09f2012c7e306d1001e01289dd000e0d2402f4007804a27740f6815708be009422e845b000e17d40a24007804a277422f8461000e18042ff85f108ba055c2868501014a128c2d789d70f1a116c4ab809513ba180428685010a36275c49f819d132626642e0812d117605841e08162812b20a42088097027a04dc13089db012a2754230846308be0edc02a8035001e0e3434b82e513aa0a2c03e817704da1ada0b1c7b10961055e01289dd03da117c012845d08b616bc0ab81990289055e22f845d004a001c2d7846113ba17dc4eb85fb0f1a116c4ab83590dd6055c003845f08c2275c3c6845b02c5055e27f85010822146c0a0840d04be0a540ab870902f2224c0c283c68333275c003845f0f1a118422d8163092e276a0b1c5fb0bee0d6430089570332058c4ed420d881a1c220ccc67d0fe9058e4498737117505864eb888f0c260ae20aec11b0c490096012849713b50096012849d13b5009640589d70f1a057401281ef03da0f920aec7230ea50096230800708be31c422e845b08c6255c4ed848f093617fc4ed81e11a92311c4eb84930be22dcc0728be317ee14241ab8199116a058463c81cb034a02f445b8c41187a0bf463e81d90d46343c68d8651116635541af8555034207e42af83090c0227541db88bb11560d5440585f70f1a17ec4608d5d08e226ac3758d690ace1be4619851f0a4610cc32788b91aa2058c414820d1356202c46087e5004a0574480420d855e1a5435d825d0282109a0b1c98b0cfa1f3a012c3b7071a361c4608deb1aba11c44d587e51aca35fc47b8cf91af61e5435583b3074211ec292876504361fb42938215044e14a46fb84d50a76162c71f8024825f04bc41e403b8e36)) (q (ReplayFast.packedGroup 6 0xf5c52a85f113aa01641db82710d6e03cc09a880b080626ac04e84ad091a143401a806f02ee04f4034840e8257180402489dd00a612742f889d500b20edc07e82710d6e03cc405809d135611d43c685f70bf6200413b82af095a0004213813502e604f401a806f02ed02664ee82770255012604c89d507f205ec138805900920f5424e8539076e070c29c83d5093a1e6c40e847508d5070e23a846b103a04d4000884b0af21f34445817d91260e2a0bdc3d5093a14e411683d50a7202644ea83b709fe0164024878d07f207bc029817d02f6207421d879b09461c943938271026a145c00082af0af2139c031847504921e3444983a10c4e171c0e182fa84930e4c1e3821712ad08b623a846a83870884116882e81331e342f887790f5d015e09b8378809301241ea849d0a7211d42354049903a026402983f900ae012425581ef07aa14e427f84a28133275429c824880f314cc28b84e28093182423a844906320c7c18d828103de0f5427f824f00f20cec50283c501b21de43d9838100fe088404c8807113a094c15480490e7e027c28d806680f313fc0f783f480af05ec1ea80530a722074227847500ae0b2417f844880db01b4208406f80f209a2034c06f00d2070a024c289055209e4024851b03da0a1a1fcc3d5093a14e41fc847508d5129e187807980f20c2a21fc2a5087d0fe629c83f888df1e3448743fb8fce0c2a1fcc81d0f36166a1fac07f08ea112418f831900810b9e13082e6875f0c242b343298b761d7a18ec38304410c5e0f78776850311bc12dc31d0891093e29683ae84930e8c40e8394845b0c6418f824883470a9418c831680af14e42d4805682330e0419487ec813307b404c82290a2e14444f3859504b608b408c81a305010926127824887db1f9c1d643bf8a2e0efc073429b93660a6a1e1c7e70f8d098e12f859902f1015e16b805704c50dae152817685c319840ba42198cae0f0c17c405385ae014a10bc7b706d5084e4ee871b02d7263c2534041870201040bb412b93560fda07ec1e9025502de3c6808480eb085c109837880a703f40b5807513ba202c07e88c7028a19a46238053079a26ac1fb87270e4a0fec6eb83ed1bfe37ac14e8d4908f602da0b5c9d504e201641ec8293076e126409a80f3013a123425e82e104d102de1aa8b5d10d6153c05e8c33187e314c634800b0aae277440584711aba38fc638869b19f207e434c85610e860c240b28567039634043fc88971ad235fc0f280b681fb01d41b280fd03de04ac4ea827100b20a4c1db8499026a03cc04e81730ffe0b8413440fd93ba202c1f240b7816e35ec6b286eb1aa102de10c870b1bee162c705816b0872381c2f98df31b0e200a042c6950eed014e03a89dd101626ac3d3829900a6231c1fa83f912520fda029c07505260a644ee880b13561e9c48f812b00a601d44ee880b135602dc03a8403147e277440589ab0f4e0a4c02b83cb0a1a13bc14c812b02e602142f883a311b2244205bc8c10959014e4ea805904e2014c05b8173013a03f40818255070201fc13f8723036524a60f78379074609aa48fc1ef07c909ae118826a9223081419d87790f5d2366119838480a301441874885914e09f46a9426b84660e12116c26b045920064ee877707ee17ec13b47a793ba1c6c3d3440393ba202c201420193ce1fb412d8200801314741398008808f1ecc023406b81b601aa3f5c78d0be21de23a2c93b126d1a1615a8e06847308e432b434782ee0884028831684a705f41a3407585ae14e403a424f84a6093c0bb407589fe0f5403a849d147e11ac0be868503e6207425147438b2e2f8a1dac57b09ce046c33f41cf8f6e2212045c3b507190106045804082df073c0b741cd80b601640e6473f90a60d44434873e8e571e2442587768b4304f40bb447998761d0c0e543af88f20eba2cbc50f0d0e124a277c13d06f201c420b41eb93aa04043f5407f8462165a03ac49d05ae14e41ea8075103a28fc235407580fe275413889d500b20edc29c82d7093a1f1c03a8135147e11aa09ac9d502fa05ec0b9849911b101fe03f878d03d617fc39581b10b42204c29c84ff09de26ac09a889d0d9507ae1ea81ea85cf0edc3a241eb8a720b5c24e81eb103a28fc23541eb8a7207ac16b849d076e0e2c02c8389018a030c16f831705ce01d41a3846a83d7275403f878d05ae14e43cd81b103da13fc27789ab101604d412f861706a20f043f1839303d605e2342c29310020d1e0bd817283d7224c2ac41359182202c3c6829f053a166c3bc859312de1ed414a886510c2173c09a86850af20754157894f12221f94480407f87aa015c16b8539093a01fc1a3881d100101fe1d182d70a72015c405849d09fe28fc149829908d605ec2d4817303d601fc2f3809904220e141728597827a0de202bc0570b2d12ae38d8789122d129e2558a9b094d03e64ea810101f1245e3bb8a730ef924563c5890f8bfe1dda486cc6503b12426463892a91df1a6447749078be21a5a47dc86b11f5241648e891b084523f6698856491f7143c34346eb93b6343c23d86ea831f141c0c741df83be074a271c1ef0e36138a08bc1171711077606481dc91f335ec10c439581760e5247ac6a31a3513ae6be821883ef07dc27541ab8f52161c0d542c19356146c16046138b82184a0f3c6a90c6d07160e281e691e7) (q (ReplayFast.packedGroup 6 0x1c561e0887f07460b2c1c6444d93b617c44ea85ff0c950f761ee844c80d7095406b806a8bcf0a7438a44db8722136c1c6409d93aa016404e44859276121222ac75b0226115421142c99bae377c310854703160b240ef43bd877a087c704458783da179a1a9c80906a5022e16b8537011512d63008778834f011425a403d93aa161c3d781a6806300c401e80f68fa7208c4ee45258fa6343c292439587460e520edc0b1015202bc38381da8fff0504209449d92ae12743d646658bfe199237dc5ff0df51fde16788e68fdf343c4ed847b0ac5040e14c817681ff040c02780fe864b0c9414047ed87460b0c43d42a793b60edc15347e997ee124c2fc46e184761a6a09fc13f02661b821f7c3ef14b60a1a32fc65f0a3d19f6445867c8f271e1c3c989e88e3b1f9438e467f93ae15e433f455f8abe343c68d450990d61422228c845053e11420abc059076e055a212c6990ac6346c184842489eb255c27a474b900e1d2a356c75b02261ab421145f998021a1a194c88b0bf20ca2374c7b706b21972113c229044d09664da86cb0dd209623bfc7af0efd1f660e883808f9b201c423404b858a012a3e5cc5318d1170e32f85c28f8f22bc4ab88fe850b30cc1aa82848f8724fc49947ad927e24ca22fc25f08be05e2257c4af13b91c0e219830e854f276c15387dc89af1e34381421792ae085a028c9db0442129402886548953170426b40e78a2e12a4073475f86321d7a07ec9dd0e4a03f20bdc9dd0e4e05ea250c9d50cc6226425041a7834e27523d3c9b10f6a255442a479d846209fa398c957115112b64ed82c3095919764ab892a809b27540268730809711d4025446b891211d4499400788ea001c23544d78cba219c26b4775819e032c06889b304c50646405880f0321017e38b88c500bd09064ee88c10b31025604a82408ebf0a5c17b41db8f52076a345c0210046276c1628221054a125c3f442418d16000c12081768b071bb42c186e08b0b161437682588ea71fec3fe872a86f307b41bc47518ea21ff4129475186b224ca386c47512ae1c323a1c8c112ae24ca39fc38d0e6b0f042dc470d891224c2379c95711ed0fa61f482608093277427e83cf0091195632a81768db3255c0dc46c18012275a257c9ab0b3229fc25746af8cd6070a342c9b5068119f627381270f95198600489d6831f0b2c0c7462f914a18ba32fc86b061907fe28581fe886b10d44eb40358bd228fc01a419183222772324c1b90de62132178c7c3053e0bc2323c0c7019a097c40588408be702f40d28be284330b1410c45bf828623421dac3b513ad168e40385f28b3b07b435741fb83f6275217dc83d13b907ce17d89d6801b07cc006416392ba058a134c8e104d1095e067825685cb202c172434393022772043c343010d0e26167838883331ecc0cc43fb87820fea2cdc73513b90176406805c86bf20341af443b887635c22cbc59713ad16663d689dc8b2b14e416588e68ac31c6c3c589168a8b0c54018830a8a37167c0bc84ef8fc61c02196c6c7003a22d419644e3922623fa259c7fb0ffa12cc157846e89830fcc3b844bd92ae24ca259c46f03de12cc4ea878d051d12ce4ee837f070e030c062883c895b088423bc9db0516280c18a447393562172223c79d09650b46168870083f70edc0fd44419c0e38fc450443b90d235ca208c0cf0196255c3f743f993ae1e343b884b487eb27541db80590d6d07fe04781fe87db1de453e877484a7094c49743c58c0217fc1c8426593b6129402c82650fb90f0e3a189d683ef275c3c6867c810f021c0fb43898fce0c2a1a3c475113d0c8e71f821508061d44229430d97ee275c5f184930cbd0c0e09f813903350bfe42c83ed10ad093e457824e85f71e5c15e425d8e4a0972141c17705320a0a16ac44503a10b262ed82690a7e1a142a2402d806e00b407a428993b61b1c0bb8221054a1fa2140c3230fd909e63d187b103a909a66f58de11be615cc70687d8809301244ee4265948a0c32129ca991259093e4ab89328493231c4ab892a847730ec0948c5508ed08b62e2888b0c55084e300838883fb0a741ad41fb93aa05cc24c80550d6d052e1dc81770702052a0f1c59d02f1070e2df8dfe813b275404e8752811335ec386400d801a08ec04484c08367275c2494199813e191c079418f873607f20bdc9dd10320f92095c9d500b203da07ec9dd13561fda06cc33d0b45035616b81e0810730cc623835503c501be6198c4706aa170a00ec01900360074196405387820edc2d8400985ae0022024c519050d002602489dd0012202c1094035827a111c209400986ca2754024803504e2014c06a878d08060024024878d093a27541e189dd1356100c23a880b076e09c402c805304d201bc18f80fd118e0f5c1ec80d907ee12643248083035a03cc0bb8675013e061c18140fd8f1a2754138882901fa1ddc3bc808305a21b6436a82d481071e344ea86b700c6126427380010d81002623a83b7093a0f3441487590eee1104222844703de00240a980830256090c04d834681b3277440589d5118e0f5c1ec84ad093220cc43940d586ca27541db804913ba09c402c8053017606b435b89ab08ea11240cc80d90442035409e8231040a07ec0f781b2826b01fc020412b8882020c210822a80d311cc2988265031d00d602489dd00a61274300812b118e) (ReplayFast.packedGroup 6 0x23d42fa88fd114e152c28a89db076e013c709827d058600746a9830f051635ac4ab84330cf61f9c4d580110ada24041798241087635244698d7f0a56375c0f282a38f2a35ec3b28322805f006c00c80030c021c944ed85f1033e1a544ea881f04e20edc017809f003a12b43f3895713560a8c42b89010266097a218c9d5076e1bfa216c4750859072e18c81ca885b0c6414c82f4865f05e4319857b022219d426542a78f5e17b205bc2a5086210b41974017815e02c439380b6802b276c00b801505b20a9a34cc23307721f62343c7b30ef11a061e688288cab03741d4410d8cb6043419b43bb87761a1c3ed87d10a11194638886b88be714e43e145eb802220422efc5110a2e195a0b0c1790b3e058201fc03f0b4d0d5e1ab835510090a8615085988b9b2f8c07245b797c60fba2d2c5d110b5107e4ce88408657016436d42818d2a1e3420f411982320cac1c04119850204622cec25f1055111e2238128898b14242fa4417846e1312209c417147e104a2cbcc4706aa313c48640e581ca1a1c3ed87d111e1162e0df8c010fb61fa45f288f08acb275c5f1849311f50a362a9828c834310d42238555025206822afcd33112d153e69988aa8a3f34cc2b245159a6222aa287c6a30abd137e3518d1c89b71a642af44bb8d32347224ec5f3187d11362f98c40801717cc00540bd817a30fa223c0bd188110d605e800a883310d428a43ef886a147a1e1c43518790eee435850e872b21ac2a740e581ca143a19fc65513b50b7e3ab85b684bb0b7c12e430d85860e520abc15713a90c0e1e7859c85df20342e640e181860382171c3ef13b90b264a0888d088d0a362aa828c83431a6c0d0428d8dc2068213bcc4706aa155a0dfc0e50a9d066e63888b30be6002c0cd81bf0aaa30fc61982770f56241a13bcb7301ca0f0a104cc4706aa1f2a0ecc5d913661ee20e5c299089106fe623800b06aa155a0cdc00b188215520ccc71f0e421ba20c1c7ab120d059628684ff068504fe46082d282731edc49b412b8012275a01dc7890075038619f83ba813b27541db809c802729542f3848c801b004c00640118022276a037c0e10bd500462268b5d10d6153c05e800b0bee17ec13b85f113aa17fc6c38a711aba26ac30083b7002214e426c84c91c2631c44eb8be30b2e31042aa8cf9058622e440588b309b6352423886f9186608ec34d86990abe0c242b3812b00b2255c18687ad00ce1b146eb806f039615bc68184370a4a1fe46a888ab1aca35a46c08d7b0f2a1d943858ddf1bf2162c164853b04fa14a2095c4711aba35246388b5d10d6153c05e800b17c6165c620855519f222cc13b880b0df230cc11d869b0d32157c184856713ae384c09f8277058627541db880b1126275c095827107ea03cc04f813910160b7c110825d030e066209cc16512ae127421984a506060a3414c84770fce215c48081390dba097c20b80030b4105961db830e827f0c343a180670d8a24fc03781cb1bae340c21b85250ade1fe46a888ab1aca35a46c08d7b0f2a1d943858ddf1bf2162c164853b04fa14a2033c7a90ca1010e16188b8802317fc2f889d5076e17dc2fd89ab0c020b0c0f082ef09b61e6c26f84d5099a0044270804300b6013c02c805505ce04fc09b898b030605d43f2889304ee12442138417053e0a6430981650f661ea419680670e02026c36e41658b921da43df413f8be227542ff82c30f36010c02c804f09c2135430083b709b6224c0f082ef04ae275c02d85f70bf609dc2f889d51356255c37a89830ee61b6c19c86ab000a0cba021c2c303c217c42ff89d5076e180426d82ef027e29c40cc844d16ba21ac2a780bd058607841728c33187e2f8c2cb823b0016155467c855d08f629c42fb85fb04ee17fc2f889d5076e180417784db11261e6c26f84cd01ee275c181847109c213546a4813f16e6361c6ae89ab1bae010c37a8983188e0abc0b28c7103b2072c34c8d010abe1fe418488970ace35a42b78d7f0f2a1c2c0cd886304be108c33a857b086a18940378831086e1b242e58d5104fa359429487c10a7606246f08df90b160b2470989250699066e3f289830e4a1bd41728295037a1f542ef8179041206fc206419993ae224c4c5893f0f9e0d32021c9d5076e03dc449827712de06640cd88570fce1f94145817500620b8c18c82df0702109c12e81410086169425d419b84be20cc33a857b0c4906664ea819903350a3612e828d0832205c03686bf02ed0c0e0c282570c261704337898b053e1894452825d05ea0a36219830e84bb0884171806c833725bc3a4413f858626ac0cd84ff030e17fc2f889d5076e17dc2fd82770c02136c3cd84df09c20b9409c87430d3e255c24488ff120600743f2817510e2060c12e828304c205043a7805501ed04e60c3827713aa04e4099813f00b209c435b828d0fca0144379428d82ea0abc25d413f826604e448e890b04ee19743a1895704ba122409f81750832016c0aa82df0519066e2ff85f113aa0edc2fb85fb04ee29c44d5860105ae0f5426d879b0cc2135426684e10336275c49f87bc8337066c09c825d02ea1f9448e869f13ae0c0c24489210832102c47b82df00b6125c187419b8cc21a7c06880cd04ee275c319819b0d3e24840dc88ff0f661ea4345832c8337066c34081750fca255c48143358d4a0cd2400c1ed00fd))))) (q (q (q (ReplayFast.packedGroup 6 0x206446084ae860313c418042ed8e52384c37f42158e52382c2a385690ece15bc6ef82151be60bb21dec7d70cd50586349893f02c1002e1de800a849f24fc12746539c16354432985568ae715cc21c46fb9c26151a11fc23f04711bce27e88248aaf10e4159871c89f722243cc876a890337ac394435f91f212020dacdd70df502b605689db0012275a0abcdd70aad042632d84fa815b1bcc1af89db13aa09c44eb86f300b21e240848157013e06d4380875310fe21e43bb871713ae171405686e88ea71bcc3a5874d0cb91be627e86cc8863275405d84308bb715342b78d650aaa1e54394858105fa077c0e9843b0bb50c0618081de8aaf155c310854703a61be40ef474190de074c3c787408e3b074c0e2470b81ca2f8a380c8830ea51bee6ef86fa893f159c2f0856f093d1bfe17e8e0b038a151c0e946fb9bae155c310854703a6071437cc18b0deb16042b582b51bd5176e3b385471bbe18822bfcddf0aad0c062a38324831335ec0c4421f843e0c0229ec53d1c11085610a857e8b8f08546fc456b8e1615fa2abc70b1bf115566b58d808a9b35a42b54435886a155a2a4c4350aa913c671f8548890f38fc2a643259c7e13c217ece410a910ace720854c83a7390427841978b8e121a005c197093a069460085090fb630ec17e869b10a223a46b48d7f0f2a1c2c6fb8c4f100a340468b85cb1aa235946bd87651bbe37cc70684390bb6002c2aa855d09b60c242b3856f0b02062c0e982b31cd509ce38e817481cf09cc0734119864a04620d1c2c30345012e1e6804a883310641e1c3bb07851bce37982e513b91bce37989d705551bce4ea864b13b51b864ab89328daf1e2448b46af91aa21d2336c3090ad1187e304860103d5168e161861e8adb09bc0e7435f86be1b5c2d1454f91161bea292c6af0cda15b2195c9dd067a0caa212c8c10e8909de0058276880b33e430d41738a4a10940b94239847208821f9c40507e603ea0f3c95703cd00c6018854e8ceb2e2433a8b868d431a8470546d78e2e2452362c94104a51a86089865a8cf713fc33d82828d2f340c375467b89fe17a231fcc5d046e316a199c02300420cca30ac01900360cca2afccf9091d14965f183ba893f1e54240ce41093d078616181e0821304244ea42e18a4a354204ac09505ca277204ac78b012a1c6436b85f70ef50256370878b0dae025437985390b8a276c16187790efa18042f885fb0d2a27541ac8247076e0ac44ab892b02921cf441f42df988e157a04ac6c5012a276c16187110b8a1b5c3c5805b05c21f9440484810c0217c44ea864b076e22ec03782df013e09c407944818dae1a5a16fc9b310ae0b7c12f86a10ea90b8617085fb0c7e275a170c6d70d2d02563c586e10b8a1bd42f889d50d8a276c3258601076e0b0c45d806f01d22d7423d8d0f08e22dcc33d8d8719f204ac70989d717c631c404a899d0c2a2394349883f09021f5c170442587862f8a04acdd71aba35241ca83bb088e1a6c0d084db0612159c2b78c471bd6109404a841b189e044c1e146f58dae0fb201fc2c3063e00fa212c44703421a6c21246e18dae1bd437085f113aa1804362804313b51bd64ee871b0e911bce38b877c8dc31e2c36b87788d8b1b5c2ff83ec82db217c0b688c882e7313c2a9409d93aa126404e81728d7f211414a888f08791ae62e5854e8c9f277427e87e080870edc021462783da0e0a0bec79b02f9148e31782f6891f3404351417d82fa189a04acdeb1a92375c6ae885111d235a46bf85230f2a172c3858d17091e34046ff8e01100a115c48d80948abf193c2af46a389be00da33dce41002238fa335c59f11c518c600c88b68beb11d4244892c83fb142c0fe428187721a02056c5fb0f1a15e431840ab815602b414045e5867a0e6c47945239a9211c46a8852288b3311c1aa84588b5713fc09a456d8cd60cc433981c288f30d5423c455f989e154e1aa8804899b161413144bb8c120c9a229c37f1b0d113e68084ba865713f4276422380b60caa10ec21d044603ca201c893073620fa1e9cd03086d0f2638d85aa8347129402c83b703450c86190886c864700c428f43118992133422742f382ee088401f42a187761fa45f2403f874600fa0dfc17307a604dc188402f8e361c8c1aa8c71188e30cc2f88b7317c6039461d8c4f100a06fc05e82090d3633e468084df0aa609dc0fc84db0e4a1a5440f85ff1b0e384c4d5801113b6343c272847b1a2e153c47e83230e361c8c1aa8c71188e30cc2f88b7317c6039461d8c4f100a06fc05e82090d3633e468084df0aa609dc0fc84db0e4a276c23d88fd1a1e345c272854f0bfe0b0c4ea83b7033e17ec00882a10a1a38fc0178d870c0207bc709839b1aba0e446b4856d05e6004420142f39bae0a742b7843b1afe1e5438584531bbe1d946bd8d651aa609f41a5834f114e06cc17985e50eb6157a191cd4908e20f246a885691bae35ac2b78d7f0f2a0c8c3b28d7b1aba35922c5c49311e217d22afcb5d07dd0bce32d857f0a92077c27885471c1637dc6f583b902ee0a9429041b3846220ba069cbf70b1500de2af80319a1e345a017c7230e3630cc0178bf7093a08242a9827718e21a6c0fc81b30bfe361c3008355188e1c942f8819f0d2a27545b9881f0226162c4ed8d0f0fde30ec0698431009e0edc6278b5d01ee00c44028033006e) (ReplayFast.packedGroup 6 0x26ac40589d70f1a013c44585ff0ef2005c1b787a311820d0c09f898901d7255c3db84250ad9013e03389db13aa0edc4eb878d006e0b144d5880b009e23044ab834302ca261c4c480eb111e22ec06280c3096a12343d887a3000e27a414983cb093204dc11a84130d56138a075c9db12ae23046a48b5d072a30cc05e82a1047631c434d828d06aa30ec6238c4f100a143c1848d8713ae11ec5b989d508e237ac2498dd717ee33e4680848f0ad215bc5f182a9114e10dc2e58d5111be1e543948581024e1aac0758d0f04fa1fd43b38ddf0c42121c22081c502260c94013857281d7375c39489db08f6202c1f28725002e33e4638835518662d741508c3b188e313c4028d010552229c21b85cb17c607bc4d5834313aa0edc6c3803708ea0b145b9847109262fdc06380030cea03ac0e383d707b21fd424c8767071a0ecc6ef83a11be6188411c8dff1c021e3c22b809b021621b413a8336824f375c6f5872913b611ec40583e50e4a33e4638835518662d741508c3b188e313c4028d01086e172c4d583431312361c3c6847111ee0aec0cc827d0fca1fd434a87670ef2377c3d88df30c4218ac11c404f9a922d741ca8c33017a0a8411d8c710d360a341aa8c3b188e313c402850f0612276c4ea83b71b0e275c3c68037058a11ec2388deb1bae0aa44538d030d4615a42b7804f111e224445d8cf9096a10dc3d887a30b96070c6a888df0f2a1ca470582391be609f42ad404f9182049c3528dd71b0e35245ae8395186602f4150823b18e21a6c14683551876311c62788050a1e0c2423882a9114e340c35185690ade275c4ed80371356202c1a189d5076e361c23a82c508f611c46f58d491bae118c233801719f210dc2e58d5111be1e5439480eb04fa1fd43b38ddf0c421104027831f061d03ae3c6880b0af60d3420689250282109c14f86c90d2a03ac314412793ae202c46089db13aa0edc01b82c503321e344d5895708c60f9400b88f70c6e1c943f387e50d2a05d4185857900b6049c11741999356255c1f288f70b061f9415741598fc6056445f4167912a226c2ff826f0f261e8c3bc413f930e0c1a02ec4e50aa900de01b813f13b601740cc805d13b604fc0b3419993aa17c43d489dd067a06640e080530cb107064ab87a913ba13fc0f682dd0f2209120ccc7a903da0a744ab89d709ae1c840cc875102fe0b4c24483dd0fe1059e4ee833d0bca031406181ed0de5017601b805d027e0b740b380370492276c09f89dd09fe00dc3d482dd0bc6172402d83b703ba35746a48b5d072a30cc05e82a10476152467c855d08f6343c2b183091bd611c47098dd71b0e0704103416792ae1ea435486e313661eec4ea85d90c5a17c43d384a10eba0d640ec84b102ce1d8c3c98688849319944eb420791de127a0eec2c30662106c18f828b0fce213c463829a838330cc5ae82a1072a02f411d8c710d3500de09f803718662d741508c3b072a02f411d85970a9207e41aa8c47189e09240e086910a1e33e468084df0646275470989db0f5e17c40ee89dd03da357416e89571bd60d54238832b0582231c3078207113a201c30b420793ba11ec6eb8d870cb2014c6388331114e127c21b85cb006100de6198b5d054230ec1ca80bd0476165c2a481f906aa311c627824903821a442878cf91a02137c191813f05ba384c6a480371bae11c42b489d51aba17840f28cf91a0237ac3d785f103ba081c6c3889d0dd616c46a883310599081e2b4820709ca3542166cd6506bd092609f833f059a275c4ed89dd065617942598248867f35745ae8395186602f4150823b0a9230ec2cb81f919f2136c6a4830908e2159c09f8c47189e0d547098dd718e22014272848f1aa217846b281e511f206d40c4852904fa229c15442cd88e204fc16e8b5d072a30cc05e82a1047630ec2cb8c4706aa384c6c382cd1a9235745ae8395017a0a8411d854903f233e426d83090ace30ec6278c71100a123c10384e51aa10b7616e89dc827f04fc033428385060b56219833e837f00a40df413f98662d741508c3b188e0d54627813f18e22012154cbf7098907065ae865e82f713fc1e7803506ca11bc00b878d0bfe27543928973076e1d843db82c307ce17d416a413f93ae05ec4608957027e24ac3fd81bd855e11ba0bdc17b037a275c3c681ed0a320f3c1b289d5003a230400884910ec219ea0dec9571182276c0bd89d70cba24cc242894111821244008878d1356202c1618365002e0d9c3bc89d512de09e447380df052a0a7c0a483dd055e07040bf85790fbe0984173836d02fa0f6c15485c103790a8e14e839b10760e720bdcbf716ba2f8c28489d718660a8461d8395017a08ec2cb854903f2143c4ed8cf91a02137c327847b01fa33e42498c3318e2116421b85cb0062361c7098dd708e215a42b7827d1aa61fd446f82a281fb23040bd865d01fa1eda335c423038d15566eb8d490abe35442a68d650ade15543ca81b508e21d9a327c47b11f9141645e817881bb0374282429b93ba0a6c1a484ec859b2774473833d01c20b3432744c593ae2f8c24984c48caf1a5c6a8462b866214940e185c1111e18aa121c475079a1a6412144419bae37ac20d8440820711d43ad811302060a020ffc23303fd13c6705823885430e541504129889a04a2220cdf3047315ac220416f8cae08e40b744af93ba)) (q (ReplayFast.packedGroup 6 0xa22025c04b004203aa027c4d109b2137426486c7009e0a0c46788cd12e60212027c7610c6200bc3d0404b803a0ee4075802305aa0742013c0191c2626ac460865d059e202c02589d719f22d741ca8c33012e02f4150823b0aba276c005801918e21a6c26d895711820d5461d8067188e313c4028d0109be0c8c238847b08d626ac405816513aa13640278b730cbe229c21b85cb0a2a15a400884dd09a219741678deb1c262fdc6eb878d0926005c1b787610f6e343c13e8d871aa615bc46f87950e5216042be8d490a561d9c1348be3004d012e1fb80fd068600bc6c389d713b611ec67c8b5d072a30cc04b80bd054208ec2ae8c3b0aa2165c26d8d0f10a223f4623847106aa255c235878d01c235244748c710095038641b82a28097375c2b4856f16ba0a8461d8c4f100a13946f58d51009609f42e14097817a152200cc9db024e002c29b853101c235244eb80191b0e11c44ed847b18e2002c23a8127079a025c1aa8c3316ba0a8461d8c47189e20141ca80bd04761a6c67c8d0109be23a415488a7086e172c6a888df0f2a2f8c6eb85490aba136c19185690ade124c4ea880b056a14e45b98bf7135623040b285e90206071c29587671bbe171c278853f0a76357429440e1879a11d416289d50a160a74358811d073603841a386cd0d0204dc18d844303f5006600589db058a11d409383cd0f1a025c4ea83b710160dc42ff846f02721a1c0f780eb065a007400c8a2704860c8404d813d0502052c14f86f1032615ec49183e280331a2c2ff83cd08ea142c2f489d707ce1e34237801901361a1c0f78242827311d4162829906320be2093cdeb16ba31c4005847513b614e45b989d51bae26ac4058471012e311c0ac8d4908ca23044ab817b024e14e440583e50e4a1c9c4d588c1027e16f44ab85ff111604e40e781671276275a093cd87072a30cc05e82a10476152467c855d0d36136c1aa8c3b189e201468084df064611ec47485690cbe229c21b85cb1aa2237c0f287950e5216045fb8d0f04fa14ac3b38ddf0c4237cc24381df064a275c5f184390926049a0acc00b101626ac23a89db058a14e4285829d031e0e6c4eb878d08ca230412086b110521b3441a883907a205640ad40998eee17ec04c417b82ca013a06ac05b0671025e39187a90e91012e6eb88df0a561e543b387291bbe16043108300806f375c2af8d010bc2345c3ca81570e52377c2c0876705fa35940ef8d5103a6172c2a3861511ad002e4ed8037012e002c4eb836513aa038408e818f009611d40df4097806e002c04b80d506ca275a06ac9db006e002c4eb80d50f1a1de44ea80e1076e0b5c3d9850b1182255c3bb81ef031e0a7423a839b0f8a041c0bd83d707b2123424c81fb02fe0c4c0bb81bd135604f43f282d1081d05ee23a850b0d621b341e881850ec21b3c31989b50c6d037e1d8838c8017002c4eb85f10f5e1e343bc400b81be002c16e415b830a18ca06fc0df13ae19940058d5d06aa276c23d8c3313ae2dcc6a48c471bae11c45ae8395017a0a8411d8c710d360a3461d8c4f100a143c18485670552229c68186a30bc207945f18deb09262fdc2a58d511aca23e439485811a1e37ac6eb8b5d19f209f429481891bbe37cc31085571c0e14f46ff8e01120a056a06fc00b006e0d044eb89db0f1a037c35487a913aa0edc4ab8223043a18043ac40df93b611ec6eb8d871a922d741ca8c33017a0a8411d8c710d360a3461d89d709262fdc5f1850906ae143c184800b08e235742b3856f06aa37ac5b98c4708b2340c35185e10f2a1ca42c08cf91bd6375c21b80df1bd6375c5ae84370b9635446b287671bbe37cc31085571c0e14f4700853b123a246c335852881bf172c6ff86528017275c1b289d70316276c00580df0a3207b40bd418b80ce375c6c389db006e275c00580df1aba11c46a48c3316ba0a8461d8395017a08ec2cb854903f20d546238c4f05521a4428783090ace15bc5f189d50a3207b43638b73056a124c5fb847b02060a146388d0303521a8c2e585e11aa21e546b2856b0ece377c2e38e0b19f231c42498bf716ba071c294853b0a7e381c21c818b038a343c10f40df80ce037a0c9c187006a097c12540df9182037a075c32d003a26d45138165006a0c8206fc9d706ca275c40580df11161e342ff877906de005c09f87a30b32262407540df8016275440589ab02ca11c46a48c3316ba0a8461d8395017a08ec2cb854903f20d546238c4f18e22014287830913ae361c01b8b73079a0ad42498dd717ee33e401a848f1a02040c2b48be3038e15bc3758d530a56237c47c87671bbe171c70582390a7e14ec6ae85288017275c1b2800a809f2e245c3875b022619bc027882908260a642d0404f8eb61e7c36e84ef0845002e02789d70f1a004400589730eed002e4eb878d00161a9c4d5804f12de037c008836f006e202c00b888b0ef21e8c1ea84ff08ea255c16480eb10ca1f3414f8193105205043cf820c801733e46388c3316ba0a8461d89d70f1a013c00887790f52311c6278355100a34046ae8d49001635943758d50801700dc23a89db08f6275c3c6804f00221de43d48d5d13aa361c1aa8c4718e20f545b989ab08e237ac2498d491bae30cc5fb8b5d0ece377c4ab877712de037c6878be300161d6c0898423030e1e7c0bb82991051049e013853c809f) (q (ReplayFast.packedGroup 6 0x1e8c3c38778810b0b0c1cb80de8107275c3cb8b89170e115433c86770b9e06da030c2f1108101764eb87970edd013e2bc85ac809b19cc018404b93ba26ac458898b10160d0a01ac3c3189d00c60ea843d1085009e279851105c5007610784c68033112c0bb40158a720f54276400b8032166c4eb83651016275c005801913aa09c402589db13aa0edc00a801d09fe0f3c01a80270106126409b80308097012c047815313b60b0c2528059076e0c3c3ee801d034602dc196886d06421084289851d013604f401a850702dd012e00d819f0cd100de11e85a28063054c25284ff079e07b428c802d04660fc4114402d877210fc0bb402793b6275402c82650d6e0daa00cc01913ae0aaa00dc78d0eb1006600c89dd03da002c4ea827106aa276c161847b003614e47098c710a5e0edc02c8b731bd6343c6eb8b5d072a30cc05e89d717c6039461d823b051a1a6c2b1802713b611ec6878b5d072a30cc05e801913ba006c6388b7317c60394146856304761a6c61d853913ae1e341aa8e1313aa37ac6eb8601070e1d646c38c47189e357440288f511fa11c467c804b09ca34043ad803107de22142ed402781ee0fd40798d5d013e11c41588cf910a223f42b3804f188e313c02588051b0e13946808371100e00c42f081e5004e1e340f6827106520dcc08a88a50b4e177c18e4027804e0dc44ee853913b60b0c27f802d118e133c08680fd0c3100b616189dd01f61be44da84890206094c4938750804f35246a88d65004e23e401640279bd6375c2a6852903ca13ac39481570b02377c17e818903be35c43a08d728037275c5f1800b13b600644ee89d5004e17940958e1308e2352467c82c308f60edc5b98deb1a1e375c5ae83951866025c05e80e5047615742b183090036276c00c89dd13aa009c2f28d4908f6343c0058cf916ba0e546198097017a2dcc072823b0aba158c1848c3b0256384c2388deb1bae35742b38665188e165c1aa8271189e21441fa88e90bc20794638880509ca35446b288f90e5206d42c0818905fa14a40ef827d03a6229c2a386a107dd006e6c383b3071a35741d085670ade09c407383f518e21a6c00d803702260132013c00b13aa00644ed847b0f1a2dcc619860118e2030c06283170eb2017417d8c471aba114c3308e1317c6009a02ec9dd067a0c5c37940279a92343c67c8b5d072a025c05e80e5047615742b183090d36009c02e404d9866039461d81d708320d5c402810f0499012e6878395012e33e4459856311fa03940258c3b09161452025cdd70ad215bc0728c3b189e20142728deb0bb617846a98795005b09f439488a70b02012c1f7401b93b611ec6878cf916ba0e546198097017a2dcc072823b0aba158c18480191bd61a6c42888e90035009e0728c3b189e18fc402401b9bae196c21d849e8033202c04789d70f1a23044d5880b02ca276c4ea83b7001609c402c80190d6e018c042860109ce04dc00b836f0af216cc24c401993b611ec0138d491a1e00645ae8395186602f41048b7317c6039461d85970016275402c8099076e275c3c68cf910a223a404b81f90fde0c246238c4f08e2202c4d582c31182384c13883551bd6375c030800300360c7c08984ad0b6e1f9c4ab8691120223dc49584e50266354412f88df005a21f4239402d9b0e1e546ae88571aca027c10a80f3005a01343c785a70c02101a030c0271a922d741ca8c33017a0064104809716e62f8c0728c3b0b2e07e43f7830908e2276c23d8d0f0016275402c8099076e275c67c885111d2311c6278e1304e20d546f58dd70cb635742f080d900161e3446089ab101605942ff888b00c2061c09e82310f3a080c04f857b0af216743f281bc81b3361c3ca82151aca35442728c711009023e0f781ed07c901864ed82c3095a05dc11080eb0fce001414c84a712ae10cc48088f7081e0bd409988a50cfa0f42013c39b1356276c4ea83b7058623044eb802703de042406c83c4804f0e6c4ed89d5076e002c1388059004e1adc04d81ff011e031407a813700c20472013c00b13b6275402c88c1076e275c08682c3073603f43c6850b003209c40bb83830366009c4608490804f15f4269834f004e0f14070411d847a07f2086c9db05860c7c38187c4821307bc1b34103886617d41c4887d10a503f64ed84a70866041a075c9db044205dc03e84768133002c4ed800913ad02161f8874f01e9006600c855081071c8c30083668033275c391801106cd002e00c859b00160aac4eb400b93b611ec5ae8395186602f4150823b18e21a6c67c8d0f10a230ec0428c47189e0d5440284e50a2a2dcc4ea89d717c60aa4453827d1aa6020c00580190a722772041ce130926276c23d8cf916ba0e546198097017a0a8411d855d18e21a6c26d885111fa37ac005801913ba2fdc6eb84710ad2237c0f285350a5e35746b288f90e52055c2c08ddf05fa06240ef808303a62e245c381130a8e04540868e0a810b275c027c7a90f1a1d243bc871f1195012e0898108803300641b289d6804f202c2cc401993ae276c00c800b004e27543c682c3076e00740338017009e02640f788c10096002c4ea8019004e1e344ed82c3076e0074033804f10160f94217842b0109012e00589d50032009c3c689db05860edc00e8067009e202c1f281ef005e1a1c02540998f1a0262042c02f0ec2) (ReplayFast.packedGroup 6 0x5cc26d848f0cda01bc6eb856f1a1e186c2c688df0f2a052c3b38d5d1ac901be000805c80a331c4000817f13b60b0c23d8d8700a20edc0378b731aba025405283a505620e2c061834504c215d40fa805d1bae11c46a48b5d072a020c67c88b317c60eec223869b09b60ebc2b789d70af2053413882e5092607cc687885111d217843ca81b10ece35942c6861b05be075c071845504fe01c411240a58002171405589d680e304c403884c30825025617289db1aba01bc5b98b5d072a020c638800119f222cc23d8c4708e235246c38bf70542111c34d84db075e01746eb856f13ae2f8c249818e80df014400085fb0f16275c2bc84e70c7a0fb2028c0511bae2d741ca808318e233e44598b7113aa199c38584470d36136c4ed847b188e0b942388d491b0e35741d7856f17c600d46878553091e186c0d9405180ba000600088c513ae1172000c9db01be0edc16182470002293c05280c90be218041e282b1022209c402c83f5035a275c2e2819f11861e2c32e814908062114309899b090a01bc13c8179030e1a7c02880950dcd044612385c513b6037c00080a5076e0b0c06486010562067c52783c51186255c32e8149080621143098997133621844eb84850c661924088825e8193029412388c30f16197404b87790292275c3d886e10b8a12144a082790d7d029642587128067275c461899d076a24fc34983bc80030b944ed82c301be04b412383b708f611c42e28d4918e2361c5ae817b000217c430082b1033e275c5f18565092600cc4eb849316ba15945f185f108f60b942388d490f160af43088b89037100ce21181b8800305ec09682470002029406780c90e7a266c06f8d5d0f16163c3bd87b10f461b540198525092a070a064c247025a05ec00080a510ce037c4ed83b70586059a037c0c900de0cba0cfc8631091063e28481b48223255c3c580d900de044405b857b0f62132c37086730b9d0296052873d0f161dda019cb73132e375c6c384711a922d741ca808318e233e44598565088e1a6c26d83af0ade275c2498be304e2255c3f288c305ca00cc4ed847b05ca11c46a48c711b0e2d740d186ad037100ce6f588f70aee26d408e8033038902964ed82e5058617143c580a5031e166c04a873b13ae18cc27c840d096e22940bc848912762504030869f04f21b9a0c7c78b0eed04b634a841c8107311c1aa84348067074c09c87290f2a178424782df03ae189c0414001883a05ec123818f00661cf443389db0586037c00088c3076e1714096829509320a7c0a4870d07b900ce0c7817b083a276c6ae824708f61cf46eb8d8719f231c45ae839505420684223869b09b611c46a483af0ade2fdc4ab82e5014a1bdc0198b730f5e17b45f2850905be123c2f08795033e1d9c6b2858d1a1e186a019cdd71b0e0b9416e80a519f231c45ae839505420684223869b09b611c46a483af0ade230c687885111d2177401940a590c602920c7c78b0eed059e4618001048e1714096829509320a7c0a4870d07b900ce37b8b5d05422fdc17284711a92067c0b387670846343c6b280330b1a0b7c202417b848e276c06f83b7058617140bd899d048e1c3c2e281bd0fae107c433818e837b2674123870f109605d4177818e82f718040bd869481bf276c23d82e508e235246388d8716ba0e544ea8b710cce1c2c22381a10d3605cc2878cf9091e19b4687861b0b1a237c3ca821b037a31c45ae839516e22754333870b088e1a6c6a4817319f2123c23889db08f6343c30d858d11be0684287866d1b0e1e5410d8d5d08f6343c1728d8701be166c6f541bd9bae052c3b38d5d1ac905ce6238172836b0b7c0da4117911e173a06cc0d900de1b7a036c27d0211006627e829d022e11fc03680191145044e2fe804e80331d6c0898019022d051e1108147047e08aa0acc39b02b1049e6f58127056a13c20acc2c30ee1045635c81150ade15dc238815882bb0f4c17040df88e2352406f815c821b11c4086412382461b2a0dccdd71a1e0e540d0856319f2111c34d885111d219b42b78b7303ae0b7c30d858d11be1e540d887671aba35920afc15f04be11420dacb5d1bae361c24785e10f2a06c43b38d650b1a0f4c0f88b89170e1d6c337878f0ad604740e281d30b3606d205bc57b00de044405b41b5890204e20d9c58d0bc235943ca81b2829715fc37a811d0296077a0d9c7670363375c0cf41a9926624bc3fe8358833f15fc37a811d038a052e0e9813902960ad46f585ee8327190c0c94199881629a40dc41679bd6032406687310662375c0b341938c8209ea0c7c9d7127e1fca0adc8510c361ae408a856f0aee11c40ad418b8f2e06c20c4cd87115a1cda0bdc2b101c905be703813e80a70b0c2ac8053074a0e4a0b3c57705d9057639b8581023a077c0e9837d027105662f0811d0f2a05640ef415b8bc204743ca81c502b31ca409c81d2803f007c0a3816e82af383424341539c1a0aca0a5ce0d0df504fe7068438827b382c15941399c161bea099cde11be5049e6ef853e823b384c17e411591fa1532087c51f0a99043628f85688213172c6a9410386761dda07ec13904d503d637989dc81e704e41c24015802a2772078c9ab0d0903ae4a084fa81cf0edc32c40e5933a1bf2070c7fd11161edc2dd865481bf33e42d740d981e2057205bc671099502663eb841e812f)))) (q (q (ReplayFast.packedGroup 6 0x142018c0010092007c19e80b8804b1ca4012401f93ae17fc01d85c51116201c02780eb12ae007c39687090e561e8c3a588c3112a1d14018403b8bfe275c3c582910076047c000405393aa00042f8847500a5016600082c50692091c2bc817c80a717143cb80490b1e12a439980cf018e033400082c50f5e01641a4805280930b944ee40438a66126c1df402797ee025a012c13d0bde0092009c013004e277438d882307c9009e4ed8043004e004c19e80488087192c3b689d4804f004c1a483d513b60b144eb8789015a17ac328805f12ae0e8c527833d00e6275c009833d08ea276c16283a306920f5405480790986010c05684bb13aa004c1bf83750692255c4ed8185004e04040f580f70f66016c1f6887f04b1010e1e3829f008501e64eb80130f1217ac527834080e7192c4ea87af03321b5c1938369010607b430087150fca230c12f847d0116021430b85a504f6064c4da82a7013e1b6c11380fb04a202d43ea83fd09ee2494420807308521ce40d34061827a00960b78024804f032c06389d5020207ac07b87b301a9004e00983a313b60b0c43a876d13a9004e0138013009301241f687a3100e255c4eb878900be03ac3bb8719035224ec13c85c5111606ec4cb856c80931d34441865c804f12ec4ea84af0032276a012c1d303bd006629c830c8027004c4ab84bb13aa0b944ee808713b60eac4eb8789049e00643bb83ed0e321ecc0d48489058602ec0f580948027275c3c4801313aa1ebc30487788027275c3c4806113ba021c4ed82c50026275c3c4806113ba021c4ed82c5018a07bc01383ed0092009405489d6804b030c23a86c309fa061445181c905c60f444da86d10d9e00943194049818a07bc4eb878900c20122013c9d70f12018406281ef004e277403c89db010e0b141d580a901860a741a381210c3e0c6c296826d043103164eb89db0f1201844ee8087058a150c3bb87b30c3e02a4061c3ab08ea0252030c71b0bd60182054c2c7042e02a4058860b0e5502e635a859511b900ce29d80328157174c23d858c814b11fc12d409d8f5e1332013c02713b9025e4eb8be30b150066306860b0e9a006204ac4fd0d9a179c2ba40838dda15c2038c489039501b6623806d0aa501be4ab819880db034c5fb89d717c6124c478850080c711c446f406193ba204c0b5405987c218bc12f8060806715fc093803280a31714300869511760392027c88b022500ce099858102ae077c192813f1c0e00cc29e40438bfe205439e8638806b1d7406e817480670df46eb40018002002c45789d7127e12f200fc89b02c5000600089d713b600cc38b87190f6e094c244801f053a05642a74033922a000200fc0010f6e094c49d86c50bfe1e2c2e2888b100e08b43a5889b112a00c40a1872c80331174374400180020b944ee4001800200640c189d5003e180402189da803f00643c587588033000400c85f113aa180402189da8033000419e805100da13f44eb803307da276c02180c5018615d429a852f003e1e2c148803b050e144400c89b51aba375c67c8c7116ba0e545f183bb088e1a6c687885100b20edc161847b0342136c0248deb0f66311c6c3806f009e15e44478891104e139c31e814300c62dcc2be80350912154c16d83e30c36046c08a812302e2070a037c3670e320fb4395835912ae197436a8154806700044eb89d50f160fb4019804f0af220b441384e70c7618d413d403393aa275c0c585c500020d9c38c871713b60b0c1f6829d07361e2c3958359048e1f94242806f091202e4019831f0b7e148a037c5c505861e940ac8877055a198c31d8635105a22440b6403393aa199c5ae8be3188e2dc401a89d718e2154c1ca83bb088e1a6c67c844f00da276c23d8d0f0c36000402885350a5e007c6eb81a10a1e00ec19e878b052201246f58d870836357408a401f85861e2c4eb829100760a741cd805d0d2624fc359872b07f2229420483ff07e61d7c2d38511063e007c0bb8185006501b6623800118e22d741ca89db01ce27545b886670e16111c0d0869b00da375c5f180350aa6143c00081e113ae00ec19583cf1bd6357407389d5058611ec6c38cf900de0a746ff8e0107d6246c48e888680df343c0ad406d8002276c07389d5058615844eb86b307360a74260832a80a3311c000833d18e2361c3c58b5d072a2fdc150844703421a6c4eb8be30926142416f850f00a201bc6eb84fd00e214d429782ab0bd62dcc4ed8d0f08f6010c47a80c3018a07b42ba82871aba144400c81f10ba61ae4087856f087617843ca814b0ece01b46b240718002014407389da80df255c45785f30fee1002028c9d705562752000c0010e221502000c78b13b60b0c000817f0bf601443bb877905221ecc03783b700e2016402e89d7009e15e444788910562139c061863d0286018c2ba87b30a5e14d4161878b0f621b4c15b84f907c6268c4cb886502821cbc244818d1232104c20a84bf0526051c04e830f035e1642038c78b000217ec3bc8b5d072a31c467c82e508e235245fb82a1012e1ec4223869b13ae2f8c02e804f092614246eb888f11220b7c0e1848f1aba2d741ca808311660a84223869b09b619b46c3856f0bc21e542b5811d03be074c09c87290b3637aa037cb5d072a020c6388cf91166276c23d82e508e235246c389d516e2199c38584470d36) (q (ReplayFast.packedGroup 6 0x6a021c275008500460f680110571006e00d8000808f1eac0ec86a912ae06ac37185e302ea04ec0f1403b8aee00ec09c804703bd004e1a487d2800f004c0034047864a00440e9400980122772020c01100ad00960088024802b004400a403b8022047201bc01101e900ce008859a805f004440d401f80220d0200bc01101f5003e00884a2801700441434009901633e4008800b033631c446081450aa230cc0048bf7093a082434d84db06aa311c0238b730b9a16d44028d0f0c36113c4ed847b0d7204344ea801700820b2c1d1887b08d2003c1db80fd0176124c6c389ab08e2012c01781651bae0174029856f03d62f8c01380370f66007c4538d5d1a9209f42f0852900761e5401940478022002c004801700de1ebc2c289db008e00444608145005d011e02e81851356098a004c0170012276a020c0171356276c00480470022002c00b88c11356276c0a28165011e00bc020404793aa01bc0ce809c808311d42ff80bb0596072c01f805d04aa04d43c6809b04ce011c3bc40178022230400580410956017c3da89a712aa005c1fb89db12661de40f7803f009a0cec09a880b02c9017e02084ab11821214008800b1356202c04780170b7a164c0ea89db06a600fc3a18645009a0cec09a89ab02c90106008800b13aa02ec4ea89db076e004400588c112ae24ac16789330912276c0e58013135600bc00b82f301f21e34343402f8022230400589ab1016023c0b2807e8033276c0e5895708d5002e025800a802f2774460802f07ed00464ed801112e61c6c0f78019002e000427f807f007e010402684bc8023275c008878d0eed006619d801913b6005c000864b13aa245c01787790f5d01462e8886705fd00ee4ed847b1a1e33e41aa88050c361634619845904fa11c446d402d9aba11c4293401980b613fc00b8001118200444ed8019005a0b3c3fe87fb03da0abc081813503961242016c0171182197200cc01713b600fc000401793b6006c1d182cb005a004403089d700be27543d783c903da16144058017003222c429c89ab110200ec06681850c0a01441e0862301820c4413086e501e501864eb800913b5017e4ed80170c96006a006c0bf0019005e00c89d7002e1af43928216802f005c4eb4019803227543d780110ef21e344eb401993b6275c27f800b002620040f680110032017426a878d0ec1016e0098006805b006c4ed84970a320f7c29c805f01760edc4eb8061002607b427f858700fe016c218802d04c2015407b810100b900b60a88053046600b2030c01b13b614e43f6805f8022275c4ea87af0f1a1de202ec3a301e5016e3c6828e80b3065c102405793aa0ae4082405383d2015a00dc53900350136244804c80a30e8c02886170692201c1c7405187461c142c4404f90d20afa026c2c3039501262cf863302f21a7c20b403b80de05e2018c0ad000d00a667c847b0336158a00fc8f10fd62dca005c0070015006e00d801f002200a426a84e113ae019c000878d06ca1de44ea868b0f660cb2014c3030035007e16e801b800e002c0fb801b000e002c45889ab0e62146c20880110002275c3c68365066a005c1b3877913aa085c4ba896f0f461ec42ca85051122223c53582e90c8e1f1c3eb86cf0cfe21c200dc01b000e002c0fb401b800e002c45780290e62007c19e834913b600c41db8001059631c400d8007001622bc398833d04be255c1a48001111600ec0f687cf0752167c28d850d150a16ec41089b50d4a03ec070827302fe0fa200dc0491366079c28282b10c02006c4eb40499b0e001c005833d08e235245ae8395186602f4150823b0d360a343f78d5d075e276c6f5837d188e0d542da88050abe17843ca821b0aee012445382a88093361c003800b08e235246878deb06fa02ac6b281890ece0184099853b04fa14a201dc8071116001c00580cd019e1412018c9d50f5e17c44eb878d0ef100a600089db0d81007e000801589fe0052003c9db0092007c0008539058a013c3cd834500760f54018876d13aa0edc30080e905620e3423a85c5009a0334063818504ae184c0af850d053e0974003806505ce00a417a404d803e012400080310a721b044eb876d13aa0edc162804f0c0203a4158878b0b8a255c02f8695033e18cc026804f13ae012400f80010a721b043c5876d13aa0edc162860100be1a543f285f70bf60d644ab80e908ea061c0f986d9036e102c45287b3124a016c21684e90d6e03dc0bb829f102d01360bc834d016e15ec06c893b128218943d8804c809f00c40008049003e14e401d86c118e22d741508bf70f161e04094869b072a0684623876d16e617ac6ae8dd708e235246c389d717c601b4249850f19f20ebc247856f0bc21e5402780cd019e108c0f8815d1aca1d9c2bf86f500a20b746f540519aba11c42f7815303be074c09f853d0a7609f4294404f803e361c02480010076357401884710a721b046388b5d05421e2c3c081290d361db45b9806d1a92171467c848f0bc21e546eb83950342143c1d7856f0bd61de43d887a308f6013c4eb8dff1c020cc448c834d022e03ba027c04f0b1a343c30d404f8ad635943b3857f00c217bc16e8dea807700c4027886700020b14024801f0a720b1c01d85c50f16275c02e805300b2026420e404f915e26743c589d70c9a07dc0b0403b8f3617c41a489d5076e) (ReplayFast.packedGroup 5 0x3e4ed8019000200a44ea800f0cba008c3254029803200a43d788c511861f243bc878d13ad00a632e86e1059e122400080310f5e008419d85f10ef100160028056801f000421889d50032000432580010e9a003a011c0010862220c0074021839600fc02b40198012275a00bc551002e19944eb401793b6000432589d5002e1ea430387790c3a00f200bc9db0002192c4ea83a30f52005c4ab8359125600640ba814f004218043bc8017003205d400089db0c9627544ab83591256053c37086a912ae16e44d987a711320d4c481886502d21e144eb402185861cfc527873507210066059868c802f00644ea8017101a02c405787210c061dd4023401993b600040ed864a802f00c427f85d7101a26cc0c089db0d52255c00087a90e421d540f6823700a60b6400b89d5086202ec1db822304e206b400c860b001d006600086af01b6035c10240178c06012c02c400f800a017a006cc4708f1002e00289d700be1e34147400593ae005c1e0800b100e008c4ed800f06321fec3fe800d1a92343c1aa81cb053213d400c8023001a276c0e5895709121d4414c80a5002e0f0418c8005009a016c01a88670c6600a41d187af0baa0bdc0e68045097200dc03e8020806f120c27f89db063207b40ca80a707621bba01ac3c10f0600a200cc0191bd60a9447688eb088a013c42e4029876e275200bc04d001600340078023002e275c1aa89db1a1e35243fe87fb0a3237ac00c831908ee1f9c03b807d13b60c642248489136a201c002887d0746049417b80450043093c27a8633118e12e427f87fe803311c40148d5d075e33e419980050042013402d8c33049e255c24e8dd70cb6072c2448be30e8e06943f4823b0032311c2da890d18e2214440288e90c3617842c681e51aca022401d40198f521a74076803502f1005e006804d03da13fc00c88c7002d008e4ed802100460172007c9db0042008c02e800e803b04dc00e8052801f00344ab89db00e224ba006c2c313b5002e026850301220e7c005808d01020cf41ad400b93b6008c1cf800b06320a5c01082c30ebe00e4006804d073e140c048829700f60cf41ad400d8a420eb418a88690696013440381ed04f6027c1bb800d006d002e4ed839f0122003c02689db073e016c0488503059e1d7c08382eb012610cc463800b067a0d6a007c00f009a140c0468081067a0d6a007c95700c20a5c033400b8122140c0f6835d06c20d2c007800b014602841004067925e1a0c48486ba80c3116c230810680bf276c026805b13aa07b427f805700fe0cec0bb87790f6602ec0f5405783da16aa026c00913ad012e19d877e806b1c1c01a400d801a))) (q (ReplayFast.packedGroup 4 0x219c00783c109fe0de41c080f106a21f9c2318544802f005400989d702561ebc2c28007003214e400d84ff01e20de400b82628033001c00582d703da004403280090a72006c1ea80f109fe00540c8834504c2275c2d4802b003a00541a283d503da0b5c29c81910256006c1db836313aa1ebc4ab8018803b0e34010812b0f5e1614037801c8043275403580f6803b0b5c008825f0c2e0d4423183fa802f034434780488017006c2ff803f001500461ea89db000e005c00882d70a7219843d78957003607b427f801f002a06441a2801d003303c42d489d70b12066418240178746006a008c009003610c402f89d5076e006c05d82d70a7217fc10983990d5e0e9c23685390022275402183b7003602ec0f684310012279c020810b00aa05dc09782608013276c00d82d70011003e2c2845e801311d40e540058012275a000c00713ae003c01089d512ae006400281990f5e020c1bd8c3316e2034c00b8c71001a0d540948c470b6a243467c844f04ee07e428780331bd6361c00089db1a1e00fc23d861b08361ae4086802300c61e5410d81890075008e6198109004e09f2002c02113aa006400089db0c12099c01f8005000100864ed80190002192c4ed80190002016c01f82c3004200043a6800a8043197427a802304ce0082013c027114d) (q (ReplayFast.packedGroup 2 0x7c01780f100d20a3411d83810a2e01d410582111bd61a6c00184310232003428783af0ade005c5b888f108b2157c2f08795003a195c016401d9bae1ca42c0802508c60144198401781760edc07f400f8016006c007864b13a9003e09589d7002a004c00887af000e006416b80090a72006c00b80cd019e) (ReplayFast.packedGroup 1 0x1400089db09fe001c0078dd7002a0cf42388d490026002c0958bf717c606944eb84930bf2113400c8d8705ae357400880090a7231c400d8c3306f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000a050000800840020000000000000200840200004a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000a050000800840020000000000000200840200004a0100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000a050000800840020000000000000200840200004a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 58, 77, 86, 91, 101, 157, 170, 175, 187, 204, 206, 213, 215, 231, 235, 250] 0x400088000a050000800840020000000000000200840200004a0100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
