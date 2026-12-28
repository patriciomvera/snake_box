import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd219431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235469895)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1322240c809)) (.fork (leaf 0x15229c43827) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21bc34851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13623c4688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x119802)) (.fork (leaf 0x16e2d459833) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x19a32462885)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17627c4e89b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f636c6989b)) (.fork (leaf 0x3043085109211421842083) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x19231c24847)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1e43b867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x42004)) (.fork (leaf 0x1141a1) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a626c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbb56f238)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1822fc58841)) (.fork (leaf 0xe21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1b22844c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3346588d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744c891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x20238450861)) (.fork (leaf 0x13a2344280d) (leaf 0x133836))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5d642c6)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1ce32463847)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3746685d)) (.fork (leaf 0x3185309611021c41006) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x16a2944a885)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xfe1f43d86b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2644a885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 1 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xee1a433863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e25c49887) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1b235c69897)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x3a06c0a813)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346584b)) (.fork (leaf 0xe21a428831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1c2374688a1)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb355f2bc)) (.fork (leaf 0x1762cc51893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1181c5)) (.fork (leaf 0xfa1c43682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13a26c4581b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a2944682d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1a233c668c9)) (.fork (leaf 0x10c177) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x43)) (.fork (leaf 0x1c62cc51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf61b435863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b22844c819) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1da3346284d)) (.fork (leaf 0x108175) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1822844c891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1da394718c5)) (.fork (leaf 0x15e23c4380f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb85692d0)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1422744a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15222442809) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1ae35469853)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x10a20c02803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13783e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc3d8023c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5b83f)) (.fork (leaf 0xea19431825) (leaf 0x120890))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19214424809) (leaf 0x13e23c0f80f)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e21c436869) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1c237c68861)) (.fork (leaf 0x15626c4788b) (leaf 0x132834))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb155b2b4)) (.fork (leaf 0x16a2cc51893) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x19231442845)) (.fork (leaf 0xda1ac2682d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3105209411822042804) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xe21b42884d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1be33c6388f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5a034)) (.fork (leaf 0x1c62cc538a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a62cc4d893) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xbc571238)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22844c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235464899)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc21741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ea1f43c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1822844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1d639c71863)) (.fork (leaf 0x11318d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11b886)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1422744d81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15226444885) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1422744c895)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1e234464851)) (.fork (leaf 0xfa1ec3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15229442825) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xc1d7c23c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1101bf)) (.fork (leaf 0xee19c31847) (leaf 0x121892))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1131ef)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ba344668cb)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846c861)) (.fork (leaf 0x15a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb4561234)) (leaf 0x1161b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1942682d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14e23c43883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214424811) (leaf 0x15229444885)) (.fork (leaf 0x1622bc5588f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1a233464891)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x73)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a885) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xbed7623a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x10b133) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1e43b837) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023f4788e1)) (.fork (leaf 0x1c230450821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10615d) (leaf 0xba56d2d8)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d234464849)) (.fork (leaf 0x10716f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1422744681d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1922a44c889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc708df)) (.fork (leaf 0x1822c454831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae34c49853)) (.fork (leaf 0x10617b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3a05406805)) (.fork (leaf 0x16e2a453887) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e2644b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc4d82302)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1ae2644b887) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12c828))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e29c51827) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc28831) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb0559232)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1aa32462885)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3846e8db)) (.fork (leaf 0x113183) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc214427849) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xbbd70238)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1822fc50841)) (.fork (leaf 0xf21c434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22644b819) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17626c1d81b)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1e43a865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c22844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10be10266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6d662ca)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1c437867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1422744d88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15226444887) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1d232454889)) (.fork (leaf 0x17e2bc5388f) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1c234464891)) (.fork (leaf 0xfe1f43d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x11e80c)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 29, 77, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xde19c31847) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x16e27c4b817) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x420740c815)) (.fork (leaf 0x1d22c4548a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1e21c434831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1c237450861)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11a884)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1da1c43684d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1762744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746689d)) (.fork (leaf 0x18e23c44887) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2b44682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1c2344668c9)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x64048)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a4648a9)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11d88a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 1 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782e050040)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x820f41882d)) (.fork (leaf 0x1762ac5182b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1e43b867) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1822844c821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea394718a5)) (.fork (leaf 0x1422444788d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xb956b2d4)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1d2364648c5)) (.fork (leaf 0x1de1c43782f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47687d)) (.fork (leaf 0x1422744a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x19226448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a2334648c5)) (.fork (leaf 0x1822c454891) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1aa34c49853)) (.fork (leaf 0x10117b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x9211404805)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13e2644b893) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xc458123c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2644b817) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x19e23c2780f)) (.fork (leaf 0x1622a4538a5) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e21c436851) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x14227c4d88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c237c50861)) (.fork (leaf 0x13a23445885) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19a31442845)) (.fork (leaf 0xe21b43282d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1762744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3105209411021441004) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1de37c6788f)) (.fork (leaf 0x106a0b) (leaf 0x129822))) (.fork (.fork (leaf 0x18210418821) (leaf 0x5d03a)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x20230458841)) (.fork (leaf 0x1d21e438869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13225444819) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1c228430821)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ba3346284d)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1822844e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d638c51863)) (.fork (leaf 0x15e2444780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xfe1c43784f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ba2744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13222442809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1822c4568a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1201c02803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xc2d7e23c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822fc588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc76871)) (.fork (leaf 0x13225c4a889) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x16e25c1b817)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1da334658c5)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x20238468861)) (.fork (leaf 0x15a27446885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb4d622c2)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae32463847)) (.fork (leaf 0xfe1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18e25c47887) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x13a25446885)) (.fork (leaf 0x17e2c45788f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e2384688cd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7c078)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbfd7823a)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x12621441803) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1131ab) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023f4708c1)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a626c4a893) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11c888)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc36869) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1ba2744681d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023fc788ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x9a11406805)) (.fork (leaf 0x16e2a453827) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc6585308)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b46686d)) (.fork (leaf 0x16e2644b887) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ce2a453827) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21bc34831) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x116a2b)) (.fork (leaf 0x19623c4688b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x119882)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x19a32462845)) (.fork (leaf 0xe21b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x110a1f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe21a428849)) (.fork (leaf 0x1622b45582d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x4c018)) (.fork (leaf 0x1c629c528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xbb56f2dc)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1422644b819) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x19a32c4684d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a2b446885) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xb65652c8)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x19231c43847)) (.fork (leaf 0x1de1c43786b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023f47d87d)) (.fork (leaf 0x1422744d895) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3744e85d)) (.fork (leaf 0x13222443885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1b23244c889)) (.fork (leaf 0x17e2bc5588f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1f43d85b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a2a452885) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13225442815) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xc157b2f4)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xee1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16e25c49817) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1a624c29813)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0x1e21c434851) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc6f87f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c237468861)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11a804)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x12e23c44887) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2b45282d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc3a869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xc3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1d2394648a9)) (.fork (leaf 0x13a25449885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11d80a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608be1782c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1762ac5188b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a3144684d)) (.fork (leaf 0x10a175) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1c230450899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1da394718a5)) (.fork (leaf 0x19e23c4380f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb8d6a2d2)) (leaf 0x17e2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1d2344648c5)) (.fork (leaf 0x1de1c43784f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f47a87d)) (.fork (leaf 0x1ba2844e895) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6b85f)) (.fork (leaf 0x15226448889) (leaf 0x104e02262))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc608bf)) (.fork (leaf 0x1e2304588ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1b635469853)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x3205404805)) (.fork (leaf 0x15229c51827) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x114195) (leaf 0x1378be))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3045f8af)) (.fork (leaf 0xca18c22825) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2644b817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x15e23c1780f)) (.fork (leaf 0x1131a7) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b428831) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x2023846f861)) (.fork (leaf 0x1962ac4788b) (leaf 0x108609264))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16a2cc49833) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1ca33462885)) (.fork (leaf 0xe21b43284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a26c4981b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3105209411821441004) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1da2c45688d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6388f)) (.fork (leaf 0x105177) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x5b036)) (.fork (leaf 0x1c629c51883) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a62cc49883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [90, 73, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1822c450841)) (.fork (leaf 0xf21c434849) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422644a819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c236464899)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c23045089d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ce38c51863)) (.fork (leaf 0x11718d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb7567236)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d2324638c5)) (.fork (leaf 0x1de1c437867) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c237c6d85f)) (.fork (leaf 0x19226444885) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1622b4548a5)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e238468851)) (.fork (leaf 0xfe1ec3585b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16a2b452885) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13a25442815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xc257d23c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 2 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x118a2f)) (.fork (leaf 0xee19c31827) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x1422644b895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13225c0c817)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1da344668cb)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c236450861)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb45612c0)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1b42682d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1141fb)) (.fork (leaf 0x17626c4981b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x14e25c47887) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x19231444885)) (.fork (leaf 0x1622bc5388f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf3)) (.fork (leaf 0x16a29451885) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 1 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1101f7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be36c6989b)) (.fork (leaf 0x11621441803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x820fc1e83b)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023f4788c1)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a625c4a893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10915d) (leaf 0x11c808)) (leaf 0x1ee2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f4788ed)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b634c49853)) (.fork (leaf 0x10c17b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x5a09406805)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3c47686d)) (.fork (leaf 0x13225c49817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc5d84306)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c43817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1ea35469895)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x12223c0880f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b434851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1c237c688a1)) (.fork (leaf 0x15623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762d459833) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca32462885)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13a26c4988b) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x115183) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc21742884d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1be33c6588f)) (.fork (leaf 0xee19c2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x54028)) (.fork (leaf 0x1c62ac538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a626c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x2023045f841)) (.fork (leaf 0xe21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422644a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x820f41081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1e43a855) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ca38c51863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce31c43847)) (.fork (leaf 0xe21bc3384f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1922a444887) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1c234464851)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2a452825) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744a885) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11e88c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xde19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x16e25c43817) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322540c815)) (.fork (leaf 0x1622a452889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x19a32c4584b)) (.fork (leaf 0x1e21c428831) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x14227c4e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c236468861)) (.fork (leaf 0x13a24446885) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb3d60234)) (leaf 0x1141b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x19e32463847)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x10f1fb)) (.fork (leaf 0x1b62744d81b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3846e89d)) (.fork (leaf 0x12e23c43883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe218428849) (leaf 0xf21d434865)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x6604c)) (.fork (leaf 0x15229451885) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23a454869)) (.fork (leaf 0x16a25449885) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xbe57523a)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xde1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe21b41882d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1e43b857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc708c1)) (.fork (leaf 0x1c230450891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1622844888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10215d) (leaf 0xb9d6c2d6)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2364688c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f46e87d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1922a448889) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1e2304588a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1b635c69853)) (.fork (leaf 0x102a03) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x107145) (leaf 0x11221404805)) (.fork (leaf 0x15e2a453827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13225c49887) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x3205c0a813)) (.fork (leaf 0x15229c52889) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1e21c436831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23746c8a1)) (.fork (leaf 0x19a23445885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762dc59893) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xfa1c43684d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1b634c2d853)) (.fork (leaf 0x1da2c45682d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x108177) (leaf 0x1298a2))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x60040)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c648a9)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbd5732e4)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230450841)) (.fork (leaf 0xde1b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14226444819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1111d9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1c628c31823)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1da3346288d)) (.fork (leaf 0x105175) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19e23c4580f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b2344648c7)) (.fork (leaf 0xfe1c43782f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1922a444885) (leaf 0x131832))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023c4608b1)) (.fork (leaf 0x1622b454891) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1131d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15422805) (leaf 0x2a04c02803)) (.fork (leaf 0x16a29442825) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44a885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 82 [90, 66, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x2023045f8b1)) (.fork (leaf 0xf21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x13225c4a819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x14226410819)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c23045089f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234450861)) (.fork (leaf 0x19a27446885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb55632c4)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1ce32463887)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17626c4581b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa3746689d)) (.fork (leaf 0x18e29c47887) (leaf 0x130830))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x19a31446885)) (.fork (leaf 0x1de2c45788f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466851)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x7f07e)) (.fork (leaf 0x15a2a452885) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a2644a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xc057923a)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 1 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13e2744d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x3043085109211421841802) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xa213424845)) (.fork (leaf 0x1622b45588d) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4708c1)) (.fork (leaf 0x1121a1) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xbad6e238)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21bc36851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1922a444809) (leaf 0x106605408))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x16e2d459893) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11e21c07807)) (.fork (leaf 0x1ce2a453887) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc6d8630a)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe5f3813f827e0bce3358ac481fb010c07ec2d301fb0a4c07ec2e301fb0bc407ec2dd01fb0bbc07ec03b01fb03f4179c1a505e730d4179cbc505e7313c179cbdb05e731ac179cbef05e7312c179cc0105e730c4179cc111841010e02182f385de308a021c04305e70b74609404385e2010e0218c0285e30b8c178c2f117e50b8e17182f385262f72171c2d305c70b8c5e542d385860b4e1698bae85872e9c161c2891751069662c81a5834a315a011c02305870bbc161c2dd0587010c161c2f105870a4c161c2e3058731b4161cc6f0587315c161cc59058700ec161cc4f058703f4161cc350587308c161cc130587300c161cbf305872f74161cbc9034b2eec0d2cb01177903f662c80fd98ae03f661380fd962e30a201dcc590077315c01dcc3d00772c6c61f4023804600ee178803b808600ee177803b85ba00ee149803b85a600ee629803b98aa00ee61e803b987e00ee0d2803b97ba00ee5f9803b980600ee609803b984600ee61a803b986e00ee613803b985200ee610803b982200ee600803b97de00ee5ed803b807603f65d780fd978a03f65dd80fd977a03f607e82c38c3a2b0a01dcba7007700ec5d441a585c6069616981a5979206965e581a5977a06965d781a5834a2ea2011c2c300470bbc011c2dd0047010c011c2f100470a4c011c2e300470b4c011c2bf004730e4011cc3b0047309c011cc230047304c011cc0300472fc4011cbf300472f94011cbdd00472f24011cbcb00472eec011cbb10047008c179cb9317310bc614982f185e22f7a149cbd305270a4c5ea42c385de0b0e1618c2485df305c177c00318310b0e16e82c38586305216ecc0705bb0a5460442c380860b0e1618c0480870be4021c2f100872fd4021cbf700872f94021cbdf00872f4c021c04317a90b0e16182dd85f22fe2161c2dd05870b0c5f142dd85de0b7616e8bd085df0bcc177c2ef17710bce17d82f385e62e9217dcf9105f73e3c5c842f985860be61788be085870b74161c2c3179d0b7617782dd85ba2eda177c2f305df0bbc5d142f39f1e0bce7c68b8e85e30b0c178c2e317990b0e16e82c385862ed216ec2ef05bb0b745d042ef9f1a0bbe7c58b8c85c70b0c171c2d317650b0e16e82c385862e7a16ecf8b05bb3e245c542d385860b4e15f8b9c85873e24161cf8717110afe7c382bf9f0a2e1a15dc2bb1e990af67a582bb95b23d22005c00b1c4d0ace0058e248563002c71142af80163882156ce1f00172b4470d40098012002e5aa800a85570024155cb530015001e004800796a2002a002c005000f2d3c00342a3800a0a8e5a68006853b001414ecb4b000d0a6e004829b965e002a001c00500072c4c00340018002000e58680028533000414ccb0b00050a5e00082979612000a14ac001052b2c1c001429380020a4e581800285130004144caff00050a1e56d828795a62baa142cad9050b2b44574428395a60a0e56d8ae685032b44140cad915c909fe4f3800a84fb2794005427b93c6002a13cc9e1001509de4ef800a84eb2774005427393b6002a138c9c7001509be4e2800a84db270c005426b9376002a134c9b30015099e4d8800a84cb002c132c9a50011098e4a0800684c324e4003425f926a001a12ec931000d096e48e800684b3246c00342579232001a129c917000d091648a80068487244c003423d9222001a11dc90f000d08d648680068467242c003422f920a001a116c901000d08a647e80068443001c110c8fb00090876003821d91f2001210cc007043323dc0024217800e085e47a8004842b001c10ac8f30009084e003821391e20012108c75b0005083e365800a841b1b2400541fd8d8e002a0fbc6c5001507c6361800a83db172c00341d78b92001a0e7c5c7000d07362e280068397170400341c58b7e001a0e1c5bd000d06fe2dd8006836f162400141b18abe000a0d2c5530005068e21f8008834310f4004419f887600220cec4390011066e21b8008833310d40044197886600220cac4310011064e217800882e7105c004416f882600220b6c411001105ae207800882d310240044167880e00220b2c4030011058e200800882c30ffc004415f8012057e1fe800a829300240a4c3fb0015051e004814787f2002a0a0c00902830fdc0054137801204de1fa800a826b0e3c0024133871a0012098c38b000904be1c48004825b0e14002412987060012093c381000904861be8004823b0dec002411986f2001207ac371000903061b78004817f0db400240bd800a02f61b180068177001405dc35f000d02e619f8000816f0cec00040b586720002059c337000102c610a8000815f084c00040ab84220002054c1a30011029e0d08008814b067400440a383360022050c1950011027e0c98008813b05ac000409b82d2000204cc1670001025e0b08000812b057c0004093817e0012048c0bd0009020605b800480f302d4002407381620012038c0af000901be054800080db0004036c09f000501ae000806b813a000a034c00100d3026c00140678002019e04b800280cb0004032c0950005018e00080638126000a030c00100c30244001405f80e2000202dc06f000101260368000808f01ac000404580d20002021c067000101060328000807f018c000403d8092000201dc047000100e60208000806f00fc000402b80760002013c0390001) (ReplayFast.packedGroup 6 0x3b82261c4611dc513062308ee4897f0f7425fc52b093912f677884bd87963bca259cf37096711c479c44ad8ff212b640084ad959612b656f84ad8972092a254c49909531274254c1610915063e0c784a98d460442245c4650917117414244798fe22b3223bc5d508ef17b41414475853a11d6253837486ff12dc1bfc2a306fd11ce56f84738a5e11ce0cc847388ca0a12235c655159911a656784698d4620c21bfc3c106fd119e3fc883683671bf40d9c1b31595118e4a28463929e0a0a230cedd08c3001476f445f8dae1c8a22bc6b310610f8639a83e088ab0a8416c4447959e111e0c582ce887f064c21fc19d040d06560ca843f8342081a0ccc52f03330664299443d94022a0221dc973050510e64a5843992b60a0a21bc779158d10d6394828688672b24218c77b0f5510be066842f8bc210be2ed842982a2108e0428ac088431dec3d5441b80e2106e20d842181820fa20b9c1730509107602b841d8ae22b0220dc3eb08370fa420dc11d0837049c140440b8856102a20cca030833115456b4417832e105e0ce849e882b060c20ac6a71589104e1f78413968e0faa208c49f08232d2424d440f837e0a0a206cacb081b1f34206c7c7081b1dfc206c2530505102e1ab849a88130f44203c6fb050d10162168405958e100e2bc871a88030ea4200c3a308032b14200c5a515ad0ffe37683ff8db20a1a0d6c1ad03fd0ff635983fd8d560ff656183fd958a0ff604383fd819205421fdc4e715bd0fe656683f994960fe633087f087ef03343d343f5811a2b5a1f2c53515bd0f8639c83e183920f8614383e185560a121eac5e10c650f4e2998ade87a32b2c1e8c6f107a31df43e643cd95920f3637183cd8bc21e8a1e3cacf078f0cec4184185830206160c283c390622b3a189c31315a90eee7c18f9285f30be475443b385f23a9a1d3c2f91d490e6e17c8ea281fb03f46ae439181fa356a1c7c0fd1ab10e3607e8d56871703f46aa438981fa354a011c02319d903ee07d8cd8870f03ec66b438581f633521c1c0fb19a50e0607d8cd085e30bc4658437d85e232ba1bdc2f119590de61788caa86ef0bc465440438086327a1b9c0431939035606a8c8086e3035463f413f827e31221b7c13f188d03460688c2c86db034461542ef85de30721b5c2ef18350b7616e8c0c86d30b74605413982722ff2047c08f17d50d9e0478be885270a4c5ec436585262f5a161c2c317590d8e1618baa857f0afc5cd4361857e2e621afcf8517090d665698540868f2b64279433f95b212b217acad105e908de56c8236867b2b0419ec02d067b2bb4017433b8d6a0cee0be8ac2867320dc56742518f72094219bc569066f15ec01ac03515810cc63bd8331864a0ca625c8aca864b1dec192c78706470944565431d95920c4636e87a2861f2b24187c2a1061f2b2c187cacd061f1dec3d44309959a0c26329830994961fb2183c6f3060f1c0c143430595aa0c1616f830586960c2a181c2df06150c06231830188d60a1217cce9f05f3000475040fd9a9e03f614c8d5080870354021cc850087010c07e42e381da0b8e07782e395960b8e14082e38c320b4e14e828281ab04fc06ac0d505a5010e06a80438086314209fc0d1027f04fc61740d5827e03561718c3281a3309c068cc29019b0334068cac501a3177c068c5eb01a32b0c068c0d11581033606a80cd819a0be656082f98bc62b0a169cc4d05a73194169cc6705a700ec623413f827e0b4e1778c1e827f04fc169c2dd181d04fe09c813f85a62ffa09cc08f027304fc5f6408f97ca023e5f3808b811e022e562808b8b42022e0458ac0804703ec011c02319b503ee66680fb8536333a011c02301f7010c07dc2e301f7332407dccb501f732dc07dc2fd01f704e407dcc6901f7313c07dcc5101f730f407dcc3f01f730c407dcc2701f730a407dc0fb05f3186c561413985e204e60118139827e04e6169813985ba04e6171813985de04e6664813985fa04e66658139996204e617d8139993a04e6641813985f204e65f6813997fe04e609c8301981e0c0660f8c3285fb32dc17eccb505fb315c17ecb1f18b10bee65b82fb996a0bee64582fb9656323209cc13f02730b4c09cc2dd02730bbc09cccb7027332d409ccc830273321409ccc71027331cc09ccc650273313409cc2f902732fb409ccbff0273303c09ccc1f027330bc09ccc27027330a409cc13905f7198c56242f998e60be663882f9996e0be665a82f997ca0be65f382f982760be63328ac480470bc4011c02319650bc665282f1852e329a011c02305e30b8c178c04305e33284178cca305e3322c178cc8d05e30bc417ccc3105f3314417cc0fd05f3320c179cc7105e72c8c63940fd81fa31a2178cc8d05e3322c178cc2705e32c64614404385c6010e0218c3685c70b8c178c2ef18410b8e17182f185ba3042171c2d305c70bc46004023827e008a169c13f05a70b8c5f7413f827e0b4e1498bda827f0b4c09fc2c3027f0afc09fcbc5027f2f1c09fcbbb027f2ef409fcbad027f2e6409fcb93027f2bdc5ca4023804604fe171813f85e204fe021813f85de04fe16e813f991204fe07e813f98d204fe643813f98e604fe638813f97de04fe600813f982204fe610813f986e04fe628813f986204fe619813f984e04fe614813f983e04fe607813f97fe04fe5f6813f97ca)) (q (ReplayFast.packedGroup 6 0xbee2ab82fb8d060bee56082fb81160bea0ebc1d7050514ce4fb8ad689c7062c1f442018dc6080636e82018dce08065608201810a08021b9c4070e450d86329847886230c44564431b838a11e218bc1cb062f073423c42fd8ef61eb217dc8dd05f716ac17dc2df15ad0bc632482f18ca60a0a161cad705870e64161c33305870c5c161c31b15c10a4e0968293826a05620d2c127034b04cc0ac412b89c614ca080cac1020300b4080caef006503ee0958280811f069463040238046010e07d8043958e010e1618043827e010e068804385de010e16e80438272010e04780438526010e15f80439782010e5de80439776010e02181018af62b0a021c2c3008704fc021c0d100870bbc021c2dd008704e4021c08f00870a4c021c2bf00872f04021cbbb0087010c080ccc5020332d4080c36f0203040461e42c385860bc606a82f180860bc666282f185fa3182161c0430587331c161c37d05873314161c2fb193106960d282c380760b0e1b78c62834b0694161c2bf05872f04161c2930587023c161c13905870b74161c2ef05870344161c03b18850afe16182bf857e0bc61af82f197060bc65c082f186c20bc65c982f195e22e52021c2f10087010c1b9c37106e731cc1b9cc7106e70dcc343cc8b0d0f2c8c646467d9abe19f61128d608cf72b7c33dcdf30cf70aa46f846799d8219e614e8ec28cd319a433ccac50cf33ba433cc3ab1dcd19a6774866992c63b9a332cf0f0ccb001c788465d9e4219762168f1e8cb33c9c32cc0091e51195e7b386579ed219465268acc8c5f2b7c317c62f15b9193e24583e48c9b15bc326c6e30e35192e714864b908638aa323c0df0c8f039457046458dba1c6a321c0c50c87033c2e3456b8ad6101231fc7cb159518ee2b78ac08b472b142d1c08b0b47168c31dc5530c7703245604637873e18de06784748c172b34305c7f90c15187e2f1861e8c6b0014141462f9eae18be25d8f588c5b2b04311c1a90c4706ac245461f88a2172230ec7ad159118467bc8f7a8c1f14a4565460b8ef611e20c8c1910c171ab456745bd8ef616f22c0c637158510a63d484298f5610a6066842996c210a21a9c3530b01181e61e86078c1630fa301c49d0c0705ac24c460199de180637e8cf08b93172410345eb811a17aa216c42d15b9055657c81548bfb2b5c2fec8bb0bfb2dd445c4549872e15261d0828086271524560430d861a0c4e57a83128bf30a4c04745f7874e17de72885f79d2617de7348e7e8beb38a42fac84d1c5517ae56b85eb811617ae04285eb917a17ae4208ac08bd317e42f4c6090505177e10085df966e082221bc08b086f02342ef4225844a10de21b8ace8bc71ce456645df91762b5a2ecc6351585174e7198e4c8b971a8c562433395ae0cce197833395fa0cca2e4cafb0405171e1de85c787820a02292c6e30a49171604285c5835207fa0c1c837030720ec0c1c18305b1170e2df8ac28b832b0c2e0c18b0b7f16442dfc0eb021510162158405880a2b5219dc33b0b7f0ea40ab45bd959616f63fc87cc8b232b0c2c8c5750b2315342c8cb0f0b2116ee25c84d68b6f2b3c2dbc33b106916d644485b591262b8a2d9c80115990ae635182b98752154a154c2a905730ae42d9cacf0b6720245654151811a05422d8cacf0b630a8416845af90a616be42d85428b5b24942d6c929050512c655d84b193f22a0223dc39308f70ef41f842f785ee11ee23d84b08b5723742d5c8eb06570cac56b45a986222b222d3c0a30b4f0c9456641bb83760a122d0c689158916663518599958a16660428599875205422cbcadd0b2f03ac2cbc0db0b2f0a042cbc4a709b116561e48ae08a4f149c5654593818a164606782808b1f27ac544458d8d560fba196c32d15ad162e039858b95ea00d22c4c4b915b901ce560807380e61626048802e82b7056c56245878c762b0a2c2cac10b0b01cc2c2c0910b0b00d42c2c3370b0b015c5614583849e160e3c38acc8b03238456b4575958615d6085857595e6043a127c24f159515ce26c857396ae135a2b8c9d70adb135c56e456b8dba2b1a03ccacb00f301e42b5c071049d15963bd8acc8ac71ddc563456195ae1586174832a8abf2b5c2afc34b0abb0b7c195455b95be156e150855b89720f4a2acc9270ab324841414557958a155e342855796ba1a0a2aac1ff0aab08242aac0a30aab065c142455382a22b12065c45303fd030e06580c381860a022a8cacb0aa31dec2a8c8110f9915360848ac28a970a8456f430b86162b522a3cac50a8f1a142a3cb670d1109361268aca8a8719042a1c64d15c51506562854188ee150614185418c921a12203c6f1080d14fe59a82d08a7b238c29ec8e7093114ee560853b8b3e14ee42085488a6b0d3424c452d8dce2b1a294c2a90a5311e4293c77b159914962f387a28a47122c24f44099596102620487cc8a33179c28cc6e30f5913ce14684f3844613ce22881fe8497092c56544f189161282018cac100632bf4018c031158113be46a887a89db257c21e42f595ae0bd656a82f590860bd2265c4cb1d9d13262648f1a89d3132c76844e789963b4a272c4c91e39134656284d1928e133e329868289973b2c265c2a31d99132678b84c985563c6221ac72d0869131e1de84c7872a0fba262c2a1098b2b2c262c2a1098b0aa4262cacd098b1dec3e5446188c2) (q (ReplayFast.packedGroup 6 0x1ba670b800a8567385415946e79c260aca158ce1105611b8670782b0855f383415742ad9c160aba09cc13905591b7e70382ac827304e4704438f9bc20e3a36dcddf071d0e366ee838c8db3376c1c6438b9bb20e2a36bcdd707150e266ea83888da7374c1c443818da60e021bbcdcf070104e609c83768da704e46e846d19b721b7a367cdb70dbd1b366da86e08d9736cc37046c99b621b9a363cdaf0dcd1b166d687028d8736ac38146c18d821c3a1b6cda70e1d04e609c836c8d8336a409cc1391b151afe6c78139827235ca35dc1391aed03f66a580fc8d63353407e436b9a920daa33ecd4706d50da66a283688cf7350c1b443679a820d9a33ccd3f06cd0d9633c836486c734ec1b2413982720d8a33ccd3d027304e469046699a4a04e609c8d088ccb343409cc13919e5197667b81398272338232cc13919c90e1e6608386870b32fc1c243838cb20e0a177ccbb070504e609c82ee8cb304e465e437d99360df2317cc9906f90dee64b837a8bf332541bd43798bf20de216ecc9106f104e616e81388bf3324c16ec2dd18e904fe16e8c78811f04fc047436f86de023a16ec2dd18b513a662f82dd85ba3102273c2dd18890afe15f85f889cb1c9c2fc43bb9efe0eea1afcb8106bd132e5c1835e85770aec35842bd857a18ba15dc2bb0d750af615e86ee8993132436144c389861962264c4c90d89130e261865c8993132c27244c389861322265cf0d0d8d130e785866489831304364446188c21b2a1c8c3910cd1130627384c088c3132c261439187221182273c4e71db5132e2658ed887230e4476b44e78cf6139a265c67909d10e461c884ca8cf73afc36646799d7a1b3a1c8cebb0cf10e3e36b86be871b1b64368438b8db61b4a1c4c6fd0de50e0637f867a86ef1bc41bbcdcd0ded0db66d2870081fb03f4360436b87221ba21b4c38f0dd90d9e1c6871286cb0e2c39243638cfa0d8e69c838885df32e41c04139991e0dda068c13901a10b7616e836c827304e417742dd86c60daa09cc13905b90d8e1b4836397f60d8e1b38363977e0d921afc36306bf0d7c5cb47a98af21ea62bf87a7819a1532214c4291591060e0c182d68b331ad42cc42b98d6a0ae219dc33b1589168e2d285a28d231b7434846b98bb62b2234ec9f90d391a3e2bc868e8a4b149456445b7830216da28cc5191591115e22b8ace8843108456445f1819a17c21fec6b907f9135626a8adc834b0694562429385262b122b9c57315b91e9641b8ace806300c401a419983322b7a220c0090881069e14d81a684930924565452f8a5e2b7a3d0c7f515991e7e41a8ace8d2b20e45674297852e1a523cec7ed15991e663f78acc8f2f135456e46858d0a2b12019c033158100be0178ac08f2b1f1c56547938fe62b323c8c7a715911e3e3e78aca8f1b1f34565478b8f922b2a3c4c7ab15911e063d48ac88d031a04562477f800a250a2e6c00913d1000e00185cc85c7037417147798546247a3b7c87f15a914c62988ade8a6f14dc56f4769917a2b5a14ac88515a9001e00389b6821f043c56140ad852a02b2168c2d1159d0b5e16b8ace8e431c8456344dd89ba2b7226dc4db15b90b3e1678ace85ab0b54567471d8e3a2b1a391c723158d1c6e38d8ac68e3f1c7c56346838d062b1233fc67f1589153e2a78ac08217042c561411182222b0a086c10d1585044e0898ac28c6718cc56147678f462b220abc157158905660ac8ac4865f0cbc56b4375853a0dd20a9c153158918e631c8ac2805b00b456045b9852a16e23b2c88315a91d8e43e8ad48ec3220456a475f90f62b523aec6ab0d090f860ea83e08eb711340ff4759959a1d660fe8759841a1fca3a9cacf0ea71aac41a474b869e12623a4c8b715ad042602a81088e8f274c3a3c9cf050d1d1606d874581d60a023a1c29d12110c0e56a8303869a0c0e02a83028e830a8456f473f95ba1cf625c84d88e772b1c39dc4070e4112ee25d8ade83af19fc0ebc5a103af08a40ebc25f03ad0a6656482998bb60c7210dc29904351cce1d18731869e0fa2395c72d0e5727cc3ab47298ef6160a15fc2bf17851c9e15f8bc08cfb19f46b147258cfa3592389c67d1acd1c3e6dd8dbe8e0736ec6e047019b7636f237fcde31bcd1bf66f18de88def378c6f2467b8cf637da379c67b1bf11bc633d8df48cf319e476246698cd23baa332c6651e25197632e8f228cb3196479546ef9ea23d4a317c62f1eb5195e32b8f6a8ddb19f46b446e98cfa35aa373cdbb1b851b866dd8dc48dbf36ec6e346db9bc637aa36ccde31bd91b5e6f18dee8da719ec6fd46d18cf637f2367c6791d8d1b3633c8ec88d9719a477646c98cd23bba363c6651e291b1632e8f248d87196479646c18cfa35b235fc67b1bfd1af632b8f6c8087010c67546bb9ea23d52358c62f1eb9008e0118d028807100c56343f593fa0fd2357cac90d5f1a1c357c7a30d5f17bc14146a7869e0fca350cac30d43048408744bb89762b7222fc05508bf017422fc45f15811a764fd869d93ee1a761fa81fe8aab02142aa469b91d21a6e47184e28d2f1b8c34bc6dd0d2f2b0434bc08503591a4e3718ac089b3136456e46918dce1a463718691884613ca347cac30d1f15bc347c57f0d1f2b04347c0c90a991a36563868d8e3a1a360f8871a8d131ddc38d468795921a1e3d58687838a1e8a2d5c94d0bd1) (ReplayFast.packedGroup 6 0x214673f86ee904b2b5c412c8d51049213e4b1884f92c2213e562884f874a2b5a426c307109b00240dd46eb8dd62b02422c2a30505020e422874280f701ec041c08315c103be07782808887110c1424839869e2b5a383c9f10e0f27fc14347058e0e1c1241bcd0f106f349c33c483590921d7a419c1cd106708f414148318b32080a382c705050d209642087489037257c56b4813959e204e0c5881281670cb4059c32b0167017c059c0b315c120661388286902f254c56b481581922056349876690272b3c409c223059d0fde1fb881381921a4a408c9eb102327d4203480f88a62b5a406ce29101b0b84715480b85be202e044802c90132924404c9ef1511201e56488078efa201e36a8788900b0714402c1bf0c7d200e1928acc885f10bc401c5db15891ffe39c87ff8e6a0a1a3fbc22305b114b62968ac88feb15a43fac5790feb2b043fac7f315a90c361868ad48fe72b5c3f9c34d0ab91fc656f87f1855214ba3f7c58301ef0aa456f4097812e03de07b8ae08f9b2b543e6c34d06150486038812182420a02166c2cd07851f0656287c185e2151a3dfc5db0f7f17843dfc42315890c0679c830186023cda1a2ce77068b39d41a2c7bf068b222c57140f9878a03e61a283f081e703e4079c0f3050106ee0d981ba8abb2b5c2aec0890ab91efe73b87bf912e39d22aec55d15ad027e04f81ba8233046456445d38dfa174e33c85d39e06174e6bc85d38e06174e6c885d39d62174e36185d38dde174e36985d39d02174e15685d38ba63992392c4070e391c0605281728cb3022c3e6459987c21e6228ec7db0671145620f8515884a0a121c1cac706271d1c20141198d46046656281198752046608c83138d6a0c4e21787a2857f022c15fc08d057f021415fc313057f210456b415589ca055615f81558bf205561c2815599ce05561c1815586f2055668781558d76055633c81558e0205561c3815599d2055667e81559a2a055602181558046055668081559a2e055631781559a5e055633e81558e4a055632c81559a56055633d81559b0605566bf81558f8205566cc81559b2a05566c881558db6055636681558d9205563e181558da2055636c81558dae055636981558f56055637381558dc2055615681559c76055671b81559c66055672a81559ca2055672681559cda055673481559cca055637981559d0a055674087be8233114408cc6a302331ad408cc6b302332b1c08ccac502330ea408cc6e302332b0408cc5990233055408cc1350233034c08cc3ef0233046428ac6970a2b2b1428ac3a90a2b0fa428ac4910ad90cee1f7833b8a2a13720aac6a302ab2b140aac3a902ab1ad40aac1550675144e289851d8a3a092204cc09907dd1fb63058aca8fd7024c3f5c08104911fa602287e9801e2b823f3cacd0fcf0f843c947e19cee1f864488e748fbb395c3eece530fbb1ebc3ee47cb87c21f2a3eece6d0fbb39a43eece830fbb39fc3dfc6f10f7f1bbc3dfceb30f7f3ac43dfc7bf0fbb1c0c3eecf030df91f6e3fc8acc837b06f414247d98b6a17323e7c34f07d11f363a881fe8f971dec3c9476986ae0fa212ec74904bb1da412ec22904bb097414140d3818e034e06982808f932b5c3e4c9530f93237c3a447c79cc239f23e2ce611cf11b7e7178e4886ef38bc72742af86ee0aba1c0c3810dbd1b161bb86de8cbb197436247c39b1a1b121b6cd8d06d90d961b28d7486c70d8c6ba47c186ca35ea27dc4fb1a451c2e6858d228d77342c694466999c633d21bccce319f50bbe1bc82ee85bb0b74177413982720e061c086658d76197633486598cca0d961b285458cba13ee2728658885310a456244e58a8a139627d838386f20e0a19dc6a306750de609f8378857f0afc3e240d189ca0342360c4e50f81023e272808e8d7f13943e2413989ca04e21c0c4e507011aee27286c08cd3139435f466589ca1aea1b2c4e506c9197627286688cb31394332454589ca197227dc4e50cb10e0e272838286f313941bc44e789ca139a274c4e509d104fe272813e89ef13943e1436f89ca0dba27aca1b0e15133650d854485830b0427d44af899a12ba06ac4f709e9023e04780d48f8b023c63d47c3811e1f121b7c36f0f851f061b787c089cf139c63b44e989d231da068c0d118ed1f162738c7c8f8713a463e47c181a231f209fc0d1027d1bfe37f8f748d7b1af47b9470f8dfe3dca15dcf3d057513262648f348dfb1bf479a44c189821c3a37bc6f70e1d1efe2608efa8f771bdc77d42f99d120be2379ce890de51ebe74386f28f5b396c73847ab9cb239c2374ce5b1ce5002e0058e3e8da31ba471f438f8da20e3a367c6cf071d1b6e36886da8e4f1b3c36d47259b0e3672389cd851b391ac66c28d9e81fb34cc07e462f9a6a03f21becd350d61008e0118d1a86e30dc41be40d581aa18ba380c3710c5d139e2738c5c81a3034462e44e981a213a21afcb9506bd132e5ca84ca8987130c799446188c21c02387c4611df91c0e2308ef687230e4477a470187223be2068c0d11885023e068808e89cf034427346bd9eca1af237fcf630d79195e7b0865685773d1415d42bd9e860af2264cf0909911bf678384c889833ae426046f79d6e130217cce9d05f11bce74d82f887673a641d946f19d2e0eca1d3ce95074d1bbe74983a687373a441cd46ed9d1e0e6a005ce190015)))) (q (q (ReplayFast.packedGroup 6 0x24f62848a8687ff2b241ffc3ff050d24ee6b7893b9ae224ee3c38acc87ff0ffc49cc7830f11178e2f18792926f1bd449bc6f9126f16d4203493585161a5a499cf41126712cc15d400793a6001a42ece4510bb21747214931959624c63bd878e925f06ec677492d85ae24b659382d092472b0c491c5db12471a9431940f38bf603ca15fc085057f2b0415fc6e3057d247e1e083ea923b2b3448ec77b07f1246e295849a923319b448cca6108f1245e2e383ea8e0f1c1c48bc20d0f11192632489178ca616b248ac5c5122b231c1014635874a154a079c60d01e718d407949138ff2244e565891189722b7a225c44b1223109424c490d921a19fa487c0891581243612f85a09217032c485c20312170284463490988321262483c4390d0505ce0518172889f113c3a548859586221602a85c28fbb0aa43eec2a10f3d1b063b68ac68ccb0334332c5db0ccb1534332c71b0ccb107456141978412065e0cb81fe8aff0ef41f743019daa0c062bf830080bb0174442457b8afe15ee76a87dc82ab15ec0aaced502ab01740aac57f02a9118676a8460827315ec09cc05d027115162bd854580ba1992272c05d09cb15ec2a240fd8af603f602e84e48047008c07e462f804618ba1bec02306f9034602e80d089d3017436044e780ba139a1c3c05d09d104fe02e813e86df01741b743798af60de2177c05d05dd023e04783868d7f017435f46f79daa1bda32ec57b0cbb017432e44c19daa1302264c57f099119a62bd86688dfb15fc37e44c38afe130a3ddced50f751c0e76a870287233b541c844fb80ba13ee2bd84fa870301741c0c57b07010d9602e83658af60d92482c57b19cd240e2bd8ce88087010c6804533874a14ce29983aa92031254480c4890359065e0cb8901814e0a1247fc40711ff152c56543ab875623fe1d48a8084bf072c12fc25f050523f656488fd8ef61462463c8c70931107620e8ac691f70aa456f48cf95aa233e42088ce91f307fc47cc20711f3010447cc0af15c123de20e871c91eb176c3c048f3958a23ce178868491af235c479c8db093120d656a88358ade20d20b9c19d02e5225636e81ac910f02d429b42e785ce221e4218ad4837b07040de483d9cee20f644a8e7482db2b7c0b6c52f02db14c40b6c16d107b1384142480f805e203e19e880f808e2b821eacac307ab15a41ea4743907a1d0a3f9c6ed0fe70e6c3e2c80d0f890dc65258a8485e7203c3f940238086008e6828022811f0174047c08f05e73234179cc8b05e70bcc1b8480d9d1620364438e8c8aff3cc42bfc4191e5d010e021857b99ba15ee2968cde80bb2ef402ec05d0af72b542bdcac70af715fc5dd405d977a01762bd805d9586017602e8bba8af72ef42bdcbbb0af715ec56343718d7e0dc2190c80d06430c8456a48f18af218ca34ecac70d3b1a74478c81111e314b438f489391262b32059c0e50167037c059c745016703d405948ef987a23be0798c3e91db38a4476c2e71c5523ae0cd82848c9f101c32747cd95aa1f362bd87cd8ad21f363e688eb85be2b02327c84d064500fe2a9803f807e055a27bc64f15bd0dbe1b784f7807613da474c3070e41239e56e88e791c2239e49588e78a6a2b52439c60310e721cc24e48e580562b82470c3a50e61237e215865b86ae12622e9c49d0ba72d0c24f41ed98e607b632d8c70839f073c0f6c1ed08f10c0669b830191260c0618085d39a4e174e2e982ba91a71a842b6416f82de0c8a089cac702272b0c089c72102271c6c089c40702271074089c113159523461548ade84eb09d420348cf8ade1d7a170c2e115a9233643b8ad491971e143c044438936110e24e8443883e110a43bcac710ef21dc39048c987ca2326241856c8a7b172429ec8d50a7b0d7429ec53d11932b5c464c60311931274464c42511930224464c19d1193032c464c1a90509231e30188c7893a231e2128872918b1dec20448c3896a15b2460c34d1183114c24c4535885614d245fc8bf158d036606c8280917f1b7443d48bd9d5a22f61ae8eaa8837106c085430395aa0c0e215830290ab0e7442a488f92be223e4478ad69177154456648b99c8a22e65a08e42916f38a445bc2ed1c5522ce5a383ee915f2b3c457c2a105a91df6564877d8efa2b1a454c6d50c39221635f888598e6221232acc730cab195463848a39af2364244bccf1112f213467748939a3e224e1f08d1c911f0d2c446c84f111b255c1f4488b987a222e0768c3e91130144444c0e70215221e73b8887968a39d2442c6bf110b31c423543219c520c864248e2a863339dc18cce7506330c8418cc31915c10dce1b98ac68efb1cec3bec61d0efb1df4441c9cd11072744143488199e222061838cee90ff0a84565487d880e2b2a43dcac710f71cec43dc40710ef2d9439147598eb20a1a43ac6d310eb3ac443ac2ad10eb1bbc43ace3310eb3a0443ace4d1cc9184e30982e282d705ac439c19d050921c62a9887196460572437cac710df1c8c437c71b10df2744203486d8e4621b65b6871e82a3213c0a8c95302a3255c0a8c15115ad21ae561886b883a15321d7c399075f0ebc140486994922b32433c6e510cf1b54143486381ba0a02349cac70d271074349c0550d271a4c38d41138e8a044a18fce77063f0c7c73a485f8e8a043a42bcc3d10af184c61f483799f220da42ac3930501) (ReplayFast.packedGroup 6 0xa0c1efc95507bf2b741efcac907bf0f7c28cc28d0a330a4428cc5030a33277c28ccacd0a332b0428cc79f0a33270c28cc1ab0a3306a428ccadf0a330aa428ccacb0a3312e427b43df92aa0f7e56e83df95920f7e0f483df83e60f7e56f83df959a0f7e32983df84a60f7e56083df83560f7e0d483df8c460f7e24e83df87be146652585198ca614664aa851992ce14663bf8519914214663418519851614663a985199386146615485199596146625c847289d71cf4565416d95ae05b64aa816d83d205b60f9816d843205b60b684eb95aa13ae46f8adc82db23540b6c5591345015e56b805780ae05b656a816d958e05b656f816d82da13ae4aa84eb881a13ae21d84eb959e13ae55e84eb92aa13ae21d84eb83d213ae0f984eb8ea613ae27585199582146631185d289d72b24275c25309d71464275c7d5159910ee564843b83d210ee0f9843b851610ee2e9843b93be18b2206c9f7081b2ae4540426193c22b3a129c5e704a7167c345416d92aa05b6564816d83d205b60f9816d852205b64f1816d93be05b6560816d8c46174a02bc43b00af2b7c02bcad700af255402bcac900af07a402bc1f300af015c0b6c28d02db0a440b6c9e302db2b3c0b6c9df02db2b040b6c1ab02db06a40b6c62302db127c0b6c16d04a70aa4129cabd0f3d015e56b80579592015e296805780ae094e56082538bce094e29d82538ade2b1a02bcadf00af276402bcad700af2b2402bc1e900af07cc02bc1ab00af06a402bc62300af262c02b424593fa091641f800684873944121ce4d048739a4121ce6504873a144db4057958e015e129805791aa015e21d805795be015e2e98057893a015e24f805784c2015e14180578ab2015e1518057848a015e12180579246015e1f3805795ba015e14a80578ec6015e02b840d883e103641f840d8af21036142840d881a13ae29b84eb89d61642206c009081b2b7c206c4b9081b2b2c206c591081b101c206c4eb081b10344b5c2a90a6109864aa826184c22a1a21dc96b0875094e56f825393ee094e55c825392ce094e328825384c2094e141825392e6094e122825384a6279629889e585522796262875293c70a344f1cacf13c72afc4f1cac713c31ddc1e149df8bce27762cf867e93b32b5c4ecc9d913b710b44edcac913b707a44edc1f313b714b44edc49f13b7188c4edcac713b72b044edcb6513b7179c29d49d993aa2b1a4ebcac913af17544ebc61d13af1e14566464b8642192e3258ad6939b1a8c4e6c5db0cfd1f0617887c18f82273634189cd929611da4e4ce8d139322c474548179212205a4e3c07b040927163288a88902f126440bc505102f114c40bc8171501270e56789c38ff21e7a4e0c651150d248e56189238af2248a4dfcadf137f0aa41e949bd81120812207c25b081f103c3c746eb95921bae06686eb81921bae375876693771fbc3c049b99cba26e645c86de936f3a044dbc3b3136f26344d249b586922b824d9cadf13670f244d9c2b707a526c623885cc935f0f1457049ad923e26b62a483e89357194427b49a988de2b824d3c76f134f2dd43b149a59266269645e89a59d6213024cdc34907d10c6e0e1831a81f7047c07d49958766265626089959d622636377898d874e26364068e7a92ff2b2c4bfc7f912fd262625c84de85cb0b94142498586ae0faa4c1cacb13071fe44c1c5e90f1d0dc64a48370930329241ff497f880e25fe2f4879492fb0834143497b81020a024bcc35707d11cbe3978adc8f1b3414687425b8f1a096e12d878e92cf255c542492d86ba0fa2161c0e5058703ac161c0db0587037c161cad705870ebc161c2c3125b021c496c5610e8908ae565822b958e08ae56f822b854208ae496822b958608ae4b3822b845625e63b6897983160b424b3cac712cf27e44b3ca0112cf28144b3c9ff12cf27c44b3cac912cf1b744b3cacb12cf2b7c4b3c4b912cf0a844b3c97912cf10b44b3c72112cf0c1c4b3497995ae25e61118979869e1262496cac7125b2b2c496cadf125b0a84496c92d12f32b244bcc6dd12f310144bcc4b90ad924b6563892d845624b63b6892d925a25e6562829892ef0d344bbc42b094125d67828975897a0e424b8c655159911ae639846b88d631c24b7cf010987130c79d401b9582006e1af801b8036132a4b6cc3d12db037461f48c3870a24123e6c41f11851d3e096874f824e156a383c9f90e0f2804383c9f10e0f2814383cac70e0f2b5c383c74f0e0f2b24383c3110e0f1b74383c0cd0e0f1e24383c7070f9b10b43e6c34f0f9b12643e6c22b0f9b25a43e6c7230f9b1f344b6cac312db062c4b6c41d0a991c1e135870692d31d1c4b4c20d10ed1d3e4f8874f93fe1d3e563874f95ba1d3e56f874f8e9e25a62038969860e25a65658969897225a615089679592259e36e896790061e2241ac75f106b20d44b2c2ed15811d3e563874f95921d3e36e874f8e9e1c820d7c1af05091cbe215856c8dfb347c37ec72f1a39130675984c189821bf638186fc90c3218472249618aea2b024adc56912b715e44adc303158125462bc895195aa254621587cc928701344a1c00f0065250629583ea87db0fb44a0c91f116d106e20d854c90c3218472143ed87260fb61de83ec916f0a0445bc39d07d10c8645b832186422b0237ecf030df924fe25d863e8e0b33c4382c70519dd)) (q (ReplayFast.packedGroup 6 0x1d9a108cadd042312e4108c2a104232b24108c18b042316c4108c73f04231d9c108c665042320b4108c93d1355008e77f80238a76008e011821184222b7214bcacb052f1fe41ef42358ec208d611a875e846723145654211959a084629682118a12084621984ea804707d4011c1e100473474011cac9004707a4011c1f3004714b4011cad700473dbc011c4d100472b54011c9db004718b4011cac700471104011c1ab004706a4011c62300470a14011c49d00472b74011c56700472b34011c00900472b5c011cac900472b54011cac700470914011ce0100472b3c011c02304232b2c108c7f90819008e1dd80238c22008e32a80238d7e008e56a80238c96008e6c480239592008e49d80239a6e008e65b8023811e008e48180238086008e68280239a2e008e69780238cfa008e6c080239b32008e01182118e26084656b8211958e0846122821180120846440821199fa084668982119a56084633d82119afa08466ca82118d9a08461c782118da2084646d8211917a084672e8211897a084674582118972084644582118f1208463b382118f0608462ed8211850e084662c821190c20846068821186f608461c28211920a084667c82119a1e084669382118cf208461088233886608ce3d582339af208ce3d482339b4608ce6c8823387ba08ce36382338d8608ce29b8233871a08ce1c58233833e08ce6e482338dce08ce37082339cea08ce36982339c7608ce71b82339ebe08ce15682338e1e08ce71982338af624ca108cad504232b5c108cac704230914108c78304230a1c108c85904232184108c787042312e4108c64b04233974108c93b04233a2c108c71f04231c6c108c2110467101c119c84d04671dd4119cda304671b1c119c38d04671b9c119ce3b04671eb4119c33104670934119c2a9046703b4119cdc904673954119c76304673d7c119ce6d046708cc14bc70f052f1bcc14bc301052f190414b45679586159e2ed85678b5a23c2180cac7060322f4180c64b06033d04180ce8b06032b5c180c6d706031b84180ce3706033944180ce6906033a14180c6f106033acc180c9a506031eec180c6ef06030c042b3ce7f0acf368c2b3c3450acf101c2b3c5670e3d14ee567853b957614ee1308ac684a72b24129c1e904a72b5c129c2530a7714ec307cacf0c1f2aec307c261158d14ee4a5853b843214ee146853b851614ee566853b93ee14ee329853b949614ee479853b950a14ee2ed853b957614ee561853b831614ea129cad704a7252c129c21904a72b24129c1e904a714b4129c4d104a72b54129c2530c1f276c307c28b0c1f2b34307c6530c1f292c307c8f30c1f176c307cac30c1f062c307c53b0c1f182c307cacb0c1f1994307c73f0c1f20b449e453b8b6214ee30782d089a307a4268c1f309a3237c56e425395ae094e56a82539296094e77f82539592094e0f4825383e6094e296825389a2094e31682538a76094e24f825395ba094e0b2825384a61a2e563868b91221a2e220868b83521a2e142868b833e1a2e567868b959a1a2e329868b94961a2e3bf868b87961a2e29b868b89721fb229dcac90a7714b429dc6230a77110456342539cea094e0f9825383d2094e564825395ae094e56a825393b6094e31682539ede094e32582539cba094e7008253959e094e1dd8253897a094e65b8253811e094e48182538086094e49d82539b12094e0fa82539a6e094e0f082539a3a094e01182538e26094e29682539d16094e56e8253958e094e6828253848a094e68b82539a5e094e33e82539b02094e6cc825384a614ee220853b835214ee142853b801214ee440853b9b9214ee67e853b959a14ee36d853b9a2614ee329853b8da214ee695853b8c1614ee33d853b959614ee6d1853b9afa14ee365853b9b2a14ee36c853b8d8e14ee373853b8dae14ee71d853b8dc214ee3d6853b9c6e14ee3d7853b9cae14ee736853b9d0614ee378853b8c2214ee29d868b9ebe1a2e387868b934a1a2e377868b9cfe1a2e734868b9ca21a2e430868b850e1a2e3c1868b88f21a2e3ce868b903e1a2e0fe87208a7712e429dc94b0a7724f426c4441958211062f384418ade14ea129c94b04a72b24129c1f304a70784129c65104a7098c129c44104a7094c345c2850d1706a4560462d88ca18b624f862d883e2b72268cad709a3252c268cac909a30784268c1e909a307cc268c29109a3277c268cac109a306ac268c1a909a3188c268c49f09a31344316c62d0d170a14345c41f15b918b627084408a33394428cc6f10a3339a428cc8511349134656b84d1959213464a584d1852213464ef84d19582134631184d1959a134632984d1959e134644884d19496134628184d18efe134630584d1879610ee565816d8a6205b659c853680930124570405782da015e5648057958e015e02b843b95ae10ee4aa843b83d210ee0f9843b8a5a10ee55e843b957210ee567843b95ba10ee56f843b851a10ee145843b887613464ef84d1959a134656a84d19582134612284d1835613460d484d18c46134624e84d1893e134620f84d1850a134600484d18a32134632984d194961346268862d8efe18b64508a828a330a0c28cc3e70a330b4428cc5b10a330aa428ccacb081b101c1efc77b04b505b656b816d92aa05b60b683df93c610320b6c05702db2b5c0b6c16d07bf) (q (ReplayFast.packedGroup 6 0x62c16dcacb05b70a8416dc4b905b7008c16dc56d05b71cbc16dc57305b72b5416dc8d505b72b5c16dc22305b716c416dc45505b7142416dca8105b7106416dc49d05b712a416dc25305b70a2c16dcac505b7149416dcac105b7188c16dc9bd05b7029c16dc1730645094e2168253958e094e56482538622094e36e82538d82094e3d4871a82432b74090c8e302432b54090c25302431254090c72f024312e4090c1211595094e46e825395ae094e471825395aa094e563825384a60b6e56582db959a0b6e56482db8ef60b6e21982db8f020b6e29682db8dc60b6e06682db95820b6e02a880a84a7238c129cad504a72b74129c99d04a7267c129c99304a7062c129c02304a716c4129c45504a71ddc129c83b04a71424129c93d04a72a04129c65104a71064129c55b04a70a2c129c3db04a72b34129c7df05f504860c5812186a6048646e812195ae0486488812191c6048656a8121958e04865648121932e04864cf81218a1604861858121860a048616d81219582048609082538dc6094e2f082538ad2094e129850d8c7a14363db87908a172b1c285cac90a170154285cac10a171b8c285c43315990fce24c83f392120fce54083f38a1a0fce28583f3859e0fce16c83f3917a0fca48dc859050d24461c98911877a0fca482c777107509ce540827384e62a1a400cacf10031e7c400c9c3100320041914903950e240e5bb8a8891f7107447dc57d158523d672688f58dde23d67358e7e91d323a456348bb854222ea46dcabd150104862a681218242042a462c019050909e6567827984460b3a13bc27904ef09dc3c948bd81ee246a450cadf1143057c450c4e109ed224656688918ff222463bd88918c1609f613e87a090f700d443dcaf5005d21d60be887583160f0a436c51f094121ae566886b94960a0a428c35710a30ea41f447f788a2174a08ec133023b04744bd42cd82fa0b3611282cc8fdb0d2c1f447bb90761eee3cf87bb844a0b623bfc3c107dd10f6427843d874a10f61d4843d887a2b5a3a1c179078d0b1e1638743844a1d0e47d833881ef0b1c07bc22501ef1a5407b42c982fa0b261648694836b05f40dac2c90f3d05be0b9816e835f06d40d7473f934e2b5239ec5e50e851ad623689a88d5b05ec356c3e90d5b247c2a4468b8d4620ea065c223019519963b2866596ca0a5232cc00f0cb300545704641929a23ca0a6c08b029918b655e83c2829b258c0a6c14d0cfd150e72f854391723972000c0010a851056489833886c32b341b0ca4b06c110265248409922210220bec17d082b1054561460f84fe17f229ecacb0a7b186431f43b1958a0ec62a983b182b60ec614983b1876225ea29dc54d09d7107438d42fb85f62b12021c0431a2d023e0478902831b30f40c6cc3f031b222c0c6c613159505f60be818d958a0636356818d831a2b3a20ac6b5082b105456744d191c614f2221c969158d02662258442812b025404c41d783ae2b12206c9cd15890f7e4a18ac0800f1b94003439f91ea2b221c2c56910d50c0614687f6848b1b9412242a98a5a1962129c86d158d08464fb8a8080430084108cac9042317b4108c52d0ecd0086296802193ae00820face6503eb399c0fac9b91cbd00860108ade83e70e540f9c39f0e8900865668021959200862968021804207ce56581f38ef61e22010c02103e7142401141e19586078656e81e1897207862cb8574832307a40c8c1f302ab188c24f40238e7a2b72010cad7004314b4010cac900430844010cadf00432b74010cac700431104010c1ab004306a4010c0230043094c010c1e9004307cc010c48b0043127c010c41f00430a14010c8df00433974010c8bd00433d7c010cf6f00430eec010c61100431c3c010c9330043276c010c191004300840aac5b102ab2b2c0aacacd0865008656b80218a5a0086564802195be00865638021848a008600480219102008622080219a0a00863258021897a00860c88021996a00860fa80219a6e00860f080219a3a00866c480219d16008635180218d560086561802198b2008677f80218552008644580218f12008629280218ece008606680218cc6008633a80218cca00863d480218a9a008663980219916008641580218e3e00866e48021804205567008155841a05561af8155850e0556430815485532b1c154cac905530024154cad705530914154cacb055321ec154c40705532074154cacd05531dec154c29705531874154c40f05530bc4154ca4b0c15094e4af82538322094e4fb82539502094e55d825284232b7c108c02304230644108c1e9042307cc108cad504232b74108c8df04230844154cabb04a707a4129c5b104a72b34129c52d04a72b2c219421195ae08460f9821183d2084656a821195ba084646f821193ee08464af8a8080af1afc02bc5f900af0e1402bc90500af2b2c02bcda300af222c02bc6c700af034402bc6d700af0b7402bc6e100af0de402bc78d00af38dc02bcd2700af394402bc67900af39a402bcd7900af3a1402bcd9100af1bc402bc6c300af21d4260402395be008e02b80239592008e0f480238a5a008e56b802384a6008e1418023804608461458211959a08464af821193be08465608211835608460d4821195ba08461548211897208461088301885a15b2154cacb08650846564821184220aa656182a98bb6) (ReplayFast.packedGroup 6 0x230e1e988c387961de2451cacf11471ddc563486992061c4e3eb87888c8b2b3c322cabb0c8b16cc322c3390c8b1ddc56345298e2614a6322852995be14a65668529854214a656585298ef614a64688529830214a62f08529958214a62ed85298bca14a60668529810a14a6268852982b614a629488698f4221a61fc886990d2228e20788a38bd2228e0fe88a3898a228e13788a3850e228e3c488a38dca2b1a389c6450e272b3c389c5b30e272aec389c56306710c8619088a28beb0c8449e41f5864207d2182c9631185015e2fa805792c6015e1908057860a015a09cc5f50273258c09c45458bea15164b1854489cb258c27240fd92c603f2177c96305dd0b764b182dc80170c8400546df86421b7a37bc3050ded0dde19083768cbb17d432ec9630cb913ee4b184fa870317d41c0c96307011b4619086d086cb258c1b2c5f506c90d8e2fa836286fb0df4389c5f50e251ac62fa86b186fa1ac24dcc5f51af126de1908e3293570c147574043808634ba047c08f19fd26a60218d30933b17d46be49978bea36024cac3211c6d264e1908e3a93170c14758497b860a3aca4a5c08f19f92196722886590ca390a286cadf0a1b0e84286c50d0a911f3e63987ce8b172b042c5c0910b151916322894b9576252e3df894b929625ee1d4897b8c8a25ee2ed897b819a25ee2a9897b8ac606124a5c645129727dc4a5c94b12f706044bdc97b1317213c217497b95762a024a5c645129727dc4a5cabb1297252c4bdc17d12f70984563494b929625ee427842e92972aec540450d8b8e143247ac91315991916567864583020b522bdc645158d04ee09d857b826615ee4a580348a3b147456744c1860a130672b84c19ca6130673784c19d06130637884c185f21306260857b8af623d675888f58a8623d24b9c4b906451a263448ac692df222c561492f925e33c24b5ce4d12d73994477c30511dd25a62188ac892771aac49dcabf10751d6613887588fe71f1c3f948ef9d022652317c62f11df15241f4462f87820faa303c6070c5f23bc565437d80860df61be862f959a18be317893b8dfa34da021c08f00873414021464b8c02341a2fac93b15910c86325832195aa0c8619085f58bea2b5a1becd2f06f9259e55d89678eee06121a8c18106a32b3c1a8c76d03090d061a0835186a22b824b2c1ff12cb080c4b2c0a110e5023e0478963996e258e0be8cb491db2b24476c6dd0841228e18288a39592228e49d88a39b12228e69388a386d2228e6be88a39b2a228e36388a38dae228e37088a39c6e228e2bd88a39c66228e15688a38da6228e38588a38d86228e1b388a28beb17d4476c8ed1581252e048828092872b244a1c77b073d202e4058ac0927b0c1449ece57127b39b449ec6f3127b2b2449ec93b127b362449ec57b127b3a0c49ece33127b1bc449ec2ad127b130449ec6d3127b3ac449ec6c3127b1bbc49ecd91127b39fc49ecd79127b39a449ec679127b394449ecd27127b391449ecd1f127b347449ec26d0ffd1ce669587399a5a1ce668f87399a1e1ce639c893d910233e2491c35d0ebd242e4858ac8922339a4488ce4d12233a14488ce6512230be44db490b8bb61d9a471c9330e1d20e64af88399072223246ec089117b114c45ec34f1215110656084418dc6110245ccacd11731dec45cc2f108f10a3e14788b9830222e61d4842e803b0d7c00ec01d0995212618288498f22212674188498de2212637988499ca6212625988499e82212615d8849934a21262bd88498dde212672e88499cfe212645c88499c9a39aa422c28b108b0604422c3a5085d2046229869c8f9f198456644d18bc2134656084d18bca13462ed84d18ba2134606684d1810a134621784d189a2056a3c8ce570f2339b43c8ce6f0f2339743c8c8b91ca11e2e6ca86c68ee30e943e7469d844624d22adc7030ab70e442adcf0312dd143625b83d28a172b1c285c8110a171a74285c2250e39134608f84d187f213464228548892b2b0c24ac92b12450fce56383f393aa0fce3b883f38dba100a1edc1a104090d4e489880084bb210412e430b865e0c2e0d18204861321244b243059d5a0c161ae8eaa85f72b3c17dc9130d290b6e39082db841a1872090cadf0243088c090c12105b70d7416dcadd05b7267416dc99f05b7264c16dc2fb05b710ac16dc2db15a90bee0c583f285b7062c16dcadd05b7048416dc35d05b7235416dcad705b7244416dc2fb05b70b6c182c99d060b264c182cac7060b201c182c35d060b2354182cad7060b112c182cac9060b114c182cacd060b1274182c77b060b10cc182c48b060b1e04182c52d060b1b8c182c6dd060b1b94182c935060b2b04182c4d1060b2b14182c9bd060b0a34182c39f060b1754182c1c9060b09cc182c575060b0c24182c407060b0a1c182c2e3060b11dc182ca370f150bee16d82fb86ba0bee56382fb95ba0bee56482fb933a0bee4c982fb83160bee25c82fb80460bee39782fb95aa0bee46a82fb84460bee56b82fb8b620bee22a82fb92220bee40382fb8a120bee49e82fb84e60bee14582fb959a0bee56282fb8ef60bee21982fb8ff20bee52582fb8a4a0bee3c082fb873e0bee37282fb95820bee2ea82fb88ee0bee2ba82fb880e0bee14382fb946e0bee17187d085b7048416dc35d05b72b1c16dcadd05b7267416dc99305b7))))) (q (q (q (ReplayFast.packedGroup 6 0x13e55e804f95be013e2e8804f8bca013e294804f8bb6013e2f0804f9582013e066804f810a013e0a9804f8a1a013e217804f82fa013e0bd804f809e0a260fc828995aa0a262898289885a0a2656382898af20a261448a0c8a2705ec289c17d0a272b04289c8c30a27228c289c2830a2717fc289c5ad0a27144c3adc5d90eb715e45634513810a144e30485138c1a144e56585138972144e3ec85138c46144e3ad85128fb3279424d4513810a144e23285138c46144e2aa8513832e144a38ac5c50a4507e620581f983f2237a2ffc5170ad9056e15689b6809f05ec027c17d009f2b04027c715009f013c0adc42d02b710940adc42b02b72b1c0adcad502b715e40adc15b05131064508415b810a056e2e2815b922a056e245815a809f05c4027c17f009f05ec027c17d009f2b04027c085009f2b3c027c8c3009f278c027ca05009f228c027c46d009f11bc027c465009f11c4027c1ff009f0824027c283009f1134027c05b009f122c027c197009f2b84027c29b009f003c027c1c9009f0a24027c035009f21ec027c027009f013c2ffcad50bff2b1c2ffca0f0bff16b42ffc6950bff18a42ffc5d90bff1dac2ffc7750bff1d1c2ffc5ff0fb329243ec471582f61c560be87158a1a1c565678715957a1c5656087158b661c5634a87158e2a281e2168a07884a281e2158a07958e281e56a8a078af2281e1228a07940e28464518a09850628262d68628940f1064503ca5f140f1724503c5c5140f12fc503c7e7140f122c503471595821c56042871591861c56451871585061c56502871583fe1c56563871582f61c560be871594121c56205871589361c5656a871587ba1c562bc87158b5a1c560b687158c521c5638a8296941314ac504c47f07e128162968a058c4628164b48a05893628165658a0587ba05b2286cacf0a1b2b04286c84f0a1b2814286c9ff0a1b1434504c65114132a0c504c41914191436215850d95aa1436563850d848a1436212850d885a14361d0850d909e1436042850d8a1a28260498a09810228265048a119416284640f8a11941e28462028a118a5a177a504c41914132824508ca0f0b9127fe1d089ff909e27fe56089ff810a27fe46189ff914627fe54189ff850627fe32889ff949227fe15189ff8a1a27fe4ff8a1181f628460498a11810228460ff8a11841228462c58a11889a284656a8a118b5a28465078a1194062b1a507c913141f1fe4507c3e5141f05cc1244a05874228164278a05959e28165608a058b6628165028a0f885a283e2128a0f8856283e5638a0f95aa283e1228a0f9416283e20c8a0f941228362e48a0d8b8a28360d0851494172b1c505cad5141715e4505c2451417228c505ca8314170a0c505c5ad14172924505c2a31417269c505c0fb14172164505c28714171e0c505c6d514171e84505c1fd0e3d28260428a098832282652f8a098b9228262e28a09922a28263f38a09891628261eb8a078ef610ea502cacf140b16cc502c3a1140b213c502cac1140b0214502c8c3140b228c502ca83140b0a0c502c651140b2924502c2a3140b1524502c0fb140b27fc502c1ff140b0824502c58b140b1134502cad5140b16b4502cac714072b54501c58514070914501c3e114071e84501c7830c8b1d1c322c645050d27fe29689ff8c4627fe4b489ff893627fe56589ff87ae05b24fdc0f509b927c624289f18a360fc2360c2590bb107e628d81f988fe0fc20aac1f902a915ae360856a93d311b44f4c349093527961ee852e887b2b7c21ecacf087b176c21ec5e1087b033421ec903087b194421ecacd087b10f44f2c22513cb0b1c4f2c2cd13cb0f0c4f2c33913cb1acc4f2c91313cb1fe44f2c3e513cb0f4c4f2c48513cb0f244f2c9ad11cb11bc472c46d11cb2b04472c08511cb089c472c62311cb054c472c09111cb046c472c7eb11cb239401a443d93ca10f621e89e993c22b1a4f2c0cd13cb176c4f2c5e113cb2b044f2c08513cb054c4f2c90313cb2b344f2c65113cb2b7c4f2c52913cb2b3c4f2c9e513d310bc4f4c17d13d305fc4f4c17113d316dc4f4c9c313d316cc4f4c91313d30f944f4c46d13d311bc4f4c46513d3188c4f4c1ff13d308244f4c44d13d3016c4f4c48b13d305cc4f4c19713d32b844f4c0a913cf09244f3c0270069279604289e58756279620c89e59186279648a89e5835a279624089e587ae2796219843a93c7126c0adc3dd0a61054e0a9815a8c37186c31f41539652054a4f0c5db13c303344f0c7bf13c30d442a949df936e1302293c7410a4d276e3e78c7093b31aec4ecc67913b326e44eccd9113b31b0c4ecc38b13b31b844ecc99513b313044ecc9b713b30ab44ebc6d31b912736385836292c7088c4844949880e103a49ec223118521ee43d8ac091871064461ca011187127c461c623118702140ff4627835607fa294c5290c4f0a44313c5290c4f0a2c31348a39496228e4a48a8290d32b2c434c5e910d328dc31f464590b2269a314cad50c531764314c259134d189e56786279576189e566862795be189e32286279146189e1e186278672189e31486278c4e21a630d88698bca21a62e8886993ee21a655d886986e221a61418869958e21a655d8869920621a6404886990d2230e32888c38dca230e36a88c395ba230e44188c3850e230e48988c38e3a230e13888c384de) (ReplayFast.packedGroup 6 0x7f4048ca4903cd01ce5678073897601ce25c8073922601ce30d82fa809f2b7c027c5d1009f1794027c529009f2b3c027c5db009f1784027c0cd009f10f4027cabd009f2b34027c04f00e70894039c07301232804048c56b0123228c048c2830123024408dc17d023703dc08dc69502370bec08dc7f902371efc08dc2a30057054c015c171005705fc015cb290057087c015cb37005707ac015c09300570114015c485005711b4015cae100570cf4015c02b07e102462f280918ba20246566809180e6024602780918bb602462f08091819a024608d80918f7e0242091cacb02471fe4434411f987a047e3068c3e81232804048c8a301230a0c048c2a30123154c048c84f01231524048ca830123024408fc225023f2cdc08fc1eb023f077c08fcac7023f080408fc58b023f0cdc08fc71b023f2b5408fc9cf023f274c4c0411b8bb6046e066811b8f7e054a039c04f00e70894039cacd00e72b3c039c43d00e72af4039cadf00e714a4039c5e100e72b04039c5db00e70334039c08500e7089c039c21f00e72cdc039c15300e72b1c039c073023705f408dc171023703dc08dc69502370bec08dc7f902372b2c08dc081023710b408dc425023710ac08dc4830237101408dcad502370f9408dc52f023714b408dc201023715e408dc1a102370f1408dc05b02371c7408dc515023706ec08dcae102371fa408dc0a713cd020659b80819582020604280818126020631180818102177a08bc133022f04d44df409393ca1282040cac101030214040c1530103016c040c17101032ca4040c21f0103089c040c485010311b4040c80f01032b84040c3f101030f040154073809e01ce5638073819a01ce2ed80738bc201ce5608073810a01ce0a98073966e01ce1128073959a01ce5678073887a01ce55e807395be01ce0398081884a02062488081880a02064d680818f36020637280818402020608f808181260206040811787c2045e3d081178f3a045e2d981178ca2283a039c42f00e70e84039c84f00e714a4039c5d100e71794039cacf00e72b7c039c43d00e7013c039cac700e70334039c5db00e71784039cac100e70214039c15300e72cdc039c22500e72b34039c11700e70a0c039c2a300e71524039c0fb00e7046c039ca8300e72924039c0730247177c091c58b02471614091cad5024716b4091c2450247079c091c78302471b54091c73502471c8c091c37302471e84091c307024716cc091c9130fd5046e563811b9582046e4f7811b94be046e039811b8bbe046e2c5811b8b0a046e56a811b8b5a046e0f3811b8f06046e39a879c822f10bc08bc529022f2b3c08bcadf022f10f408bcabd022f013c08bc0cd022f176c08bc5e1022f2b0408bc085022f054c08bcb37022f089408bcacd022f292c08bc8a3022f198408bc60b022f27bc08bcacb022f12e408bc073022f046c08bc485022f048c08bc1171359046e563811b8942046e1ab811b87ae046e56a811b8fe2046e2bc811a82472b2c091c4b902472b1c091c0cd0247176c091c5e102472b04091c0850247054c091c22502471214091c9ad0247162c091c58502472394091cad5024716cc08dc3f902371e6c08dc4430e3501ce56380738a5a01ce3118073894201ce3c4807386ae01ce3c1807386262b52027cacd009f2b3c027c43d009f2af4027cadf009f1744027c5e5009f14a4027c5e1009f176c027c0cd009f013c039ca0100e7228c039c28300e701cc08dc7bf0237054c08dcac7023705f408dcacf023715ac08dcac102371db408dc69502370bec08dc5b302371fe408dc7d90237188c08dc7d9023711bc08dc9e9023705c408dc17f02370a8c08dc045023704ec57040458246011608d8045808a07e614081f993f600ba09dc6dd027705ec09dcb29027705f409dc2a30277280409dc8a302770cf409dc02b02770f4c09dc651027707e409dca8302772b5409dc5ad027715e409dc2450277100c09dc8430277176409dc9cf0277096409dc4350277199409dc8a50ead00ae26e802b81ea00ae2e3802b827600ae01587ea83cf2b540f3c2450c890556205815586ae2502039c5e500e71744039cacd00e7013c039ca0100e7228c039c28300e70a8c039c52900e72b3c039c56b00e72b7c039c5e100e72b04039c5db00e70334039c08500e70554039c42f00e7054c039c84f00e70e94039c3a100e71524039ca8300e703ec039c09300e70244039c58b00e701cc0f3c65103cf29240f3c03503cf2b540f3c84303cf15f40f3c5ad03cf082c0f3c28903cf11140f3c44d03cf079c25ac4b50a1b2b1c286c6dd0a1b1db4286c2450a1912d627b84b5896a0a12286c29b0a1b069c286c74711d10a2656a8289909e0a2624c828991ae0a261eb82898eca0a2611a82898e920a261e9828984b20a2612b82898ea20a263a6828989720a264898289888618fa105cac104172b3c105c56b04170554105c58b04172b54105c091041700d4105c57d041701cc105c8430417024c105c5b30417082c144c44d0513079c144cac705132b54144cacf05131b74144c76d05130914144c2890a1b126c286c35d0a1b0f5c286c7650a1b05b4286c25712fd0a26245828985360a260d382898e8e23a2105c0730417162c105c20b0513127c144c52105132b1c144c4dd0513059c501404f959a013e567804f887a)) (q (ReplayFast.packedGroup 6 0xa2636682898cd20a2636c82898dce0a264c982899a0a0c82105cad5041716b4105c9e90417127c105c2050417235c105c46f0417203c105c84304172b1c0f3cad503cf15e40f3c6c10cc905565678155957a0556566815591460556560815595be05560c88155832605560aa81e783ce082e524820b82462b1a0f3cacd03cf228c0f3cadf03cf064c0f3ca8303cf213c0f3cac703cf2b540f3c5ad03cf0a0c0f3cadf03cf2b540f3c57903cf2b340f3cacf03cf079c105c49b04170d74105c20b05132b2c144c1f905131fe4144c77b051317a4144c7630513095c31f420b897215b20f3c47f07d10556566815591460556567815595be055655e8155832605560f38155949205520f3cacf03cf2b340f3cadf03cf127c0f3c46f03cf12640f3c35b03cf2af40f3c19303cf2b540f3c8d703cf2b040f3c08503cf08140f3c8a303cf0a0c0f3c9e903cf2a0c0f3c84f03cf05640f3c09503cf203c0f3cac703cf210c0f3c57903cf08d40f3c1e703f32b2c0fcc29703f31c4421941e795be079e25c856c83272b040c9c0850327102c0c9c3570327237c0c9c62f032721ec0c9c19303cf11940f3c44d1189077e2f281df8ba2077e02781df959a077e05881df9146077e29481df8bc2077e56081df95be077e0c881df93d2077e06681df9502077e1d581df9012077e4a981df8276077e0918ac682772b0409dc0850277102c09dc8df02771da409dc87b027711bc09dc44d027705fc09dc1710277196424540b1809e02c629480b18bc202c656080b1959e02c656680b195be02c60c880b193d202c604280b1883202c64fe80b193de02c648480b191be02c624f80b1840a02c61ae80b186b602c609d80b182e202c61ee80b183ce02c652f80b18162077e06681df8bc2077e40781df95aa077e42181df959e077e56681df95be077e22e81df8bca077e2e881df958e077e0ef81f98af207e609181f9800a07e60fc820b9596082e3fc820b900e082e119820b850e082e3a3820b84da1d820fccadf03f312e40fcc4d503f30f4c0fcc0f503f3059c0fcc34703f30cfc0fcc4af09f1048e56a81238506048e2d6812283cf240c0f3c5b703cf19440f3c913137d04ee294813b959e04ee027813b959a04ee56f813b883204ee2f0813b958204ee0c8813b810a04ee102813b8e9604ee745813b91be04ee4f7813b93fa04ee2f2813b8ba204ee09d81e7957a079e52f81e79dfe079e0f3815483e319ec0f8c99303e326740f8ce5503e336540f8ce6d03e31b1c0f8ce8303e31b5c0f8c6f103e31b840f8c9a503e326542fb41e78fc2079e29481e7959e079e56681e795be079e7b781e78776079e30881e79ebe079e38781e79266079e72e81e795aa079e25e81e79b12079e1be81e79b92079e2f081e79582079e04281e79a6e079e70081e78bb6079e64681e7819a079e56381e79a0a079e44081e79296079e68981e79352079e33e81e7932e079e6cc81e78db6079e36881e783ce07c60ac81f18cc207c63e781f18c1607c635f81f19b4607c62fc81f18d9607c618281f18db207c667c81f18e7207c637381f19a1e07c633d81f1932607c64ce81f18f5a07c66ca81f18f5e07c636381f18dae07c637081f1932a07c63c881f1898207c674181f1936e07c637881f1855a07c64d281f18da607c637781f18d8607c673f81f19b2207c673481f1937207c672881f18cf207c643081f19a4e07c63ff8d1e83cf38040f3c04f03cf37240f3cd8903cf0df40f3cd3703cf34140f3cac703cf22040f3c94b03cf344c0f3c9a903cf19f40f3c99703cf36640f3c6db03cf1b440f3c52903cf2b340f3cadf03cf3dbc0f3c3bb03cf18440f3cf5f03cf1c3c0f3ce5d03cf2b540f3c4bd03cf176c0f3cc8d03cf050c0f3cc7103cf1afc0f3c5f903cf0c140f3c73903cf19ec0f3c99d03cf36540f3c6cd03cf1b640f3c6e703cf264c0f3c7ad03cf1ebc0f3c1e703e3201c0f8c28703e321840f8ce5503e339b40f8ce8303e31bc40f8c9a503e31bbc0f8ce7f03e339a40f8ce5103e326540f8c6e103e31b5c0f8c6c703e336840f8c4b90ad9079e56581e7897215b20efc5210ad9055656a8155850605562d68155958e048e0918ad482772b5409dc5e50277174409dc9030277292c09dc283027716b409dcac7024715e4091c1e702371b5449c40919596024614b8091886602463bd809183e202460918286809f2b74027c04f01230604048c5e101232b04048c5db01231794048c5d101230334048c0910237088c08dc2cf02370b6408dc085023710bc08dc1530237213c08dc3a1023710b408dc42b0237088c08dc56b0237021408dcacd0237234408dca0b0237106408dc1ad023710cc08dcacb0a9502460278091844602460278091830202461678091809e024656f80918122046e566811b958e046e0c0811b88aa046e4768aca8123013c048c18101232b7c048c45501232b2c048c5e101232b04048c529012324f4048c5db01231794048c5d101230334048c085012310bc048c1530123213c048c3ab0123236c048c82701232474048cacd012327fc048c5e9012324c4048c77b01230554048c091158d013e56e804e81230334048c5db01231784048cac101230214048c15301232b54048c57901231794048c5d101231344048c3f901231e84048c47901230a0c048c5ad0123) (q (ReplayFast.packedGroup 6 0x24cc1b9c0cd06e717841b9c5d106e717941b9cac106e702141b9c1e906e7089c1b9c21f06e72b1c1b9c1e506e70cdc1b9c8a306e70a0c1b9c11f06e73bfc1b9c4bd06e734141b9cb3706e708941b9c5db06e732341b9cad506e739741b9c13b06e7048c1b9c57906e716b41b9c85d06e720f41b9ca4906e739541b9ca8306e739b41b9ce8306e70dcc1ebc3d707f305f41fcc17b07f303dc1fcc69507f317641fcc09307f31ff41fcc7fb07f318141fcc47107f317341fcc5b507f3227c1fcc8990b710f5e64683d7959a0f5e6e483d7897a0f5e77f83d7823e0f5e49983d79cba0f5e56a83d790ba0f5e70083d780860f5e33e83d7932e0f5e6cc83d78d960f5e36c83d78dce0f5e4c983d79caa0f5e73683d79d060f5e1b983d789720f5e15183d7959e0f5e06683d782b20f5e04a83d7808a0f5e1eb83f990460fe63cc83f987de0fe61f483f989aa0fe607d833d816a0cf607a833d867a2b821ebce0107af0df41ebc04307af19f41ebc99707af36641ebc6db07af1b441ebc6cb07af1b641ebc6e707af264c1ebce5d07af1eb41ebcad507af21741ebce5507af39b41ebce8307af0be41ebceff07af1a541ebc7d507af31cc1ebc6bf07af17e41ebc30507af023c1ebcd1307af34ac1ebc67b07af26741ebcd9507af1b1c1ebc6d707af1b841ebc99507af39441ebce6907af39fc1ebc3b307af26941ebc6ef07af238474543739c020dce1be837380860dce33e8373932e0dce6cc83738db60dce36883738d960dce36c83738dce0dce4c983738f5a0dce72a83739cda0dce17c83738fc60dce3e9837398e60dce34a83738d7e0dce31583738bf20dce62b8373860a0dce0688373811e0dce16e83739a260dce1bc83739a560dce68783738cf60dce6938373933a0dce33c83739b2a0dce4dc83738d8e0dce6c883738dae0dce36183738dc20dce3698373932a0dce15683739ca20dce4db83739cd225aa19bc8a3066f0a0c19bc2a3066f2b0419bc84f066f051419bc549066f2a0c19bca49066f048c19bc357066f21ec19bc3eb066f003419bc01306270f244d7428981620a260f7804e8417121429840b18a5202c602780b18bca02c62e880b18162082e566820b958e082e567820b8eda082e56f820b8ad6082e105828983f6237a105c6dd04172804105c8a30417048c0fcca0103f329240fcc72d03f31cac0fcca8303f3227c0fcc1fb03f317340fcc471093d07964a988da83bf0d3c22541558cf226e2078c6e101e30ab4078c99513bd02c656780b18a5202c61dd80b19ede02c62f080b1958202c62f280b18ba202c606680b1810a02c656680b195be02c630880b1816203c621680f1884a03c621580f1958e03c656a80f1848a03c62bc80f1827603c655e80f19ebe03c638780f181e2055645181558506055609181558b5a055600481559492055628a815595060556427815582aa077e243817f87d205fe0be817f82f618a20aacac102ab06a40aacad502ab08140aac3e102ab02a40aac02f02ab210c0aac23502ab0d740aac89902ab26c424e40f1959a03c656380f1823603c656780f1957a03c677f80f19c0203c66e480f19b1203c61be80f19a6e03c621280f1885603c656a80f1848a03c644980f1808603c633e80f1932e03c66cc80f18db603c636880f18af203c672e80f19a0a03c620f80f1885a03c625e80f1958203c604280f1883203c64f780f194be03c609180f1910203c600280f18fc203c64a580f19a2603c669580f18cf603c64ce80f19b2a03c636680f18db203c637380f1932603c63d680f182aa03c610280f1837a03c60c880f1959603c66d180f1897203c636380f18dae03c637080f1932a03c63c880f19d0603c617c80f1850e03c643080f19ca203c673480f19cfe03c61d980f1934a03c637780f19d1603c64e480f1874a03c645580f1869e03c63af80f1893a03c646380f191ce03c623680f182e603c60e380f1815203c605380f187e203c60bf80f182e203c601780f1878203c625f80f195c203c617480f1850203c6078824883232b340c8c7f90f950556215815595aa055656381558af2055672e8155885a055625e81559b92055656681559c02055656781558a5a05563118155880a05564b481558e3e055624e8155903e05566d181558eb205561a781558d8e055672281559d16055636b81559caa05563d781558dc205567368155932a055674185188277240c09dc8090277292c09140b1959e02c602780b1959a02c656f80b1897a02c629480b1877602c630880b19b1202c61be80b19b9202c62f080b1958202c604280b19a6e02c670080b19ede02c62ed80b1991a02c62f280b18ba202c606680b193d202c60c880b1816204ee451813b850604ee08f813b83be04ee55e813b9dfe04ee7af813b8e1e04ee499813b82aa04ee0be813b965204ee0bd813b82fe04ee0b8813b827a04ee09d81e598ae079663881e595aa079672e81e589d2079606881e58b5a079642e81e58bf2079616e81e5860a07961bc81e5811e079668a81e59352079633e81e5932e07966cc81e58db6079636881e58f56079610581e583ca07e622681f988a607e668e81f99d1607e656381f99a5607e609181f9848a07e62bc81f98cf607e641e81f98c5207e62ec81f9933a07e60fc82898c120a266ca8289912e0a263c682899b46) (ReplayFast.packedGroup 6 0x11656780459c0201160588045844a011614480459a6e0116042804583d201160ed8045844e011610f8045966e011668e8045958e011668280459b12011656680459b920116021804586fa011608d80458cfa011656f80458c2201164cb8045897a01166cc80458db601163688045808a01264fe804993de012644080499296012668980499a56012633d8049933a01266ca80498d9a012636c80498dce01264c9804981f2012677f8049812201263f080499ebe012638780499266012604a804986ae0126215804990f60126250804988da012603980498ed201260be804982e2012609e80498d2a012663880498ff2012635f80499b4601262fc80498d8e012618280498dae012667c80498dc201266878049932a012669380499cae012633c80498dd201264dc80499b22012636180498da601261568049936e0122039c14500e7247c0394095850e0256563809595aa025672e80958af202563a3809590c202563d680958e3a025672a809584e2025620380959cda02566d180959d060256363809585f2025636b80958dc202564ca80959ca2025673480959cfe02561d98095934a025637780959d1602564e4809591561d82048cacf01230a0c048c091012b025409140f9959e03e655e8456812b10ac04ac4b90ad901ce0a280738a9201ce1f58073801a01ce0098594808b2b3c022c04f008b2b34022cadf008b02c4022cac7008b087c022c227008b07a4022c5e1008b2b04022c085008b1794022c5d1008b0334022c1e5008b228c022c337008b0114039c28300e710b4039c42b00e71244039cad500e715e4039c5ad02fd01162948045959e0116027804585120116566804595be01167b780458776011630880459ebe011638780459266011606680458bc201162e880458bca01165608045810a0116058804583d201161138045843e0116563804583ca011619b8045914601161418045823e011677f80459c0201166e480459b1201161be80459a6e01160ed80459a3a011602180458cfa01164cb80459b32011636d80458da2011625e8045823601166828045966e011611280458bb601166468045861a01163cd80458dca01160398045808a02561ab80958ed2025607c809590f602560be809582f602560b88095827a025634a809598ae025663880958ff20256274809581a202566d180958bf2025616e80958d960256182809586f2025636c8095811e025668a80959a1e025637380959a56025669380959326025633d80958cf202564ce8095937202566ca80959b22025636380958d86025636b80958da602563708095855a02564ca8095936e025672b80959ca6025637480959cde025604a813b907a012626080499d160126405804985be0126026804980920cd204ac287012b220404ac865012b19a404ace4d012b1c2c04ace6b012b0d8c04ace85012b0db404ac2f9012b1b1404ac1f511dd01165678045959a011656f80459ede01161dd80458c2201167af80458e1e0116499804583ca011619b8045914601161418045823e011677f80459c0201166e480459b1201161be80458086011633e8045932e01166cc80458db601163688045897a0116646804595aa011672e80458276011609180458af201162d6804590ba011641e8045949201163d5804595060116022809582fa02560bd8095827a025634a809598ae0256314809598e202563fc809589d20256388809581a202566d180958bf20256678809585ba02563658095860a02564a580958cd2025667c80958db2025668980959a22025637380959a5602564c98095864202567458095914e025645681e6808b0a8c022cacf008b0564022c095008b011419ec373067b208c19ec479067b03ec19ec3ef067b0fa419ec33d09b90dce0ac8373812a0dce70083739b920dce1be837380860dce33e8373932e0dce6cc83738db60dce36883739cba0dce56a837390ba0dce3d58373907a0dce2bc83739dfe0dce25e8373959a0dce56783738d2a0dce3fc837395960dce6d183738d960dce36c83738dce0dce4c983739caa0dce73683739d060dce17c837391c20dce74583738de20dce4d283738dde0dce73f83739cd20dce7288373932a0dce37083738dae0dce36383739b2a0dce4ce83738cf60dce69583739a260dce4a5837399e20dce67783738e220dce0dc8373936a05fa186c0cd061b1784186c5d1061b1794186c529061b013c186cac1061b0214186c0b1061b07a4186c227061b087c186cac7061b2b34186cacf061b2b7c186c1e5061b0cdc186c8a3061b0a0c186c11b061b2cdc186c225061b1e24186c373061b0d5c186c769061b03e4186c87b061b0fc4186c4d5061b1284186c17d061b05ec186c171061b11c4186c695061b1ff4186c7d7061b1fec186c7d3061b2a0c186c383061b0c341ebc03907af2b841ebc01307af00541ebc5c707af12ac2454383958e0e0e2bc83838b5a0e0e1c183d788060f5e2ec83d78b9a0f5e43c83d78c0a0f5e2da83d7913e16e21b9ce0106e7013c1b9c28906e737241b9cd8906e734dc1b9c0b106e7076c1b9cd1d06e7010c1b9c67d06e7265c1b9cd9906e72b3c1b9cacd06e725a41b9cda306e71b2c1b9c6d906e71b9c1b9c99306e72b7c1b9cacb06e712e41b9c78906e714a41b9cf6f06e70eec1b9c61106e73d7c1b9c70f06e7)))) (q (q (ReplayFast.packedGroup 6 0x2b2c0edc77b03b7046c0edc1db05db2a0c176c8a305db044c176ca4905db085c4a441db95aa076e12281db9596076e3bd81db9cba076e6d081db93de076e3a381db850e076e20381db8466076e2fa81db84da076e73b81db8fc2076e44e81db9136076e20781db845a0a52089cad502270914089cacb02271dec089cac302270334089ca830227228c089ca4902271d1c089c2870227101c089c233022704f4089c40f022709b4089c2e3022708b4089c111022723ec4d3408790be2b0a015c3a100570e5c015c84f0057001c015cac3005705ec015c8e100572b5c015ca0100572b54015cacf00572b1c015c24500572b1c015c76d00571b74015c00700570334015cacd00572b1c015ca8300572604015ca490057273c089400795ba001e003802b8bc200ae560802b8056021e56b8087810e076e2ed81db819a076e0ed82ed8516001e185800785da001e003833d959e0cf62d9833d86720cf63bb8ac686170bb4185cabb159d0bb6176830b800e0c2e567830b8b660c2e015830b95ae0c2e3cf830b836a0c2e359830b874a0c2e1a783e885db00ac176cad705db2b3c176cabd05db2b7c176c00705db0bb4185c17d11c10bb622982ed869e0bb61d282ed959e0bb607b82ed893a0bb629583f084630ba423a41db830218d20cfca490b1d001e003819f8056067e4228ad682a7147c26e40f9959e03e655f8260800f2b3c003c02b000f2b5c003cacd000f001c07cc22501f3013c07cc0f902a71fe40a9c69502a705f447040f9800e03e611280f995be03e656580f9897203e606680f98bc203e62ed80f9805603e656380f995ae03e61d280f9958203e604380f9869e03e622980f981f2054e19781538ac2054e3fa815385da054e2168153883e054e2418153880a054e38e81538a5e054e1f281538a5a054e3728153909a054e2e38153833e054e3f58153850a054e0a981db8462076e00c81db83b6069a176cadf05db2b2c176c4b90ad9013e0278ace83f7347c0fdc1c91a3903e656b80f988b203e6175832a800f00ac003cad7000f2b3c003c5e1000f1744003c5e5000f2b34003c1fb000f001c07ccabb01f32b1c07cc77701f303e4176c3c705db0d3c176c3a507d10a6e56b829b88920c2a003cad7000f2b04003c087000f2b1c003c453000f0e94003c1df000f0d3c003c8df000f0cbc003c32b000f1274003c603000f2b54003c19b000f0bb4003c285000f0a6c003c1a9000f0814003c173000f0724003c0a7000f2b7c003cacf000f001c19ec17d067b1acc4704007867a001e56780078ff2001e3bd80079386001e3c9800794be001e52580079492001e003837385060dce2f48373880e0dce1438373946e1f4219ecacb067b12e419141fb959e07ee2f081fb958207ee01581fb95ae07ee04381fb8bb607ee06681fb867a07ee55d81fb8ee607ee1e381fb874a07ee2a981fb87e607ee56a81fb83f6157a19ec02b067b2b5c19ecacf067b15ac19ec4530e950a263858289855a0a261b18289936e0a261b682899ca60a263628288851f059c0164045879e14e2015c04500570a3c0154337844a0f0a186c2ad061b26dc186ce5302c90a8e0538248851339bc0b241e982f621420f3c9b903cf0c1441b401788da005e1a484a080232b04008c4cb00230d7c008c011002f005c570416586ee0596735816583ea05967428164803b0074560417f856a2b82049cad501271e44049cf41012712cc049c2bb0127394c049c4c101270124049416585f223ba0a2c7cf0505024e3f08282810310ac56e402b95be00ae0158081885a020602280818a52020656780818bc2020656080818bb602062f280818ba202060668081875202060428081852202062288081885e020615c808182a602060bd8081958e02060408093844a024e166809394c6024e56e8093884a024e2158093880a024e56a80938f36024e37280938402024e2bc8093959a024e1f080938f3a024e3308a0881032b3c040c08101270a44049c08501271144049cac701270ea4049c1ff01271724049c5c501270594049c623012721cc049c7f701270f74049cad501270914049c093028b2b740a2c79f028b28340a2c5b3028b14440a2c4d30a71024e22880938522024e042809383fe024e311809382ca024e2e4809394c6024e56e8093941a024e0c8843a810315ac56e402b808a00ae294802b8bc200ae2ed802b819a00ae1d4802b805602061488081885e020656e8081959e020656080818522020622880818126020604280818572020611280818d2a020607c808181ee0206566808185f602063fc808081270214049c6270e2900ae0158093958e024e36e878880570514015c04500570ea4015c52900572b3c015c5db00571784015c0cd00572b1c015c9e100571db4015c7bf00572af4015c2b90057154c015cadd00571a54015c5b300572b34015c77b00570bec015c4510057024c015c17f005700ac0f3c48503cf0f041f8417f88a205fe26e817f893205fe27f817f87ba26fa0b8c6ed135505161488044827b18fc09ec26f126104ee47186108247114c3a540b18dc22652048cd1f01231ffc68e404f8d6618b2024cad500933974024c85d1221011656e8045809e011614580458a5201161dd8045809e01167b780458bb6011664680458bc2011656080458bca01162e88045819a) (ReplayFast.packedGroup 6 0x44e56381138296044e566811383f2044e29681138dc6044e36e81138daa044e5608113810a044e2ef81138ff2044e3bd8113800e044e561811395be044e56e811382f6044e470811395ae044e122811385da044e06681138a9a044e08781138d1e044e02a811383de044e16981138ae6044e0c8811394be044a176c3970afd0b4e25d82d388120b4e2f1823284a719d4129c2250d2907e606681f9800e07e601581f99ebe07e67b781f9877607e630881f98e1e07e656381f9829607e656681f98ef61e220f8c60f0ead07be56e81ef82f607be25c81ef81b607be2b681ef935a07be21681ef890e07be24881ef8d2e07be38f81ef8f721e220a5cacf02972b0c0a5cadf02972b740a5c17b029723840a5ce8b02972b5c0a5c4bd02973bfc0a5ce01029731640a5cacb0297368c0a5c88b029712e40a5c54d0297043c0a5c72f029715b40a5c573029710740a5c0eb0297037c0a5c0db029703940a5cad5029710b40a5c549029726b40a5c24502970fbc0a5c92d02970d6c0a5c3490297121c0a5c4910297171c0a5c69702970a740a5c71f02971c6c0a5c7890297094c0a5c84d0297207c0a5cd370297200c0a5c89302970ad40a5cacd029737240a5cae10297052c0f7c07703df292c0f7c8711061035e0bd80d78792035e06b81ef8a920fba015c2910055076e33481db939a0db20dbc305036f17e40dbc37b036f32340c9c65501a1050e377898a80572b3c015cabd0057001c015cac3005705ec015cadf005700ac0a1c97902872b540a1c3ef02870f240a1c3c102870fa40a1c34902870d6c0a1c8e102872b5c0a1c92d028715fc0a1cf5f02873dbc0a1c3bb028718440a1c70f02873a2c0a1c4bd02873bfc0a1ce01028703340a1cac7028734140a1c2450287050c0c9cb0503272b340c9cdc90327046c0c9c1b7032727bc0c9ca5f032722040c9c2870327252c0c9c8610327344c0c9c19303b71fe40edc43303b7101c0edc60b03b70c6c0edc52d03b719bc0edc1db03df05640f7c29703df24740f7c2d301f5064e72e81939b12064e1be81939a6e064e4d481938cfa064e4cb81939b32064e36d81938da2064e3d5819395ba064e56581939b46064e0c981ef897207be36581ef8fc207be2b981ef8db207be3d781ef912607be37381ef9a5607c20dbcac7036f2b340dbc11b036f36240dbc37d036f37240dbcd37036f2b540dbc245036f34140dbce5d036f2b3c0dbcabd036f0d240dbc35b036f2b7c0dbcf5f036f3dbc0dbc3bb036f18440dbc70f036f24cc0dbc4bd036f2b0c0dbceff036f38040dbcc59036f03340dbc8a3036f06340dbc4e9036f064c0dbc601036f1fe40dbc77b036f10cc0dbc94b036f14b40dbc6e3036f344c0dbc9a9036f19f40dbc997036f36640dbc6db036f1b440dbc1db036f36840dbc6cb036f1b640dbc6e7036f264c0dbc7ad036f044c0dbca83036f11e40dbc793036f0c6c0dbc95f036f25640dbc1b703df32340f7c40f03df17c40f7c5f903df1bec0f7c40703df1be40f7c5f303df0c140f7c09103df20f40f7c4cd03df33e40f7cd2b03df0d640f7cd0f03df132c0f7c32103df04fc0f3c2dd0cd1044e56a8113848a044e53081139492044e08981e7850e079e0df813c83b72b7c0edcadd03b712e40edc10f03b715b40edc57303b709040edc49103b7121c0edc48103b70f940edc20503b719440c841939586064e0c681939a6e064e563819395aa064e56e819398b2064e06681939596064e6d181938972064e043819389b2064e3e681938ada064e2b981938f52064e14e819381ea064e21681938922064e24381939126064e0a581938a5a064e371814f840a053e0de880e829736240a5cd0502972b1c0a5c8970297252c0a5cd13029734ac0a5c67b029726740a5cd9502971b1c0a5c6d702971b840a5c99502970df40a5c72702971b440a5ce5d0297010c0a5c67d0297265c0a5cd9902971b2c0a5c6d902971b9c0a5c99302971eb40a5c4e902972b540a5c68702971e240a5c71f02970a0c0a5c093029721340a5c235029726dc0a5c325029721040a5c2ad02970ad40a5c6d3029700440a5c6c3029704fc0a5cd9102970dec0f34143958e050e12281438dba050e3b6814380e6050e0f78143959a050e1ff814384a607e2039cac700e7273c039c68f0e3500ae567802b95ba00ae55e802b805601ce0668073800e01ce561807382f601ce563807395be01ce1ab807387d601ce1e28073872e01ce1d08073810e01ce5658073829601ce5668073886601ce29680738dc601ce0c9807390f601ce5608073843e01ce113807280570334015c00700572b3c015cabd00572b0c015c17b00570e5c015c3a10057021c015c14f00573234015c143005731c4015c6bf005717e4015c3050057213c015c8e100573a2c015cad7005700ac0edcd3703b72b340edcacb03b72b3c0edc7f903b736240edc37d03b737240edce5d03b736840edc08f03b72b7c0edcf5f03b73dbc0edc3bb03b718440edc70f03b724cc0edcabd03b712f40edceff03b738040edcac703b734140edcd1303b726a40edc67d03b7265c0edcd9903b71b6c0edc6d103b718040edc6cb03b733e40edc6d903b7343c0edc6e703b734b40edc99303b719ec0edc7ad03b726740edcd9503b71b1c0edc6d703b71b840edc99503b72b540edc24503b7)) (q (ReplayFast.packedGroup 6 0x32e065850b920213aa1fec68f0a15032e56480cb8a52032e56080cb93ee032e56b80cb811a032e3bb80cb9586032e55d80cb8a9a032e08780cb91a6032e27580cb81b6032e29680cb875e032e06583fd91c20ff61fe826081c32b1c070c42d01c32aec070c54b01c32b2c070cac301c31534070c0e10a27144c2adca8d0ab72924566454b8ada152e25c8ade8a1b2b1c286c7770a1b2b24286cac30a1b1a4c2a6420d95920836563820d8eee08364f5820d8a1a0836441820c8a1b2b0c286c50d159115260b68aca8a73246c1414529958e14a637185298ade12fa28cc913137d11264ac84488a27213c289c15112f10fee2a983fb92be0fee54083fb951a0fee22883fb87f61442106c20d15851436349854c89f31f5c3c044e788de05fa268c77b0f01133642784cd8a0e2a02265cac709970b64265c68f099723fc38f414b810a052e31d814a85eb059c17ac0f505e9052e564814b8116052e042814b857e052e0a58ac089931fe434a44bf897e2b1a261c54f098709c4261c20f079d12fe4ea8688896b09fc3c9430587ae0c121ddc1190a2107e673281f983f20af209dc13b0775126e30883ba837306e457041e38942078e59b849a83b3078c0ecc1d910e5128e695836a891f33e4047447594922a0a124ca4b1505025e04b824881df30f4077cc3f01df25b4077443f959e10fe355879e86ef0f0c1bbc83b06ef23440bc4195832a0dde21f83e48657125c195c48f065507d61bb81f482ff05b40bfc3e502ff02740bf413b82762b7a21dcd0508772b1c21dcd2708771aec21dc43b08eb24bc0f344718c26043a1cdc39b158d11961a684a282f305e416c439b91061c920b8c17107371f141cd41218242268a0fcce7b03f307e426144578dee13221cdc39b13550dae4d4836a8087010c22b445f9352115a047c08f1a2911660478d1286f3252c68942dd85ba0de2177c2ef0cd10abe15789b687670ecc4bd43a7874e262a159c2b313250ac6158899486d70dac4cb44578cfa265a1b4c36913390dce33d899c85ab1eec16a40e196da0dca06bc0e101ad10d621a8ace885f10bc56742fd85fa2b22225c9f712c5046e08d8ac8889324a439e416f826e05ba1dac84f07690dee1bd8ac482db05b456f41b58b6606d2221c7cd15b910f642f8ac28423257c108443b9a3e10ee0ea8d1c886b1fe419c43f99b220fe668783f8885f1a8c3cf44119cda10463c88e5e86cf0d9c4dc4409959a102652487e688071bc44bd43d78dce264a12ec98d04bb1fcc1eb411f987a047e61f811f823e09762fd828283db0974144414598e205160f68144870f079c385403b89ce00ee01d83868107249c04142f98de60be617c8403901a3a0a1ffc85707ff0a0c1ffcc3d07ff186461f43f99a4e05521f9c37707e707d41f9ce6b07e73a041f9ce7b07e726341f9c6ed07af262c1ebc9ab0ab50d163f0818c8107253c04143058f5a2762144cacd05133724144c09105131b4c144425d84ba1b0a156c043055b19f4156c997055b3664156c37d055b1b2c156c38f055b1b44156c94b055b1afc156c5f9055b0c14156ccf9055b3454156cd2b055b19ec156c99d055b3654156c6c7055b1b5c156c6e1055b2654156ce57055b1ba4156cd0f055b349c156c679055b26e4156cd91055b1b0c156c6d3055b0ab41a2c9b7068b394c1a2c4c1068b39bc1a2c165068b1b141a2c36d068b0d8c1a2c70b068b19a41a2c2dd068b03441a2cc3d068b30fc1a2c615068b185c1a243cf93de0f3e4fe8286872f394c1cbc79102c90e4656783918eda0ce21c1c76d0e8507e60fc8f0086f7055c1bdcb0502b10dce4e8837391060dce203845e86b3010c1acc67d06b3265c1acc94b06b31afc1acc5f906b30c141acccf906b334541accd2b06b319ec1acc99d06b3366c1accc5906b3139c1acc2dd06b319a41accd1106b3349c1acc67906b326e41accd9706b31b341acc6d906b31b9c1acc99306b32b0c1acc70b06b30d8c1accd9306b31b241acc6d706b31b841acc99506b313041acc9b706b30ab41acc6d306b31b0c1acc65d06b3222c6d041db85ba076a106c6d5041b1e24106c54d041b083422f429388c606965258a86826b069409ac29307a504ce093813387a604ce09a8133825a055a093c127026704cc0ab433d95ae0cf6746833d8632130218dc5f906090c2e20c8a80838b27dc0f241c3838607160e287a085a7079456b42958da60a5668782958d860a56693825d82aa3642129c17d04a705e43cf41ef95aa07be3b181ef83de0a520fcc171072107be5ad81ef861200b20a5cad70297175c12e41138822044e24f811395ae044e20c81e480572b3c015cabd005503760a088a080572b7c015c0cd0057001c015cac300572b3c015c02b01bb0374089cac702272b34089c3a9022705ec089c4c702271144089c11302972b2c0a5c77b02971fe40a5c43102971a5c0a5c2530851044e56e81138046044e253808681bb001c06ecac301bb05ec06ec02b01bb2b3c06ec0cd01bb3dbc06ecf5f01bb2b7c06ec3bb01bb184406ec70f01bb2b1c06ec14b01bb0bb406ec11301bb2b5406ec76901bb0d5c06ec3a101bb1ab406ec08701bb2b3406ec77b01bb1fe406ecac301bb043c06ec72f01bb037449f4113800e044e5678113819a044e01581139ebe044e7b781138776044e30881138e1e) (q (ReplayFast.packedGroup 6 0x36240a1c37d028734dc0a1cd05028731640a1ca4b02870bb40a1c18d028713a40a1c1b7028711640a1c45f028736640a1c6db02871b440a1c0cb02872b1c0a1c3ab028708940a1c9e9028712cc0a1c4bd028719440a1c49b02872b240a1c11b028723840a1ce8b02872b5c0a1ceff02873d040a1c4b90287021c0a1c0db0287137c0a1c3a1028712ac0a1c0f5028726b40a1c97902870d6c0a1cad5028739740a1c245028722040a1c2870287224c0a1ccf9028721840a1cd2b0287343c0a1c7ab02870dcc0a1cd27028736540a1c15502871b340a1cd9102871b640a1c6c902870f5c0a1c6d7028739540a1c0b1028739b40a1ce5102870be40a1ce6902873a140a1c403028710d40a1c79f028719d40a1cc8d02870dec0a1c493028704940a1c05f028731cc0a1ce75028703440a1ce7f0287079c0a1c14303f31c2c0fcc70303f30d8c0fccf0303f31f0c0fcc45703f31b4c0fcc2bb03f3056c0fcc6bd03f339340fc449395be124e2738646886b2b7c21ac5b3086b1f5c21ac3e5086b1e2421ac46f086b11fc21ac52d086b1b8c214c80f04091056564841595be10563c084158ef6105656584158b1215b21e3cac9078f001c1e3c4d7078f12e41e343ab8ca20eae56f83ab95920eae0bd83ab86720eae21a83ab8abe0eae2d983ab92260eae3eb83ab937e0eae56583ab8a5a0eae37183ab87ca0eae26f83ab8f020eae1fb83ab878a0eae56083ab88de0eae00383ab8a9a0eae04383ab8aea0eae02983ab89560eae07a83ab8c8e0eae24583ab802a00ba1cccac907332b0c1ccc00707330e641d5c3ab082b088c20ac181082b0b6420ac741078f2b2c1e3c77b0f010eae56483ab95860eae00383ab878e0eae26b83ab89760eae1d5841589722b7a1e3cac9078f001c1e3c3c7082b0ce420ac771082b2b5c1d7c781075f1f5c481439995920e665618399800e0e661cc83af89ae0ebe25d83af87560ebe25c8ade8757152c1d5cacb07571c3417e439985160e66564839995860e660038399878e0e6619c83998f020e663eb839992060e664708ad686eb2b241bac77b06eb1e041bac43306eb19d41bac69706eb10a41bac41907550cae386893085832b24160cacb05831dec160c22505831c34160c6970583260c160c41906e108e6207823984da08e6116873e846f1e0c45441c592261ca2065cabb01972b24065c0cb038b2b1c0e2c777038b1d0c0e2cac3038b001c0e2c767038b032c0e2c17d0389032e11b80cb9576032e0658239958e08e63bb8239907608e62d9823984c208e61458239844605e211bcac9046f2b0c11bc007046f1d9c11bc0cb038b2b1c0e2cac9038b2aec0e2c261038b1a440e2cac9038b2aec0e2cac7038b09840e2c415038b071411bc81115ad020e2f78082834b263c0d2c1a50ab1068e08b81a390b2118a08bca87022f09cc070ca4b0a71032e07080cb882a032e35980cb8196045e56681179592045e1488117838a045e58281178516045e56e81178d56045e55d8117958e045e3bb8117886a045e19c81178b66045e48981178ae2045e08b81a39582068e37181a38ece068e2be8688822f2b1c08bcadd022f2b0c08bcacb022f15c408bcad7022f2b3408bcac9022f032408bc575022f153408bc117034703ac0d1c0db034713ac0d1c8f70347021c0d1c3af034714b40d1c6e503471b8c0d1c2e903470dd40d1c02f034712ac0d1c45303470cac0d1c84d034726f40d1c32d03470c940d1c323034702a40d1c1a3046f08dc11cc4f7047308e4160c65105830b041a3429385261aba08bc11707330e641bd448d835212360d5828485b71b5416d4415882a12364b38ac6882b2b7420ac415091b27dc246c8e115ad105620a848d8eee2b1a20acabb082b2b3420acac9082b14cc20ac3e9082b124c20acac7082b038420ac48d082b125c20ac007082b032c20ac28b082b10542b644979592125e56684979576125e3b384978f02125e24b84bf8d2e12fe49a84bf852212fe2868338841b14a45604185841a2b0a04ec3ef013b0fa404ec0b5013b027457040e195ba03863b980e1957603860c280e18b0a038656180e18dd603862a680e1959203862c280e19586038637580e1958e038636e80e18a2603864fc80e18ee6038620e80e18af6038625f80e181c22b522c2cac90b0b2b1c2c2c6dd0b0b001c3b3457d819a0e122afc7130671156e28189c48a9716f456545139592144e56385138dba144e4fc85139576144e14885138516144e1c88513959a144e3c4850d8fae2a22285c4f91599133621a8acc841b18e4106cb630b0d032e56380cb9592032e56180cb81960836066820d8192083656083fc81972b74065c0cb041b0834266c50d01c1032e56180cb9592032e56a80cb8196133606484cd8a522b021fec6e30ecd032e56a80cb81960ff64ea8ac681972b54065cac301972b24065cac701971ddc065c52901972b04065c0850197032c1fec90107fb13ac2a640cb9592032e29480cb9582032e04280cb9576032e3bb80cb81960ff656e83fd87fa133656584cd9592133656184cd8a9a133634784cd8f2e133647b84cd89d6133634684cd899a142e37d850b8dca142e438850b850e22421fec56d07fb12e456f40cb8eee032e56480cb9586032e4fb80cb95ae032e04680cb8a52032e56080cb87fa032e56580cb8a9a) (ReplayFast.packedGroup 6 0x3840dbc79f075d038656480e1959a038600380e1846e038606b80e18856038656a80e18af203860bd80e191c2038656b80e1848a038621680e18c62038639f80e18f02038622480e19206038640480e18f0a03820a1cad5028715e40a1c62502871cfc0a1c259057504be065812f81ae04be7b7812f828604be7af812f827604be566812f885604be56a812f958604be564812f800e04be2bc812f95ae04be470812f82fa04be319812f924a04be494812f828a04be35f812f95be04be25e812f830204be700812f869e04be1d2812f87e204be15f812f88a604be197812f825e06de6c481b786fa06de62b81b79a0a06de72e81b7884a06de69b81b79dfe06de6e481b78ece06de3c081b7879a06de37281b78ef606de56081b7912606de56581b79b4606de2b081b7808606de44b81b78e4e06de30381b78b8e06de6cc81b786f206de36881b7836e0bbe00d82ef8d960bbe69582ef99f20bbe177832b8db20cae1b9832b9a1e0cae35d832b8e160cae1eb832b9b2a0cae0aa832b86c60cae3d6832b8d8e0cae6c8832b8f860cae1b6832b8dae0cae369832b855e0cae362832b81620e5a0a1cacd02870d440a1cadf028712f40a1cac90287035c0a1c42b02872b540a1c245028736240a1cac3028715e40a1c007028710940a1c41f028710b40a1ceff028708dc0a1c76702871e040a1c3cd028711240a1c52d02871dec0a1c78502870cac0a1cacb0287368c0a1c897028707b40a1ce01028507b60c081ed851607b61118454828739740a1cd3702872b240a1cad5028709140a1c8930287010c0a1cd9902870df40a1c6cb02870e3c0a1cd0502870de40a1cd2b02870dcc0a1cd9502871b1c0a1c38d0287002c0a1cdc902871b5c0a1c2b302871eb40a1cac3028711240a1c0cb02873dbc0a1cf5f028704ec0a1c5790287001c0a1c2bf028702c40a1ce57028702540a1c633028707b42c040959cba025669b80959126025602180959b3202561be80958d9602561c780959a0a02561bc80959a5602561b980959b2a02563638095871a025600580959b92025636b8095856602563d6809595aa025605880958f22025617c8095959202562248095893602567b780959ebe025638780958196025609d809595be025649280958b5a02560a28095914602563f080958d7e025620c809593de02561e780959d06025604a814390c2050e1128143903e050e7288143840a050e734814387c2050e47781438f32050e73281438ca6050e7268143991a050e0ad81438636050a0f6cad503db15e40f6cd0503db1a8c0f6c62103db20a40f6cc8d03db1cfc0f6c71d03db09640f6c27103db05140f64387884a0e1e28a838789ee0e1e22283da86a3035c1a8c42b06a32b541a8cac906a32b0c1a8c57906a3001c1a8c42d06a31e041a8c44906a3240c1a8cacd06572b0c195cad506571e14195ca4b065716b4195c28306571604195c2590e7d0b8e36182e38f860b8e6d182e386c60b8e300838683db1afc0f6c31b03db0a1c0f6c00903db0a140f6c1b303db00740f6ccef03db00ec0f6ccf903db079c0f6cd0f03db1aec0f642bb95920aee00382bb8f020aee48182bb88920aee0e6886a82bb2b2c0aec7f902bb292411941579592055e0ae815782ae0aee0428440822321b41f540d795ba035a00cc01909e1035e06b811195be044615d811182f60446470811185da044656b811185c62b3201bc04b006f044401bc03700690b8e56482e395be0b8e2dd82e395960b8e06582e38ef60b8e3fc82e388660b8e3c082e3819a0b8e01582e3800e0b8e5b082e385160b8e11182e3821e0b8e56082e38ada0b8e46182e389760b8e45182e38c7e0b8e40282e283b7010c0edcd9903b71b2c0edc6d903b711640edcd2b03b70dcc0edcd9503b71b1c0edc6d703b70acc0edc37d03b71c9c0edc00b03b702c40edce5703b71ba40edc2dd03b7343c0edcd2703b705540edcd9103b71b0c0edc6d303b7056c0edce5303b713040edce6f03b705940edc83d03b71b140edc70503b50aee56482bb95860aee00382bb8f020aee56682bb95920aee56f82bb8ef60aee56582bb897215b206bc0d715990a567af813a82f3056c0a1ccf90529035e56480d7958e035e06b814386a2050e3b681438dba050e0a1817991c205e656b817983f205e61458179844605e60bc82bb8f12149a0fcc55f1205050e5648143958e050e06b81439586050e00385a881af2b2406bcac701af0e6406bc17b01af238406bcad701af240c06bcadf01af292c06bc2ed01af035c0a1c14303f308940fcc1f90577208415dc1790577115415dc52705772b2c15dc78105771e2415dc3f70577001c15dc70d0577043c15dc6130f1d07e60bd81f991c207e656b81f9920607e656f81f985da07e60a181f9844a07e60fc82bb95960aee1ba89c283f32b7c0fcc4b90ad9050e56f814382f6050e0a181f9844607e622a81f986ee07e61ba8aca82872b240a1c55f02870eac0a1c6e30845035e56380d78732035e0bd80d79592035e47080d795ae035e56f80d785da035e48180d79496035e40480d79ede035e14580d7960a035e6e480d78756035e1e380d7882a035e06680d7821e035e06b81439596050e3fc81438866050e309832a81af2b7c06bc17b01af033406bc10f01af035c0a1c54d0287009c0a1ce010287)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e02b80679596019e3fc80678ef6019e21980678f02019e29680678dc6019e01580679582019e41680678446019e04280678d1e019e38e80678412019e204840680af2b2402bc42d00af05ec02bcadf00af0bb402bc0cb00af10ac02bcad500af238402bcad700af091402bc42500af107c02bc1ed00af12e402bc02300af1a3c02bc02b00af0ff402bc76700af0afc02bc78100af2b0402bc52d00af1e1c02bc77b00af015c033c71d00cf0894033c69700cf1554033c48700cf019c12640959592025606b8095885a0256097809582f6025601f809595be02561768095897a02560658095959a02566c480958856025656a809591c2025656b8095848a02567458095884a025620f80959dfe02561458095960a025670080958056025611b80958ece02563c080958a5a025637180958f0e02563bd80958f0a02565608095959602566d180958192025644b809580460256347809580ae025638e8095844a025640f80959052025604a80e18a9a038604380e18aea038602980e1817a038607a80e181be03864d680e186920386243814e812b372404acd37012b224c04acd05012b0de404acd2b012b0dcc04acd95012b1b1c04ac6d7012b02c404ace5d012b010c04acd99012b1ac404ac6db012b1b4404ac6cb012b1b6404ac3d7012b1eb404ac49b012b3dbc04acf5f012b1c3c04acadf012b2b3404acad5012b032c04acac9012b112404ac093012b056c04ac6d3012b1b0c04acd91012b055404acd27012b343c04accf9012b0254070ca4b01c316b4070c28301c31cfc070c2590c790256564809595aa02562248095959a025604a80e18e7e038631e80e184b203860a280e18506038635f80e19146038618d80e18832038664680e1840a0386178859880af2b2c02bc4b900af2b0402bc0c900af05ec02bc42500af213402bc25100af093402bc2b500af0adc02bc0db00af1d1402bc9ad00af03d402bc49100af0d6c02bc34900af121c214403f959a00fe564803f81ae00fe215803f95aa00fe097803f82f600fe470803f95ae00fe122803f81c200fe02b803f807e049648181259012049608d81258ca204965258125850e049656f812585da049609281439596050e3fc81438ef6050e09e814387ee11c2092cadf024b2b24092c1ed024b12e4092c7dd024b1e7c092c3c3024b0f94092c7d7024b0894092c47d024b1a5c3c4403f80ae00fe070803f959a00fe097803f82f600fe470803f95ae00fe06b803f920600fe328803f807e049656581258ff204961ba8125844a04961118338807f05ec01fcadf007f0bb401fc1ed007f12e401fc125007f033401fc675007f153401fc087007f043c01fc027007f02f401fc3a1007f26b401fc03f02870d6c0a1c349092504960bd8125959204963b381258f02049637181258fae04965608125867204962ba8125844a049606d81258d2e049624389ac80af038402bcacd00af04bc02bc17b00af238402bcad700af2b2402bc0d700af0a2c02bc057024b270c092c79f024b2b2c092cadf024b16cc092c913024b240c092c651024b1f5c092c3e5024b0fdc092c481024b043c033c0db0d59015e0708057825e015e0bd805780ce015e066805780ae049620e854c80af019c02bc67500af033402bc0e100af2b3402bcd8900af035c02bc42500af2b2402bc42b00af2b5402bc12f00af05ec02bc8e100af2b5c02bc24500af224c02bcd0500af34dc02bc42d00af240c02bc80900af046c02bc65100af292c02bc88100af0a1c02bc37900af218402bcd2b00af0dcc02bcd9500af015c092cacb024b0574092c7f9024b1dec092c6fb0471015e69b80578196015e06b8057884a015e56480578856015e56a8057825e015e0bd805791c2015e56b8057848a015e44980578086015e6c480579b32015e35880579b92015e36d80578516015e70080578da2015e72e80578f56015e36680578db2015e1eb80579caa015e736805785f2015e56f805785da015e25e8057991a015e62c80579d16015e7b780579dfe015e25c80578a9a015e0438057821e015e0138057817a015e1d08057935a015e1bd805786b6015e1a480578902015e0bf805787ca015e09280578482015e639805780ae050e7af813a80cf035c033c12f00cf05ec033c42b00cf2b54033c68f00cf2c14033c28b00cf0384033cacd00cf04bc033c17b00cf2384033cad700cf2b24033c0d700cf10b4033c42b00cf2b54033c76700cf1e04033c90300cf14b4033c6e300cf1dec033c78500cf1944033ca4b00cf1f5c033cadf00cf2b04033cacb00cf0ce4033c2ed00cf0324033c4b900cf0894033c54d00cf021c033c10f00cf26cc033c02700cf014c033c29d00cf02f4033c3a100cf0a0c033c9ad00cf24b4033c34900cf121c033c48100cf08d4033c17f00cf0814033c84300cf019c40740e1959a038656480e181ae038621580e195aa038609780e182f6038647080e195ae038612280e1885a038600380e18af203860a180e181c206de14581b7844606de16c81b7836e0aee41582bb8c7a0aee49482bb85760b06160874085772b2415dc0070577187415dc4cb05771e1415dc9ef05770dc42d641b7885606de56a81b78af206de56681b7848a06de21681b78e3a06de40488fe81c32b24070c00701c32b34070c17b01c32384070cad701c3) (ReplayFast.packedGroup 6 0x1ce566807381da071202dc94500b7254c02dc5e900b72b5c02dc95b0c7900fe00c803f958600fe01f805b844a016e111804e807f2b1c01fc03f00b7006402dcac300b71acc02dcac900b7001c02dc02b00b72b5402bc0cb00af114402bc8df15b900fe563803f803200fe561803f8d6600fe564803f800e00fe015803f95aa00de00c8037819600de56e8037885600de460803795ae00de0f280378832237a015cac3005724ac478401995ba006601b8019807e006653b801994ea00661d4801980e6006600c802b8056015e0f4805782f6015e470805795aa015e1f4805795ae015e1ae80578b46015e2fe80578e92015e41f80579592015e56380578dba04ba015c01900572b24015cac30057001c015c5a9158d00660398019806e006656f8019807e0066531801994ea00661d4801981960066564801988a2006600c802b83d200ae0bd802b91c200ae56a802b87d200ae56b802b812e00ae252802b80ae00ae111802b892200ae563802b8056016e2dd805b848a016e3d1805b9596016e0c8820080af2b1c02bc03f00af032c02bc03700af29d402bcadf00af01cc02bc01900af025c02bc4a700af05ec02bc4c700af0ea402bc77f00af030c02bc8e100af2b5c02bc1e900af2b5402bc45100af298c02bcac900af055c02bc69700af03ec02bc05700b5025e0bd80978752025e1f4809786ba025e470809783d2025e22880978a22025e19d8097958e025e24880e0803300fc00cc0cb0033114400cc07300332b7c00cc3a900332b2400ccac30033001c00ccac70033025c00cc7a30033129c00cc4ff0033129400cc78100330f3400cc52d00331a5c00cc6910033080400ccac10033089400cc1dd0033032400cc17d003303dc00cc6950033035c00ccad500330d5c00cc3f100330f0400cc3bd0033171c00cc0d3003321ec00cc42b0031035e56180d795be035e2bc80d7830a035e31980d78f66035e49480d79596035e25c80d781e6035e1f280d789ee035e0b982a281930774064c22501932b0c064c07301932b7c064c03f01930ea4064c4c701931dfc064c3e90193034c064c48501930ae4064c0f701931a54064cacd018f244c1f24097958e025e56480979586025e0038097807e025e228809780e6025e56f80978752025e28880978776025e2708097959a025e0638097844a025e07b80978446025e1138097843e025e4f8809785f6025e26480978a5e025e26e80979596025e1e280978856025e2488097880a025e28a809795aa025e1f480978402025e0518097814e025e0e38097812e0612063cac9018f001c063c6970ecd01ce148803e806f032401bc0c7006f05ec01bc03f006f0ea401bc3e9006f01cc01bc491006f089401bc3ef006f07a401bcad5006f00dc06bcac901af088c06bc87701af0f0c06bc33901af135406bc7a301af129c06bc78901af033406bc00701af19d406bc7b101af049c06bc08715950326148803e80e7031c039c11900e701cc064c6eb019300fc064c4a7019305ec064c8e101932b5c064c3a90193035c064c0c9023b0fbc08ec1e9023b2b5408ecac7023b055c08ec11d021d01ce0638073823201ce5648073806e01ce01f8073875201ce0bd807391c201ce56b807381ae01ce2d180738dd601ce500807387d201ce1ae807383d201ce56a8073958e01ce3b68073848a01ce43b807380e604963ab812587f604960fe8125824a17aa097c76d025f21dc097c073025f1d5c097c1fd024b09fc1434119958e04665648119806e046601f8119823204963d18125819a0496253812581ae04960648125818e04960bd812591c2049656b8125875204961f7812583d2049656a812582ae049608e810e823300fc08cc4510233035c08cc0c7023305ec08cc3a902330fa408cc35d0233238408ccad7023307a408ccad5023300dc08ccac90233144408cc4d5023310b408cca0d02332b1c08ccac10233038408cc7670233110408cc56f0233210408cc0cd0233154c08cc71f02331d8408cc08b0985038656b80e195aa038621680e1941a038656080e19082038646780e18ade038611a80e18296038610180e183fe03860d080e18142145206bc291007d032601b80c9959203260038766818f2b24063c037018f2b0c063c0070f45016e3058aca806f032401bcac7006f2b7c01bc03f006f0ea401bc17b006f0fbc01bc3c9006f0fa401bc349006f0d6c01bc4c7006f1dfc01bc0c3006f238401bcad7006f07a401bcad5006f114401bc291006f14b401bcac9006f1b8c01bc697006f080401bc0c7006f055c01bcac1006f087c01bc1dd006f016c01bc03715c1032656180c9958e031e56f80c7807e031e22880c78522031e1d480c79592031e34880c78dc6031e34b80c78402031e04a80c79582031e11280c7859a031e0ee80c78776031e08c80c78572031e25380c787d2031e06380c9899a032624280c98b8e152204ac451012b0a4404acac9012b1a4404ac3370d2d00fe563803f95ba00fe01f80958eda0256564809581ae02562168095885602562b5809595aa02562bd8095958602560bd868e807f00fc56e40678906019e16383e480af2b2402bc1ed00af00ac3b3403f959200fe065803f81ae00fe215803f95aa00fe097803f82f600fe470803f95ae00fe122803f885a00fe212803f959a00fe01f8057812a)) (q (ReplayFast.packedGroup 6 0x3cc076c1bb01db2644076c98701db0934076c27301db045c076c0ed02270a1c089c26f0ef1030e07080c38032030e04a80c38c46030e061820481a700fc069c07301a7016c069c01901a72af4069c25301a72b2c069c09701a7035c069c76b01a71dd4069c0e101a72b34069c11b01a71a1c069c76701a70a2c069c75301a703ec069c42b01a72b54069c79f01a70a44069c1a501a710b4069c68f01a503ee00c80fb959203ee55e80fb851603ee3cf80fb8d3e03ee21580fb95aa03ee14880fb959a03ee0d280fb885a03ee56b80fb91aa03ee12280fb8d1e03ca070c0e115bd03ce56680f38ec603ce3af80f3845e03ce08b80f3834603ce42780f388c603ce14380f382b203ce42980f390b603ce52480f395c603ce39b80f38cbe1e62070c5bb1595035e00c80d7957a035e19c80d78516035e0c18740812f2b2404bc019012f025404bc52d012f1b8c04bc697012f081404bcac1012f025c06bcadf0187032c061c0b3018700fc061c037018701cc061c01901872af4061c05b0187094c061cacb01871094061c41f018706f4061c0950187030c06bc54d01af043c06bc05301af191c06bc343013d034e56a80d383ca034e45884ee81932b34064c7850193070c3c040c38972030e01f80c3806e030e03980c38032030e55e80c380b6030e12980c38522030e06580c3812a030e56b80c39206030e32880c38a9a030e08780c380a6030e32380c3813e030e236888681670744059c1c70a29027e24e809f918e027e236809f838e191a04bcadf012f2b2c04bc4b90ad9013e564804f810a013e560804f8dc6013e046804f809e2b5a037c49900df127c037c06f0d69016e02d80978ff22b3202dc03f00b7006402dcabd00b7016c04bc383012f1db404bcac9012f025c04fc42d013f10ac04fc57b013f1a3c56a4097959a025e489856c80cf2b2c033c74500cf160c3c4405b807e016e564805b80e6016e01b805b8032016e55e805b812a016e02d8067844a019e16680678446019e033809783ba025e0428097960a025e04680979582025e100809795ae025e1c280978e36025e2168097959a025e1e180978d56025e56580978b66025e48980978266025e26f8097810e025e25381f880cf0064033c05b00cf0894033cac900cf2af4033c22300cf0f0c033c6ab00cf089c033c21f00cf0b34033c09500cf00fc033cacb00cf01cc033c03700cf025c033c42d00cf1094033c49100cf1534033c41d00cf1c6c033c71d00cf1b94033c6e300cf2134033cac100cf2b34033c4ad00cf244c033c0eb00cf0b0c033c067013f254c04fc651013f2a1c04fc2910761025e5668097922615b204ac419012b114c04ac45105a5016e01f805b82f6016e566805b9592016e00c805b80b602560428095811a0256560809595ae02563718095812a013e216804f8856013e56a804f848a013a04ac9130ad9016e489805b807e016e564805b80e6016e01b805b9596016e02d8095903a02562a68095883a02562d980958032025655e80958196025604b8095885a02562128095813e025604a80b38e3e02ce05980c38366030e0dd80c389ee030e06e89c081672b7c059c3310f1102562968095812a02ce18580b2813f10ac04fcad5013f109404fc42d013f2b7c04fcacb013f01cc04fcac9013f251404fc953013f054404fcad7013f0a4404fc453013f02cc04fc52d013f1e2404fc687013f1c7c04fc7d7013f0c9404fc559013f2a2404fc09f01872134061c45d0187099c061c923093902ce10280b3870e02ce05380b381460c8a04bc9130ad9016e566805b8032016e55e805b9592016e01f805b8e86016e565805b8b66016e039805b806e016e489805b80b6025e2168097883e025e21280978a9a025e20e80978e3a025e38d80978a5a025e37280978dc6025e42680979582025e1918097810a025e0cb8097870e025e1488097814e025e10280978832025e22982d280e72b24039c0cd1029016e489805b807e016e565805b80b601ce00c8073957a01ce56480738e8601ce2d98073806e01ce065807389be01ce2a68073821e01ce40b807380de01ce0398097810a025e58280979582025e16c809782a2025e09980978dc6025e3a28097894e025e2af8a8680e7037c039cabd00e7205c039cadf00e7244c039c5b300e704d4039c74500e702fc039c4a700e703d4039c37b00e7044c039c46d00e711bc039c47f00e702cc039c90300e7194421a405b807e016e00c805b957a016e355805b8786016e145837680af292402bca4b1291013e56a804f8116013e046804f810a013e56b804f9582013e4a9804f91aa013e2b7804f9082013e412804f8e3e013e2a7804f8ec2013e4f7804f841e206201bc019006f00dc027c225009f088c0274037803200de02d8037925600de56a803780ae00da02dc01900b7016c039c22500e7088c027405b8032016e359805b9592016e003805b957a016e02d8073812a1d9a02dcac900b7001c02dc01900b72af402dc03700b72b5402dc05b00e70a2c039c073012f2a0404bc419012f1a5c3b34073959201ce4a9807395ae01ce408876680b7006402dcabd00b71acc02dcac900b71e7c02dc00700b7016c039ca870a15016e2d9805b8032016e359805b9592016e003805b8af2016e31e805b807e016e4a7805b80b601ce3c080739596) (q (ReplayFast.packedGroup 6 0x349c08ec369023b365408ec6cd023b1b6408ec3d7023b0df408ec38f023b1b4408ec155023b364408ec6c9023b1b5c08ec0b1023b395c08ec6e9023b02a408ec4fb023b0d8c08ec7c3023b1b4c08ec15b023b394c08ec165023b1b1408ecd050a89046632a8acc822f006408bcac5022f05f44464113959a044e49081138ab2044e4938113838623ca063c5b3018d03ee0ce80fb82de0a12079c0c901e72b84079c35b01e7250424e40ed8eea03b62bb80ed91b203b62cd85b881c316bc39f40d7813630f2069c01901a72b14069cabb0421032e1f580cb890214ba064c349019311b424e40c3968e030e1a080b787920fba03fc3eb00ff0f2403f40a99cae104204fc019013f2b1404fc6a30991020e55d83c280ef25cc5654071958e01c63bb8071803201c6562807180e201de34580778ff22b32038c08300e32b1c038cadf00e30064038cac500e31ddc038cac300e31074038c87500e31534038c10b00e301c403bc077013f1aac04fc03f159901de0668077958e01de04b80778efa01de5ac8077958201de067807780ee027e56b8210812f2b2404bc6e50f45020e56380838eee020e041809795920236563808d8daa0236372839a81072b1c041c77710dd01fe1a0807f95c201fe1e283ea80ef171c03bc8b307d901ce301807391d61272037c6d10609017e3bd805f9596017e150833080071e14001405b8376200a027c3490c8d00fe3fc8904806f349c01bc1e71a21006656e8019958e006600c8037957a00de02d8037806e00fe112803f84460ce201bc05b006f017c01bc083006f2c1401bc019006f2af401bc03f006f094c01bc073006f00dc027c0cb009f0254027c04f00df0544037c54d00df043c037c02700df0234037c49900df0214037cac100df027c037c49f00df02dc037c35d00df01fc037c07700df201c037c09700df1bec037cadf00df11bc037c06f0153191c054c0e301531e54054c4bb0ad9027e56b809f8116027e1fa809f90961f2204bc08d012f2b5c04bc3cf012f0a1c04bc437012f09ec546408380be020e56480838106025e36e809788422b32041c05f0107020c04bcac9012f10c456640839592020e06580838032020e04a808380be020e55e8083807e020e02d808384a6020e0398083806e020e29680838dca020e36a80838dc6020e34b80838d3a020e10280839582020e14880838f3e020e19c80838ea6020e56680838d3e020e35b80838ed6020e38c80838e2e020e38680838ef6020e3c080838106025e4988097852e025e2a58097837e025e2318097950e025e139809780ae025e1438097845e025e11680978556025e13680978ede025e215809790f6025e02a8097882e025e054809785ca00b2041cadf01072b04041c10901072b34041c77b01071e04041cac1010712e4041c56d0107107c041c425010702cc041c1bd01070f84041c0c90107020c04bc35d012f127404bc8c7012f11b404bc173012f029c04bc0a9012f00d404bc053012f012c04bc09f012f2b8404bc2b704a9020e56a8083959a020e0d280f280bf006402fcabd00bf016c02fc05f01070894041c2230671017e02f8083807e020e56580838032020e55e808380b6020e129808380e6020e01b80838196020e04a808380ee020e03f8083809e020e24c8083893e020e05b8083821e020e323808388de2b7a02fc01900bf2af402fc05b00bf017c041c2250107088c19c405f9596017e00c805f957a017e02d805f80be020e3b680838722020e041809783061d02041c01901072af4041c05b0107017c041c28b0721017e56f805f8196017e00c805f812a017e02f808381c2020e212808392ca020e55e8083807e020e02d808384a6020e03980839596020e22a80838ea6020e1f1855280bf2b7c02fc01900bf016c02fcabd00bf0a2c02fc79f00bf1a7c02fc0e100bf10ac02fcad500bf0a4402fc09700bf00fc02fc25300bf2b3402fc68700bf069402fc75300bf1d9c02fc11b00bf10b402fc03700bf2b2c02fc0d700bf1dd402fc76b00bf025402fc07300bf12e402fc0fb00bf034c02fc08300bf0d7402fc48100bf0d5402fc34300bf030c02fc68f00bf099402fcad500bf2b2c02fc71f00bf20d402fc76300bf1d7c02fc1b100bf08bc02fc26700bf211c02fc5f100bf156c02fca8100bf17cc02fc84f00bf13d402fc15900bf0cb402fc3e500bf1c2402fc05f01db0adc076c2b50371030e21580c395aa030e21680c384a6030e03980c38d1e03ca041cacb010712e4041c01901072af4041cac90107016c041c28b0107032c041c0e1010710ac041cad501071e7c041c2910107025c041c03f0107094c041cacd01071a1c041c1a501071e24041c78701071094041c42d01070254041c07301071274041c48b0107020c061c0c301db2b04076c38501db211c076c99f0ebd030e23780c388da030e56580c38c46030e10280c38146030e0e380c3849a030e32380ad80a602b2041c45d01072b2c041c4b901070064041c05b01072b24041cabd01070a2c041c79f01071a7c041c0e1010710ac041cad501070a44041c097010700fc041c25301072b34041c68701070694041c78901071e1c041c75301071d9c041c11b01071094041c42d0107035c041c77501071dac041c0730107030c041cac101070e14041c08301db0a4c076c71f01db) (ReplayFast.packedGroup 6 0xc8e39483238ef60ca217bc7850f010526112814984520b420a3c17d05a104de0a48137828e04de28a8137826e0bde22882f78446148a0d8c04303631afc0d8c31b036303440d8c2dd0363023c0d8cd2b03630dcc0d8cd9b036303f40d8cd110363349c0d8c1550363365c0d8c6cd03631b640d8c3d703631ac40d8c6db03631b440d8c70b03630d8c0d8cd9303631b240d8c6d7036302c40d8ce5703631ba40d8c0a9036308e40d8c1b105ef03f417bc70b05ef0d8c17bc36d05ef151417bc6011b450a9e0c582a795be0a9e3a7857e843b04fc10ec1e7043b1c2c10ec363043b0db410e4177854e05de0bb82d88497092c17bc701049d0bce2158adc85b3088c16c42bf857e0fa216bc28d05ad0bbe216871e839b10640e6c453039b206c540414f958e053e0a6814f82fa053e0a781cd9586073656481cd800e073600c81cd958a073637181cd958207363c081cd839a0bbe34282ef950e0bbe3f28acc839b2b0c0e6c007039b213c0e6c95f039b25340e6c2f3039b2b540e6c185039b07342b3414f9586053e564814f800e1d9a0a6cac7029b2b240a6c14f029b14240a6c14d05dd053e56e814f829e0bde56682f7922613620a7cac9029f00640a7c451029f2b0c0a7c007029f05f40a7c83b029f1e7c0a7c2cb029f053c17b42ef88a20bbe56182ef800e0bbe16682ef80320bbe56282ef82fa0bbe3c082ef8ece0bbe15482ef8b420bbe33f82ef83ae0bbe0ce82ef924a0bbe56a82ef958e0bbe2b482ef8e2e0bbe56082ef90760bbe1778acc829b2b1c0a6cac3029b05f40a6cac9029b001c0a6c633029b11440a6c2cd029b00640a6c3d5029b2b040a6c2f7029b001c0a6cac5029b22540a6c2a9029b0534191c67f0647257c3fa431795ba0c5e25c83178b2e1ca2081c0070207040c4dd430b82fa0c2e0c58632860b088c0a843018f0e2b3217ec7a90ecd0bee1a7841a80b7016c565426b8e3609ae391826b84d625f2084c76702130954084c0cd02110bde56482f7800e1d9a177c7d505df151c0d242ed819a0bb635c810e85d30064174c88f158909ee13d84b485cb001c17e412f99de04be0978cf085c7394c0ee400380062b12169c4d115910b2611484688587194454342c192ae2a0215fc84f057f0e8c540425f8032097e562825f92ae1d72078c651068d030e0c980f080af015c565407f818601fa11ac39304bd0216042823485771f04562408d811a21ba15cc5bf158507162d981c4825704ac56f41ed83da2b02151c5bb15b907662648ace814302840ec418f831e085a076c6a901d90a762d982c8833b199c0ce409f813e2b3a149c43115910a462338ace84ff116413fc64b091d09f6296876684df1dec43f426d83160b62133cac304cf0144133c0e5021507de3b381f783ee1e02132c38d00dd097e560825f85be097e044825f873a097e080828084b323441b040078bb6001a12acac904ab242c12ac767000f001c562425193d60942129c889158509464fa8286806f1b1c01bc6c9006f368c01bcd91006f180401bc03702a904260848ac2849b10ac23242418e5e2b5211cc2dd04730fe4171408381062b3a11bc27d08f102de0ba80b6846b022c11ac089046b05bc56b422f959608be6d1822f911608be1b6822f81fa2732116c6dd158d08a63b68ac6843b1b1410ec381043b19546e541799cba05e61be81798e4e05e6368817988b205e625181799b3205e636581798db205e61eb81798f5a05e6695817986e605e66ca81798d8e05e636b8179816205e6054817985f205e61438179826605e60bc81b6842f2b0c10bc0190b9507c656b81f193e607c2107c41b041f10742bd420995920826566820989a208264b482098cc608264488866840304c4100c12d07dd07e64af81f993fa2a020f6c2e903db033c016419389d2064e18d819399f2064e68781938d76064e0f3819383262b320f4c6d71b9103c61bc80f189d203c618d80f199f203c668780f19a5a03c61b580f19b3203c636580f186d203c66ca80f18d8e03c61c680f187ae03c60aa80f19b2203c636180f1871603c64eb80f083cb0bdc19f407980f2021a0eece6b03bb39a40eec5431c99073e0be858c83870ba431b4003959a000e00181c391e6070e4a6828280072b34001c1cf00070c5c001c2f1000506fe15081bf83160c020ddc0cd0377176c2a6412b877a04aa0dcc17d0373062c34a41b795aa06de72e81b790c2090a0d9c34f07d906c636281b187120c320d2cad7034b0d2c0d2416f82de2b120d2cad7034b0e8c2ae41a3842a19020b7c2f1120d053e561814f844a053e38b814f8552053e2c3814f8c66053e0b7814e8343114446f40838eee020a0cec66d033b161c0cec633033b08a40cec23d04bd065e0be819783161e7a039c0730665060e562818392be27720bfcad702ff257c33f417b848a08ca0b7cac502df25740b7c5dd0cfd05665628159929a133a0abc84f02af255c0abc95f02af1cc456b415183160b620a7c23d1219045e00c8117958a045e4af811795ae045e1a78116829706240a5c17515c105165628145842e051610e81458b9e23ca0a1c9ef08e904d61de813587ba021a099c881158d04be0d98ac6824f0a14093c445095104964ae85aa823b1afc08ec31b023b123c08ec4a3023b366408ecd2b023b33e408ec0d1023b079c08ecd11023b)))) (q (q (ReplayFast.packedGroup 6 0x824057c161015f04dc057c0b3015f0544057c0ed015f05dc057c1bd015f0334057c007015f0d04079402b865a00ae000802b845200ae111802b851a00ae292802b958200ae104802b8eee00ae415802b815e00ae56a802b924e00ae56e802b805602e649080b98172053646e8ad681730cb405cc0190173114405cc0010173088c05cc28d01732b3405cc82b0173255405cc2bb0173150405cc2a90173001405cc78901730a4c05ccacb01730a8418b40af88562b7204ec18b0299026e26c809b8002026e416809b813602760c5814c813712ec04dc00101371ddc04dc22901370c1404dc45101370a3404dc22301370b6404dc4550137145c04dc5210137131404dc8bb01372b2c04dc3d10137144404dc5d301371edc04dc6fb01372b5404dc09b013b0e8c56b409b865a026e566809b848a026e0bd809b879e026e220809b82ba026e13d809b8c3e026e13b85cc811b0064046c67f011b0aa43b34001959200061968001841200062168001800202360be808d8d46023610b808d811a026e36e8350811b0004046c217011b0a34046c331011b0cb4046c525011b2b04046c29f011b2b2c046c001011b085c046c6a3011b05f4046c08d0137012c04dc54d013707bc566408d865a0236292808d95820236111808d88a20236146808d84120236216808d800202360be808d8d46023610b808d869602361a8808d912a0236044808d95ae023603e808d8b920236020808d85520236372808d8aea023604d808d815e023614f808d95960236354808d8d32023619b808d813a0236427808d869202361f5808d8836023605c808d883a023602a808d91ee023624e808d811a0cee56a833b926e0cee4f685fc853f0cb414fc34b053f000414fc217053f1a8c14fc17d053f149414fcac1053f114414fc209053f10b414fc28d053f088c14fc33b053f15d414fc29f06ab03941aac1f306ab073c1aac4e306ab02d41aac35106ab1b7419b43518ece0d4627587a6866f14b419bc895066f01f447c400180320006000833795960cde182833790760cde2288337851a0cde1118337866e0d463b3835185520d4653b867e866f001c19bcac3066f06fc56f400180022b7a076c2d31599000656e8001865a000600080ed958603b64a18acc80030064000c32d00030824000c42b00032b54000c28d00030d2c000c17700031494000cac100031144000c42d0003088c000c1510003062c000c30f00031ccc000cacd00030334000c00700031ea4000cad700030a4c000c8ed00031534000c71d00030cdc000c0ed000314b4000c2a90003014c000c04b00031bd4000c6f900031a0c000c00111f10d2e196834b860a0d2e355834b957a20ea1a3cacb068f1d14125430590420c161828ac88663062c16c430586620c16468830584120c161828adc8687062c0a74305851a0c162028305860a2b0a19bc95f06590cc6146833188a20cc6111833185520cc629683318dba0cc60ff83318dc60cc6560833181120cc656b833186620cde5618337851a0cde468833a86630064198c32d0663257c2064209851a082656e8209866e0826104833186860cc6182833186622b0a1a1c30f15bd082600c8209865a0826104834395ba0d0e19b83438ece0d0e146834384460d0e227834388a20d0e56b834385520d0e4af867e8683012c2a6433b83160b6211fc4c715bd08261968209842e08261468209860a08262b68209897608260be82098d4608262928209958208262ba8209847e08261968209959608265648209959a0826104833b8df6154219bc32d066f0a3419bc6b9066f2b0c19bc18b066f0bb419bc56d066f0c1419bc8d1066f033419bc6a1066f12ec19bc33706771ddc19dc93b06771e5c19dcadf0677129c19dcac90677131c19dc86309890cde1968337851a0cde35c833795860cde2b68337860a0cde1118337866e0cee2908ade866f114424f433385a62b32198c0ff06590cbe00c8c8a865b00645624323885a0c8e202853a86171934563428f91ea092a0b4c169051d09ae20e826a821f0334087c007021d0bd656b82f588b60692174c52d05d31b74174c6e305d3243c27941e585ea07960b381e48303001c0c0c77b0f01006600c8181959e060611181808517001c3b34181803206065678181851606060c082e980320b3a164c18b02ad09461648ace83ef0dcc0fbc36903ef34dc0fbc6fd1a4d07be06682d281ff2aec07fc6a301ff0cb407fc68b01ff11a407fc5b301ff088c07fc32f01ff253407fc95d01ff257c07fcad701ff2b7407fc0ff03df0b640f7c151029d041618581059066161a07fc84f01ff16cc07fcabb01ff006407fc28d01ff0b2c07fcacd01ff2b2407fc2e901ff001c07fc27d01ff2b5407fcadf01ff1e0407fc1f701ff0cac07fc5ad01ff1f5407fc7d701ff0c8c07fc28301ff168407fca8901ff183407fc08b01ff094407fc18501ff272c07fc85901ff1a6c07fc10501ff03fc0f7432f8d460cbe00c832f95760cbe196832f8d720cbe342832f8d160cbe3c0832f8faa2b32196c777158d0cae4658ac886531e04192c007064b1a8c192c685064b0c94194ca8706531f945664325851a0c9656683258faa10ba0b1cd0f02c734440b1cd0702c718040f3402b958600ae003802a82032b04080c08902031234080c10102c700d40b1c1631189) (ReplayFast.packedGroup 6 0x96612c832c845f0b0419641f9865e08ba0a2c1f90659006600c8144830700640c1411982320cb208ec32f0239044e00c811280070064001439982ae0cb20b7c01902dd056600c815881870cb4061c32f018506ee0dd832c833b06741964193865a064e1978192839f073c19641db865e076a1cbc32f08750e4621f832c8423084419641e7865e079a16ec32f05b90c6e197831a86b30cbc1ac42ad865e0ab21c5c49506590e1e276832c870b1104196438392860cb21c0c8b906590dee00c840c80430084196436186c20cb21bbc56706590dd6235832c86e325c4196436792320cb21b2c8fd06590d5600c88f286970e7c196405d80ba0cb21a0c655065904e6197813886770cbc27240fd865e03f219bc32f06c90a6614c832c85e30bc419643338032155a198c52506590ca600c8546864b11dc196418f831e0cb2187c0190d090c1621c832c85e7006434042d78b4a0cb216ac95d06590b2e4a3832c85772534196429f92be0cb214dc95706590a3e2cf832c84f7167419642778bda0cb2137c6a5065909b6355832c849f19dc19642098ce20cb20ebc67306590756351832c839b175419641c98bce0cb20d1c0190769061e335832c82ff198c196417b8ca60cb20bbc0190b41058600c868282a3006433f414f865a053e00c814f8432068a092c32d024b0064092c125029f1824479414d959a0536564814d8f0205361378ade826f0cb409bc957026f2af409bc781026f1f9454340fb8e521e02076c6490659038602282d681730cb405cc31101730a643d340af82aa02be1b380af9a6e02be37e870a813b01d404ec0b3040900b62b7802d91f600b2042c0851591026e196809b88a20732042c019010b0cb4042c0af010b026c042c007010b1a8c042c085013b1a1404eca87013b1f7c5664085865a021604d808581fe02160e68085810a02764af809d95ae02761a7809d8932027604e80b98ad62b7204ec32d013b026c04ec95f013b2b5c04ec0ff013b0d3c04ec84f013b073404ec0af013b16cc04ec09d0173021405cc00701731a8c05cc4990173127405cc2f301732b7405ccad50173109405ccac7017315e405cc633017318f405ccb1b0173049405cc27d017302e4070c29b051d02e619680b992be02e656b80b9811202e62928ac0815f0cb4057c09b015f0214057c0ff015f0734057c0af01732b5c05cc34f017302e424c40af865a02be04d80af8d4602be0e680af810a02be00380af92be02be057808c81730cb405cc09b01731a8c05cc1cd01731e7c05cc09d0173021405cc00701730bcc05ccad501732b1c05cc579017318cc05cc2c901730234057c32d015f0064057c0070651027604e80af865a02be2928ac6813b0cb404ec019013b001c04ec6a3013b2b0404ec09d015f20ec057c79f015f08a4057c0af01730b2c05cc7810173055c19240af865a02be35180af800e02be04d80af814a02be04280af839a02be0d68766813b0274057cad5015f2b34057c019015f0cb4057cadd015f24a4057c925015f001c057c6a3015f1fe4057c913015f23cc057c157015f040c0a740a58032029619680a581160296044817e813b0274052c32d01fd0276196809d813602760e6809d95ba027604288de80030004130409b865a026e04d809d95ba0276563809d800e0276351809d808a0276234809d8f3e02762d9809d814a02763c0809d8ece027638b809d8c66027631e809d963602763d9809d8b060276269809c814b0cb4052c6a3014b0114052c79f014b16cc052cac7014b11a4052c09b014b2b74052c007014b02bc052c0b9014b1c5c052c633014b18f4052cb1b014b2b34052c913014b12b4052c0dd014b093c052c0a501c3145426d40b9800e1d9a057c32d015f1a8c057c045015f1e7c3ed409b865a026e56e809b810a026e351809b813602be02280af8f3e02be22880af813a02be21580af884a02be56a80af924a02be05780b989b202e64898acc815f0cb4057c019015f16cc057c007015f1a8c057c781015f1d9c057c4d3015f0c04057c1d7015f14b4057c08b015f0aa4057c205015f0ccc057c4fd015f169c057cacd015f03ec063409d8ada02764898acc81372b1c04dc0070b5102161968085844a02161118468808b2b1c000cac9000100ae0ea802b83921452000cadf00030cb4000c00100571ddc015c82d00571dd4015c76b005720ac015c22900570c14015c45100570824015c42d00570a34015c2230057026c015c16100571494015cac100571724015c02b008b2b74022c2f3008b129c022c4d3008b04dc022c0b3008b2b34022c09d008b001c022cac3008b0214022c789008b0a4c022cacb008b0a84022cacb008b06f4022c28d008b0b54022c187008b200c022c5a7008b160c022c173008b0a14022c745008b191c022c4e10089021619680858bda02162ea8085959a021656a8085851a02162e480858dca021638b8085835a021617480858f3602161f08085810a02be56b80af81c21e8204ec28d013b1d9c04ec30f013b1c5c04ec26d0c6500ae000802b905a00ae415802b860a00ae146802b813a00ae01580af958602be00380af861e0b52015cadd00570cb4015c02b015f0004057c777015f06fc057cacb015f20b4057c09d015f1144057c229015f088c057c28d015f026c057c525015f2b04057c5c9015f)) (q (ReplayFast.packedGroup 6 0x2363cf808d938602362d9808d92260236565808d95be0236045808d8a5a0236228808d81ba0236154808d840a0236284808d80ee023628a898880ef028c03bc0a700ed0006566800180820006042800195860006022800180f20006564800188a2000656380018dc600065608001811a00063cf80018002045e4e181178b66045e489811781ba045e08b8187909e061e14f818795ae061e09581878112061e1a7818783be061e24e81878ac20d1a08bc161022f1f7c546408d958e0236566808d80820236022808d9592023604681178f4a045e3868117822e061e5658187852e061e3bd818786c2061e1928780822f010408bc085022f2b0c08bcac7022f2b2408bc3a3022f2b5c08bc26d022f045c0c3c17d030f1b8c0c3cac1030f15d40c3c1f3030f24b40c3c749030f0b9c0c3c637030f1d1411f408d80820236042808d82fa0236564808d958e0236371808d95820236566808d8b660236489808d8ff20236095808d959602360f08ade80832b34020cabd008329dc020cac900830404020ca6300832b7c020cabb00831144020c07900832b1c020c18700830dec020cac300831b8c020cac100831b94020c0c9008314b4020c1a100831294020c5090083141c020c207008306b4020c0b700830104046c07d011b0644046cacb011b110c046c1bd011b2b84046c647011b012c046c575011b0434046c17d011b033404641a19592068653181a195be068656381a1808a068601181a19596068616981a18ff206863bd81a19592068613b81a1959606861ca81a186c2068634a81a18e1a103a0c3c079030f2b240c3c2a9030f14240c3cacd030f008c0c3cacb030f0b4c0c3c1870c1500665618019842e006600380198032068618781a182f60dda080cac9020304040d0c6dd158d040611481018342040656a8101820207f61d281fd95ae07f614f81fd85ae07f63ab81fd83e207f656481fd808a07f611481fd878607f60be81fd958e07f643b81fd83fa0bf63a382fd8af60bf21d2c101074b01141d2c229074b0e8c1e141018342040656a810184520406022810180f204065648101957a040655d810195be04063c481018ece040612a810188a204060668101839204065618101958204061d281018d2a04061d481018116040616b81018802040656b8101824604060ef8101869e04062168101883e0406039810187e204062b0810189d604060af81018202171a1d4c75707531f4c56643a5957a0e9656483a584aa0e963b383a583920e9656083a595be0e9653b83a584520e960be83a587460e9610483a5898e0e9656b83a583e20e9656383a590ee0e960f083a5848a21f20d0c07903430e940d0cabb03410e9611483a5808a0e961e183a582fa0e9613683a588560e963b483a58a0e1e5a1d1c17d074709b4399429195860a46321829193120a462538134841f1b942034079841e01e61d08079844a01e6566807995be01e6148807980f20e8e16383a3853a0e8e07b83a394c60e8e1f483a3872a0e8e24883a385462b2a148c22305230894148cac905230214148c1d50523001c148ca7705231a54148c30f05231f543c04079959a01e656f8079841e01e61d0807980f20a465318291817a0a46565829189720a46011829189fe232205ecacd017b088c05ec225017b1fe405ec3950d2901e61118079844a01e61e18079867201e61668079852201e60e78079922601e6263807987d201e6565807980f202f624880bd8b8e02f6253898880f32b2c03cc0bd00f1083e427820f9592083e111820f844a083e10783a395860e8e10b83a3800e0e8e34a83a3861e0e8e3c083a38faa2b32107cadf041f141c107c501041f088c107c225041f083c1d1c1d507471a541d1c3a515990e565648395959a0e56305839582fe0b4a0a9c48302a5082e10583ea841f141c107c501041f0894107c20f072b0a741cac3d9072b14c41cac4830f2d083e563820f9592083e1d0820f95be083e1d1820f95ae083e283820f844a083e1d4820f94c6083e011820f8f2e083e565820f885a083e212820f8856083e248820f95aa083e1078395848a0e561ca819087532b7c1d4c507075314041d4c223075308941d4c33907530e94566439595be0e562878395872a0ea62ef83a98a5a0ea656483a987460ea656b83a9844a0ea619883a995820ea60d483a987520eae21683ab88560eae28a83ab95aa0eae00483ab848a0eae39d83ab80462b2a1d4c2a307532b2c1d4c43315990e565648395872a0ea628083a9909e0ea611183a9844a0ea604583a986f60ea656183a987520eae53183ab86620eae56083ab959a0eae1d283ab83720eae34a83ab83c20eae56583ab85a60eae3bd83ab82fe11e21d4c223075308941d4c33907532b341d2c7f9074b031c1d2cacb074b120c4c443a184da0e8655e832e84831ee4120c4b9048321dc120439f94962a1a121c15b048504461ab8110865f0894197c22307850cb6059832d958e0cb604e832d938e06761c28ad681330d3c04c4177959e05de11483c282a32b1c0a8c08b02a302940a8c15102ef05dc0cecac1033b0b240cecac3033b15a40ce421d865e087610e832c8737149419642ed90720cb2164c2c90659055e0ab832c85830bb4196425184a20cb20d8c32f036103fe07f832c82c70cbc0b14239865e08e201bc32f006d) (q (ReplayFast.packedGroup 6 0x96042802594d600965638025866200965608025811a00960be802584da00960e78025872a00961f4802595960096012809385222b7a012c001004b29d4012c029004b2b34012cad7004b0234012c17d004b143c012c26d004b0fa4012c35b004b073c012c0b5004b29ac012c395004b2b2c012c085004b2b1c012c331004b2b04012c575004b046c012c3cf004b0aac012c021004b2b0c012c419004b01e4012c425004b0274012c647004b06f4012c205004b0094049c4c715bd00962ba8025958600962e180258e8a00960128636811b0114046c001011b29d4046c029011b1424046cacd011b2b1c046c331011b2b04046c021011b140c046c085011b2b0c046c419011b01e4046c79f011b270c046c5b3011b244c046c519011b031c046cadf011b0374046cacb011b137c046c3c5011b11bc046c425011b1454046c09d011b092c046c077011b191c046c07d040900a6014808d958202361988ac680532b1c014c029011b1294046c4250f2d010656180418c8e0432014c07900530004014c41900531724014ca7500530214014cac3005329ac014c04500532b24014c029008314b4020c269008306b4020c6d5008301d4020c07d00830224020cad700830f3c020c2ab008306f4020cacd00830644020cacb00830104046c79f011b0e44046c17d011b15d4046c1f3011b266c32340418b6601064898041832a010656f804180ee0a12014cac900530004014c78900530c04014c767005301e4014ca7500530214014cac300530114014c09300532b54014c041005300a4046cad7011b028c046c8dd011b0ce4046c875011b27ac046c9f5011b1474046c08d159500a60208029800200a653a8029810a00a65618029959200a63c4802980f200a620c80298b9200a6022802993ee00a601480ab82fa02ae0da80ab8f3e02ae08080ab959602ae47a80ab8fde02ae26f80ab8b4e02ae40180ab81ca02ae05980ab918e02ae05581178692052a014c001005327f4014c9ef00530104014c0790053024c014cad5005329d4014cac900531d9c014c78900530c04014c045005300a408bc79f022f023408bcacb020310cc566408d8b66023647a808d8f52023626f808d8c9e0bba014c04100530004014ca7500530214014cac300531d9c014c0cd005301e4014c419005329ac014c26d00530e54014cacb0053045c014c54d00530804014c087005318dc014c029011b00940ff404180f2010600080418126010656a8041959201063c4804186020106046804081271064049c8df012727dc0d2408d89fe023603c808d8002023620c808d8b92023653a808d808a02360be808c808313fc020c001008329d4020cac900831e24020c301008301e4020c41900831724020c04500830104046c79f011b2b34046c0c7011b244c046c17310010106000804180f2010620c80418b920106020808d87462b5a020c001008329d4020c08500832b0c020cac900831d9c020c17f00831e24020ca6b008327bc020c9fd00832b34020c78300830f84020c74700831e64020c81d06a100060008041811a01062838041894e01063b380418082024e0be809384da024e0e7809387d2024e12a8093819a024e56680938526024e5658093826a2b7a020c04500830104049c083158d0106080804180f2010604680418a0a010628480419592010600080418ece01060e48041958201062e4804184aa010662c80419586010613b80418d0e01063c48041894a010669b8041808a01067008041959a01066e480418682010614980418f06010656580419b460106020809395be024e24d80939116024e068809391ba024e56b80939d16024e25c80938e5e024e72e809395aa024e1a080938d7e024e18d809385ba024e7af8093957a024e77f80939b12024e1be80938e4e024e3688093897a024e25980939e82024e56480938546024e56380939a0a024e015809388b2024e68780939a3e024e22f80939a56024e0fb80938472024e12280939b32024e6ca80938da6024e44b80938d96024e363809382b6024e0f380938db2024e36b80938e16024e1eb80938162024e1b180938f5a024e05480938126068617181a19ca606861b681a18dfe068674281a18d8a068632b81a1880606860fa81a1857a068674081a187e6068612e81a1907a068636f818790c20a1a046c08d1599045e0be81178582045e0f9811788a21442051c0790147158c46e408d80020236149808d959602360118ade80832b2c020cadf008312e4020c79f00831f74020c7d700832a34020c29f00832b5c020c12b0083070c0334001959a00060008041811a0106104804185a6010656f804180f2010608080418a5a01060008041811601060c38041811a01061368041841201060be8041959a010602080a39596028e0d080a38146045e08b87808343262456f41878a12061e28281fe81470ad4051c4b901472b34051c00101470234051c24f01470104051cac901470214051cac3014709b4051ca8d01471944051c9b301470824051c17d0147131c051c0450147028c0c3c7a5030f14b40c3c101030f01e40c3cac7030f1b8c0c3c777030f2b040c3c5c3030f11440c3c09d030f012c07941179592045e04281179586045e2638117862e2b2a051c4f915190236000808d959a0236020808d82020236022808d80f2) (ReplayFast.packedGroup 6 0x30668280c188b2030669680c19b12030656480c183b6030619080c19a6e030641e80c0824b2b24092cad5024b2b5c092c1d5024b001c092c579024b1124092c329024b2b34076c12501db03b431e4169957a0436563810d810a0436561810d959204360b4810d95960436031810d80d60436030810d80da0436323810d86620436560810d809604362ba810d821a065e0cb81a5819a069656e81a58f0206960e28acc83432b040d0c0890065067616d8ac6830713a40c1c31b030733e40c1cd0f030734b40c1c36b0307064c0c1c3690307366c0c1cd9503071b340c1c155030736440c1c6c903070e340c1c3d7030739540c1ce6d03070be40c1c183033b1b0c0cec0b1033b275c121419b8c022b1a0c1c4e903070c6c0c1ccf90307064c0c1cd0f030734b40c1c1e903070da43c54171819a05c60878171804e15320b4cac702d302140b4cac302d305a40b8cacd02e31fe40b8c19702e315340f7404f897a013e77f804f9586013e074804f98b2013e01f804f809a013e56a804f80c6013e030804f80d6013e02781718b2205c66d0817186ea05c62bf81718d8605c619b8171825205c6369817186da05c673a8171856205c6157884882d32b0c0b4c04b02d32b040b4c365159902ae1d380ab82e202aa072cac901cb0004072c2d301cb028c192407186fa01c635d807186d201c66ca80718d9a01c61c7807182aa01c66c880718d92099201fcadd007f2aec01fcadf007f2b2401fc04d007f2b5401fc06d007f018c01fc061007f01ac01fc085007f2b0c01fc071007f039401fc647007f2b1c01fc529007f00fc0b4c77702d32b040b4c83b02d3012c0b4c13501ff033402040e580e20396565803f958e00fe01f8acc80e30004038c08500e32b0c038cac900e305f4038c0ff00e30394038cacb00e301c40b4c2ed04e503fe02680ff95aa03fe2ba820c81b3242454140c1845222fa052c0e701b10136564804d809a014656e805180a20296215856c80a32b0c028cadd00a32b7c028c4b900a32b2c028c1811599013656e804d809a014656b8051959201460608051800e01460ea8051830601465608051885601465648051818201460cd805186ae01460ea8051800e014602880a58e5e02963cb80a58516029629680a581fe0296052816983c605a656f81698a3e05a64c28169820e05a601a816982d20676007848a83372af404240c180a20306060819b84ce066e2a6819b9596066e066819b85a62b320cac0011edd06467798191877e3bc20bfc4bd15bd03a661e80e981d230fa085cc5902173a2c085cad702170d64085c34503610306060810b958e042e0be810b8316042e085816b80022b72085cabb02172b74085cadf021710ac085c72f02170a8c085c10b02d708940b5c69502d7244c566410b8976042e215810b9592042e1ab810b809a042e56b810b853e042e484810b9506042e565810b8aca042e566810b8f12042e372815c818305f4060c2cd0183062c060cadd01832b1c060c0830183026c46f404d95920136563804d81820136028804d809a042e561810b9582042e00383fc81830304085c34d0217114c085cac702172b7c085c39b02172b04085c2df02170224085cadd021725dc085c42b0217188c085c033021700e418a40c19576030656e80c1958e0306060810a826b2b2c09acac9026b12e44dd40c18eee030604280c19586030643a80c08217114c085c8df02170b34085c3a102d5030656380c18182042e1c9813481832b0c060c05101832b1c060c54d0183042c060c0c10269042e561810b80a2042e129810b81b2042a0b5c16b02ff02140bfcac302ff014417d416b826a05ae229816b86ae05ae55e816b957605ae56e816b95be05ae48f816b92ee05ae198816b958205ae026816b8c4608d209ac13502d705ac0bfcabd0ed105ae09a816b8fda05ae136816b865e05ae353816b88a605ae56e816b849a05ae397816b8a3e2b7a09ac17d026b114c09ac357026b0cc409acac1026b0b7c09ac089026b0cd409ac16b026b0b3409ac343026b098409ac603026b174c09ac65b026b066c09ac427026b04d4142416b958205ae229816b86ae05ae044816b85be05ae19a816b95ba05ae560816b811205ae026816b85be05ae229816b86ae05ae215816b862a05ae17f816b807205ae019816b891a05ae0cd816b957625da09ac48d07bd045e0f3806e814f029c0b54101912e2b2a06fcda301bf1ee46d040dd8d7602ba055c461015502ee21e80bb817622da063c34f057d02d604280b5958602d643a854c815725d422b404f8216013e027841a81470aec1cf409381d6024e3a280938b26024e1d6823080f311bc03c407b885601ee56a807b81be01ee072807b805201ee03d809380fa067203cc1af043500a606f802981ca00a6215802995aa00a61968646804b14542914001808a0006000802594ea00960128029940200a60bb802987462b5a012c029004b2b34012c503004b0004012ca75004b0214012cac3004b1064012c045004b01e4012c02501270e8c049c3c301271e7c049c9c301272894049c5b30127244c049c0c701272b7c049c0dd0127048c046c46f011b11b4046cacb011b1094046c515011b2b1c046c24b011b01dc046c331011b0394046c0df011b2b04046c623138d009601480258a1e0096000802594ea))))) (q (q (q (ReplayFast.packedGroup 6 0xe60b480399dfe00e672e80398d8e00e61c6803987ae00e63d68039900e00e601c804f98b2013e061804f830600f641e818680732b2401cc181159900c656b8031917e00c636e803185ae07c2007cac1001f2b7c007c643001f0334007c00d001f2b24007c00b001f05a4007c781001f003c018c3eb00631244018c2a300632b2c018c77b1599003e066800f8f02003e56b800f8016003e112800f82fa003e0dc800f8652003e3ea8acc801b2b04006c04b001b002c006c225001b2b74006cadf001b2b1c006c169001b2b24006c04d001b2b54006c34f001b11ec006c089001b003c006ce8d001b0914006c039001b07b4006c031001b0294006c643001b003401ec3f1007b0c9c0d0403995be00e656e8039807e00e6026803995aa00e6036803980c600e6030803980d600e62968039835200e6311803984aa00e63b3803990ee00e60f18039819a00e628a8039808200e6004887c80632b04018c04b006307b4018c03100730294006400f9582003e044800f95be003e56e800f869e003e0b4800f88f6003e025800f8016003e112800f9592003e007803983da00e60528039801a00e60d08039806a00e61758039819a00e632180398b2600e63c08039882600e61bf8039896e00e61808039853a00e601e803988e600e62d381a6801b003401cc039009f0dfc140400f807e003e1a7800f8016003e682800f80da003e034800f80d6003e030800f8022003e1b7800f8636003e22c800f9582003e025800f8446003e700800f844a003e56e800f81d2003e56f800f897a003e7af800f9ede003e09d800f958e003e0b4800f9dfe003e6c4800f86fa003e026800f9cba003e56a800f80c6003e296800f8356003e0d4800f8c46003e050800f83d6003e12a800f8ece003e3c4800f90ee003e0f1800f9a3a003e69b800f98b2003e066800f81be003e28a800f9a56003e251800f86e6003e09f800f8082003e18f800f9b32003e6ca800f85ba003e01b800f9596003e365800f9a1e003e1c6800f8336003e1c7811680172b7c005cadd00172b1c005c169001700fc005c00b001f213c007c29f001f2b5c007c331001f114c007c34f001f077c007cac1001f1274007c3f1001f012c007c623001f01cc007c643001f003c018400b958e002e1cd800b95ba002e074800b95be002e25e800b9ebe002e7b7800b807e002e09d800b958e002e0b4800b9dfe002e6c4800b80da002e034800b80c2002e035800b9582002e008800b8096002e005804f88a6013e1a7804f83be013e24e804f8916013e311804f825e013e0fd804f801e013e018804f819a013e321804f8826013e0c5804f820e013e700804f98b2013e18e804f8232013e69b804f9b920472005c06d001701a4005c06b00170184005c01100172b5c005ce8b00170494005cd8900173414005c06d001701a4005c06b00170184005c01100170dbc005c31b00171164005cac900172b1c005c04d00172b54005c245001700fc005cadd00171094005c8930017128c005cd99001734ac005cac10017012c005cadf001712f4005cf5f00173dbc005c13b001705a4005ceff00170df4005ce5d0017018c005cacd00173724005c34100171b6c005c03b00170b74005cd0f001707dc005cd9500171b34005c6d90017002c027c04f015f3804057c3d7015f1eb4057c0af0183066c060c1e701830304073cda101cf0604073c1ef008102be56480af958e02be02680af95aa02be12280af807e02be56e80af884a02be44980af80da02be03480af80d602be03080af802202be1b780af863602be56080af809602be7b780af9ebe02be24d80af8e1e02be56f80af897a02be0b480af9dfe02be6c480af80c602be56580af9b4602be08d80af828602be0bc80af9a6e02be2b580af81fe0c42027cacd009f2b74027cadf009f2b24027c06d009f018c027c061009f01ac027c18b009f013c057cacb015f191c057c4b9015f0a84057c10f01f5013e086804f905e013e6c4804f80da013e034804f80d6013e030804f8022013e1b7804f8636013e22c804f8946013e6cc804f86fa013e6e4804f8db6013e695804f959a013e1a0804f8076013e16e804f9a1e013e0fb804f9b2a013e366804f8db2013e005804f9a4e013e563804f82d2013e564804f809a013e72e804f95aa013e0cd804f83ce013e057804f9b22013e364804f8dae013e159804f8f5a013e02780e7800e039e2bc80e78892039e0768328809f062c027cac1009f012c027c06d009f01a4027c06b009f0184027c011009f3dbc027cf5f009f126c027c70f009f2b7c027cd89009f15d4027c0e7009d04965648125958e0496026812595aa049656b8125848a049674581259a0a04961b781258636049622c812581d204967b781259ebe049624d81258e1e049656f8125897a049601f8125827604960b481259dfe04966c4812586fa049672e81258546049656581259b4204960cd812599f2049668781259a5a04961b581259b3204963658125871e0496092817198b205c60c98171827e05c61b4817183ce05c66ca81718d8e05c61c68171801605c656681719b9205c605781718dae05c66c88171856605c636181718f5a05c63698171856205c60cb81719c0205c60c5817182e20b4a0cbc0a9032f0be40cbce5d032f2b540cbc0c1032f056c0cbc1b70121) (ReplayFast.packedGroup 6 0x894039c1d500e70764566406b80d201ae567806b959201ae1d0806b80c601ae55d806b85da01ae10f806b844e01ae7af806b95be01ae563806b80c201ae005806b844a01ae216806b892201ae215806b87d201ae1f5806b879201ae1e2806b862601ae059806b80d601ce0118073817e01ce04380738e8a01ce0ea8073800e01ce34a80738f0201ce3da813480d72b3c035cd8900d73474035cd0500d72b24035c22500d72b54035c30b00d7087c035c22700d70044035c36f00d70c6c035c45900d7128c035cd9900d734ac035ce5d00d70654035c13b00d7126c035c70f00d70e84035cadf00d712f4035ceff00d70df4035ce0100d72b2c035cda100d71804035c6cb00d733e4035c38f00d7343c035c6d100d7349c035c36900d73654035c6c700d70e34035c3d700d71eb4035c06b00e72b5c039ce8b00e701cc050c2450143001c050c03101433164050cd37014301b4050c18d01430c94050c85d030501ce56a8073959e01ce56b80739d1601ce72e80739c0201ce6c480739a0a01ce1b78073863601ce22c8073894601ce6cc807386fa01ce3658073871e01ce36880739a5601ce300807399f201ce68780739a4e01ce1b480739b2a01ce3638073871a01ce1eb80738f5a01ce0ca8073827601ce24d80738e1e01ce56f8073897a01ce77f8073959201ce04b8073806201ce69b807380da01ce0c6800e80db0dbc036c31b00db33e4036cd0f00db3804036c9db00db1f84036c03b00db079c4ec406b959201ae112806b95aa01ae185806b958201ae03a806b9a0a01ae25e806b9dfe01ae0d9806b92da01ae009806b80d601b669b806d83d601b636e806d89d600d2035ce0100d73684035cacb00d718040074069958e01a61cd8069819a01a6567806985da01a61128069958201a6034806b842e01ae34a806b861e01ae3c0806b8faa2b32034cacf00d32b7c034c3a100d30184034c0c500d3033c034c59300d3190c034c91700d312dc034c48500d31244034c53700d30a8c034c65100d302f4565406395be018e5678063810a018e5618063844a018e56480638672018e1638063859a018e56380638742018e000806380c2018e17680638736018e560806384e6018e16180638416018e1e080638c86018e031806980d201ae565806b897201ae043806b931201ae1f2806b817e01ae24283e880d31fe456640639586018e1128063885a018e241806387ca018e25c80639596018e2c880638646018e10788f680c32b74030c06100c704b4031c13100c7018c034c3f100d32b3c034c1cf00d30804034c22500d30a74034c69500d31214034cacd00d3244c297406180c201a61de8ade80c32b3c030cadd00c32b1c030c22500c30cc4030c06100d305f4034c69500d314645664061959e0186030806980d201ae55d806b9ede01ae7af806b827601ae10f806b844e01ae1ba806b8d7e01ae18d806b9a0a01ae22c806b958e01ae564806b9b1201ae031806b9dfe01ae0c8806b9c0201ae112806b87d601ae209806b87de01ae105806b85da01ae4c2806b890a01ae1a4806b95ae01ae745806b825201ae07b806b95aa01ae72e806b82da01ae73a806b83aa01ae122806b959601ae6d0806b98b201ae300806b806201ae67c806b9a6e01ae687806b88be01ae696806b9b3201ae038806b83ce01ae01d806b81a201ae06b801080d32b3c034c22500d30ce4034cadd00d31464566406387422b3a030c16b159d013e567804f9592013e36e804f82ee013e0be804f8452013e025804f809e018608488cc809f2b041cd404d959e013613683c28097012c026cacb009b10b4026c2a315bd012e388804b88422b32020c601020100fe15d803f82f60bca01cc2bb0491003e72e800f9b12003e1be800f9b92003e393800f8da2003e566800f8682003e35f800f8636003e247800f88be003e6cc800f8d96003e36c800f87ae003e3d6800f99f2003e01d800f82c6003e696800f83ee003e6ca800f8d8e003e36b800f8162003e054800f85f2003e72b800f83ce003e564800f81ba003e6c8800f8d86003e369800f82b6003e729800f82ca003e0db800f8d8a003e144800f86da003e372800f86c6003e172800f98b20cea005c16b00172b1c005c04d00172b54005c00b001f2b34006cac9001b2b0c006c007001b085c006c14f001b0cac1bb400b958e002e1cd800b80160036111800d844a0036560800d80960036007800d801a00e656e803995be00e6564803980da00e6031803980c200e60358039959600e63238039897200e60208039831e00e608a803982061a52006c00f001b2b04006c04b001b002c006c223001b0894006cadf001b2b1c006c04d001b2b54006c06d001b018c006c061001b01ac006c00d0073368401cc64700730a8c01cc0410073063c01cc42d007315e401cc34b00731a5401cc7b10e39003601f800d80160036111800d9c0200366c4800d9a0a0036036800d80d20036035800d80c20036008800d86de003618d800d88b20036026800d95aa0036564800d958e0036112800d801a00e656b8039848a00e614f8039806200e669b803988be00e66cc803986fa00e60cd803999f200e668780399a5a00e61b980399b2a00e63668039871e00e636880399d1600e607480399ede00e67af8039893600e6387803995be00e625e80398276)) (q (ReplayFast.packedGroup 6 0x1f943c04065826e097a031c26900ad0136563804d85320136561804d809a018e0c580639592018e36e806380c601961c3806595ae019603380659596019603280698e8201a614d8069845e01a61688069829201a62588069883201a61a78069893201a605c8069885a13aa033cac700cf2b24033c6dd00cf10cc5664065958e019614c80659586019656e8065809a01960c58065870e019656b80658456031a027c2ed04e50136567804d84520136026804f82ee013e0be804f9592013e128804f9586013e1c3804f95ae013e116804f958e013e027806589d60bea031c223002d01864a88ac2807b0ffc01ec11f007b25bc565403586120b82016c2f515a9006e16b816e802f002456e40158f0200563ea8328801f2b74004cacf00130894004c00f001305f4004c6950013002400ac7f9159900261128009959e00265648009801e002614e800980c6002655d80099a0a00260ca80099ebe002609d8009893600263878009843e002611380098742002656f8009897a002656380099dfe0026000800980c2002600580099596002625c8009802e0026216800988560026241800995aa00262978009861600261e48009878a002618980099582002600880098166002603a800986de002668e80098636002600a80098012006e066801b800e006e561801b98b2006e00d802d806a00b669b802d83d600b636e802d8af600b6033802d81ea00b201ace5d006b380401acd89006b0dbc01ac31b006b116401ac4a3006b366401ac37d006b368c01ac6cb006b0e3c01ac6d1006b34ac01acacb006b222c01ac13f006b0b7401acd0f006b349c01ac369006b365401ac6c7006b0e3401ac3d7006b1eb401acad5006b2b3c01acac9006b002c01ac1e9006b08e401ac0b1006b02a401ac2f9006b07e401ac1b1006b0e2401acdcb006b056c01ac11b006b0cf401ac1b7006b0a7c018c2450063050c143401b86822b3200ac4b909b100265648009885a00260ce8009812e002605980099a3a0026215800995aa002618580099582002603a8009884a00265658009897200266d180099a0a002625e80099b12002670080098ece002618880098f02002629680099a6e00264018009909a00266e480098e3a00260bc800991f600262bc80098012005656180158a2a00563218015802a00d200bcadf002f006c565400f959e003e10f800f844e003e56f800f958e003e564800f8742003e005800f85da003e034800f801e005e5618017800e005e1bd80178116005e00b8031959600c625c8031806200f656a803d885600f64c2803d8ed200f626e803d862600f6145803d87fa00f605f803d8a5a00f6560803d90f600f600985c680632b3c018cac70063003c018c00d1599006e25c856c802f003c00bcac3002f089400bc09f1599003e567800f9592003e1d0800f80c6003e55d800f85da003e682800f832a003e7af800f8276003e24d800f8e1e003e10f800f844e003e56f800f897a003e563800f9dfe003e000800f80c2003e005800f844a003e035800f8546003e565800f9b42003e00b800f80ca003e05b800f8792003e03f800f87d6003e4c2800f95ae003e242800f95aa003e122800f8736003e018800f9a6e003e007801b89ba006e25d801b95aa006e564801b848a006e567801b8742006e56f801b8792006e565801b803600f6105803d8ca202f200dcacb00372b2400dc0f700372b3400dc15d0729003e56f800f817e003e077800f8346003e1db800f8772003e06a800f895e003e19f800f8282003e007801b8502006e25b801b8a6e03c2007c601001f3804007c01b001d005e567801780c6005e55d801795be005e1d08017966e005e0358017802e00f6034803d843e00f6113803d958e00f6030803d801600f6570803d807a01c61ab8071822201c63b48071923e01c6250807189ba01c605f8071866201c61408071958201c6009807180ea01c6311887a807b2b3c01ec063007b2aec01ecd05007b2b1c01ecadf007b01ac01ec2a3007b2b2c01ec601007b0de401ecda1007b2b2401ec3a1007b2cdc01ec017007b0bb401ec195007b3d7c01ec13b007b126c01ec70f007b087c01ec227007b12f401eceff007b362401ec37d007b018401ece01007b089401ecad5007b397401ec073007b316401ec05d007b0c6c01eccf9007b343c01ecd2d007b0dac01ecd99007b1b2c01ec38f007b1b4401ec071007b0d3c01ecad7007b3a2c01ec39b007b091401ec011007b00c401ecd37007b0dcc01ecd95007b1b1c01ec38d007b0f5c01ec7ad007b01b401ec18d007b060c01ec0c3007b201c01e4071959e01c66c4807180c601c655d80719a0a01c6563807195be01c60358071854601c656580718c0201c61bc807180e601c602e8071863601c667c80719a1e01c6696807186d601c66cc807198b201c672e8071843e01c61d08071966e01c600b8071844e01c6005807195c201c66d0807180d201c60ca80719ebe01c609d8071897a01c677f8071800201c603080719c0201c61f4807187d601c648f8071894201c60a98071817e01c6198807181de01c61b88071850201c65608071802201c607e807180ea01c63118071802601c6017807183ca01c61938071863201c6746807180e2021e69b808791da2b32039cacf00e72b7c039c06b00e70a8c039cacb00e7) (q (ReplayFast.packedGroup 6 0x1c03bcac300ef088c03bc02b15bd01be00d806f800601be566806f843201be10a806f844201be182806f86aa01be0be806f844601be168814c8083001c0a74003804a000e5648003959a000e0bd800380c2000e56180039496000e10c80038442000e1828003842a000e4138003905a000e41780038316000e23c80039146000e0a18003800601060dd80418f3601064fe826a80372b2400dc01b0083276c020c6bf00830c6c020cacf008301dc020c06100833164020cac30083222c020c0d100830b74020c08f0083117c020c069008334b4020ce0100833a2c020c7e100830854020c17f00830864020c04700832af4020cadf00832b74020cd8900833bfc020c4b900830df4020c72f008315cc020cad500833974020c39700832b1c020cd0500830da4020c2450083366c020cd9500830104037c89300df1b34037c03700df079c037c38f00df0e34037c06f00f72b3403dcda300f71fe403dca4b070101860ea806080ef05ec5664075958e01d6682823880d33414687404b958e012e36e804b8452012a00dc2190037088400dc305003734dc00dc2d700372b2400dc01b00d308a4034c37b00d32b0c034c07500d30584034c2f300d305f4034c0cd00d32b1c034c6dd00d31534034c41d00d301a4275407584c601d603a8077843201de1108077860a01de5008a8280eb000456e401b9a6e006e566801b959e006e03a801b8432006e110801b842a006e00d807782fa09e203ac21900eb088403ac30500eb0a3403acacd00eb28041244073847a01ce11d84c480e30854038c21300e32b24038c3250f0101ae3838a8280971c8c025c04b0af501a6025872280cb1f1c05540639596018e3bd8063846e08ca030c0070651017e567805f8b62017e59a88ae809f2b24027c6dd009f1d9c027c2990f4d0136561804d812601360c58574804b00945664047804a2b32019c6e900671eb4019c5431ca900960518025959200960128033959e00ce56e80338066011e023804d958601361c1804d800e0136565804d8f020136026804f853e013e16a804f809e017e2d88ade809f2b5c027cac7009f2b0c027c007009f05f4027c06102090136012804d959e0136023804d958601361c1804d95960136564804d800e0136019804d950e01363a0804d828e019a023c033008f0094023cacf008f2b1c023cac9008f062c023c2d1008f2344023c047009b1e04026c277009b0134027ca87009f2a04027c741009f2b2c027c06308650136012804d85922b3a023c025008f2b3c023c033008f062c023c2d1008f2b24023c77b008f2b2c3a04033804a00ce1118ace80572b3c015c18b0b61009656e8025805600965648025804a00ce56580338ef600ce149803385a600ce3fc803381ca00ce0eb803384b600ce540803384e600ce563803384d2101a012c085004b2b0c012c02b004b09b4012c17d004b0094019cac700670cc4019cac1006715d4019c0eb0067036c019c8550e610096042802580560096136802582fa00960058025809a009656b8025853e00961088025828a00964048025858600965408025958e009620c8025801e009646f802595aa009656b80259586009656480258662009608d8025870a009614380258aea00961558024801f088c00740259582009656f8025897200964d98025883200960128033804200ce0d5803395f600ce0d48033891a00ce101803389ee00ce0e88033838203ca012cac1004b2b7c012c4b9004b26cc012c419004b0094019c49f00670f94019c09d00670ad407940258832009606480259582009622e802588de00960148025921200964c4802586b60096570802580ea00961028025838e00960238025804a00ce0b38033805e00ce5798032805301ec014c029009f1204056402b810a00ae561802b959200ae005802b809a00ae197802b95ba00ae563802b866200ae560802b809e00ae015805f95ae017e14f805f8422017e481805f8586017e540805f95be017e033805f8832017e3ee805f8972017e151805f8192017e066805f91be017e1f2805f9366017e56a805f88de017e311805f865a017e0a5805f95c2017e029854c809f2b1c027cac9009f2b74027c085009f2b0c027cacb009f270c027c433009f1dec027c7f9009f0394027c18b009f1b94027c25b009f013c203402b958e00ae198802b958200ae56e802b865e00ae02f802b813600ae1a7802b893a00ae01580658c462b7a015c04d0057026c015c32f00570d3c015c49d00570224015c8bd0057077c015c123005726f4015c02b00cb231c032c17300cb029c032c06500d30d4c3cf4065810a01965618065860601960518065831601961648065858a01962ba80658586019656f806580ee019606d8065848e01961e980658ff201960d9806587960196089812080bf021402fcac300bf2b7402fcac900bf2b1c02fc33100bf2b0402fc11b00bf028c02fc19f00bf220c02fc26100bf1ddc02fc18b00bf15d402fcadf00bf03ac02fc0db00bf215402fc06500bf107402fc05500bf13ac02fc8f700bf2b5402fc6e500bf219c02fc30700bf09c402fc69b00bf017c034c34f00d31d8c034c78100d3138c034c9210649019656380658eee01961308065810a0196561806595ba019619880659582019605a80658b820196066806580ca0a9a033c30f00cf) (ReplayFast.packedGroup 6 0xcc014c0a900530be4014c02900631144018c0950063114c018c48900633bfc018cad7006306dc018c157006100a60058029862600a61e28029958e00a61cd8029958200a65648029885a00a60208029865a00a61a780298a5a00a613e8029893a00a63d48688803f34dc00fcadf003f005c00fc047003f2af400fceff003f065400fc01b003f2aec00fc157003f362400fc37d003f2b1c00fc39b003f2b0400fcac9003f12e400fc72f003f2b5400fc00b003f341400fc573003f009400fc009003f380400fc443003f0a8c00fc4bd003f032c00fc3bd003f0f2400fc3c5003f190c00fc029003f0f9400fc651003f2a0c00fc419003f127400fc34f003f0d6c00fcad7003f27bc00fc9fd003f04cc00fc893003f0de400fc043003f34ac00fcd99003f0dcc00fcd95003f1b3400fc38f003f1b4400fc041003f06f400fc5c9003f372400fc021003f1b6400fc205003f2b3400fc3d7003f022c00fc341003f00cc00fc03f003f0ae400fc10b003f007c1af4041878a01061e48041862600e60598039865a00e601085c880532b1c014c6230051009656f8025802e009656380258736009656080259592009600280258016009625c80258e5e009656a8025854600960c58025837e00961508025804a00e61648039957600e655e8039905a00e64178039819600e61e48039878a00e63218039864600e629680398dba00e63728039807201061f2802988de00a623e8029813a00a6014804195c20106029811480730a8401ccac7007310b401cc4b9007315cc01cc4430073194401cc51b00732a0c01cc4190073027401cc49d00730d6c01cc313007306f401cc2050073086c01cc1510073213401cc7a90e39005e56780178316017a002c223002d000e001800595ae00165648005800a00e656e8039800200e65678039958e00e61748039959200e601c804195860106003876680732b7401cc0050073000401ccacf00730a34409400f83f6003e00e81b0800b2b34002cadd000b011c002c003000b2b5c002c005001f05f4007c9a1001f003c01cc1d50073085c01ccadf007306cc01ccac70073036c01cc33112c1003e002800f82fa003e02f8ade800b0aec002cac9000b0014007cacf001f0104007c05f15bd00165648005829e0016003800595860016445800598b200160bd8005857600161998005949600167b78005800a003e69b800f8006003e56b800f82fe003e4ed800f957a003e55d800f8036003e6c4800f95be003e77f800f958e003e682800f8972003e011800f8546003e229800f869e003e0078039895200e624e803982be00e60fd8039803a00e66e480398c1600e60468039836200e61508e00800b2b34002c005007305f401cc04b0073056401cc7550071012e025804d82d62b3a025cacd00970014025c17d00972b24025c04b009b001c0a7404b800a012e0c58ac2800b2b34002cac9000b0014025c0070097012c026cacf009b07540a7404b80de012e566804b8006012e56b804b8e66012e15d804b949601aa002c2bb000b2b0c002c06f000b2b34002cac9000b000c002cad7000b0014025c04d00972b04025c2b900970164025c04b00ef15d403bcacf00ef1d1403bc39d00ef2b0c03bc00300ef2b5c03bc34f09c501be566806f859601be0378077949601de0358077959e01de114807784da01de55e83c280df2b24037cacd00df0b2c037c04d00df2b04037c17b00df01bc03bcac300ef000c03bcad700ef001403bcadd00ef024c2ba404d8392013202cc8fb00b3016456a406f800e01be137830e809b09ec026c17b05e5006e55d829480070134001c00300372b3c00dc01b00df034c037cf6f05290136001804d959e01360008adc80072b24001c003009b2b34026c28d009b0114026c219009b0884026c305009b0104026c223059d010610a8041843201060be8041831601da001c2230007000c020cac900832b34020cadf008316c4020c2a1008305f4020c041011d00fe1bd8ac88037006c01fc03f009b2b3c026c00115b900fe026803f85422b7a00dcacd003701ec00dcac90037006c01fc8b1007f22ac01fc8b5007f086401fc221007f001401fc215007f05bc01fc03f00df01bc04bc17d012f001c04bcac1012f026c04bc34f012f112c04bc42d012d01ee4518acc809b006c026c07b009b013404fc08f013f026c04fc8a31599026e45a809b8432026e110809b842a026e04d809f82fa027e0b78acc8137005c04dcac9013727dc04dc41901370d3c04dc499013710b404dc8b1013722ac04dc0050137025c04dcac1013701bc56640979586025e15c80978aea025e4428097883a025e579809781b6025e3af80978176025e4cc8046811f000c047cac3011f062c042404d809a023e56e808f80022b3a026c07b009b006c026c005009b2b74026cac9009b0134047cac1011f01bc566407b959201ee10c807b844201ee182807b800e01ee566807b82f601ee03d808f80c2023e0be8085959e021629f82d880372b7c00dcadd0037006c042c085011f0a84047c001159d021e0648087813a2b82042c085010f088c00b40858036021656e808581c202160008ace80f7085403dc21906a901be10c806f844201be182806f82f601ba03bcac300ef001c1aa406f851e01be0e482f280372b2400dc01b00df000c037c06f00ef)))) (q (q (ReplayFast.packedGroup 6 0x2e22f800b9b32002e365800b8d9e002e368800b8db2002e1eb800b8066002e00f800b98b2002e3bd800b8c02002e006800b95ae002e122800b9cba002e56f800b8192002e745800b82d6002e7b7800b8036002e7af800b8936002e387800b897a002e77f800b8ed6002e3ba800b903e002e005802188de00866828021855a008668f80219a3a0086048802183a6008609e802190c20086570802181c6008661e8182803f000400fcadd003f2b2400fcac7003f004400fc019003f002400fcacb003f003400fcad7003f20a400fc007003f112400fc579003f03b403040178002005e55e801795ba005e5b780179592005e56380178022005e002801791be005e56a80178032005e00480179b42005e56580178682005e35f80178636005e006801795ae005e12280179d16005e0b580179ede005e00d801795be005e25e80179dfe005e0078017905a005e70080178452005e69b80179b12005e24c8017893a005e6828017884a005e24580179126005e00e80178076076a006c001001b2dbc006cac7001b2af4006cadf001b2b74006c00f001b2b04006c229001b0014006c00b001b114c006c535001b048c006c34f001b0324006cad5001b1274006cacd001b003400bc46f002f188c00bc09d002f052c00bc02900fd004656680118002004640f80119592004600880178ef6005e169836680230004008c00500232dbc008c011002f114c00bcacb002f2b7400bc535002f2b5400bcac7002f00240064011853e2b5a007cac707350006023800180022b72004c88b00132b7c004c025001312e4004c02300130a8c004c4430013005c004ce0100130024007c573001f10b4007cac7001f3414007c00b001f0e6c007cac1001f007c007c17d001f05d4007c189001f00c4007c011001f14b4007c00f004300fc010c08300432b7c010c4b90043021c010c037004306f403c400f9a6e003e0be800f8736003e560800f9b12003e564800f832a003e005800f95be003e25e800f9ebe003e0da800f853a003e15a800f96de003e566800f9b92003e09d800f8682003e043800f8832003e228800f812a003e222800f88a6003e77f800f8a2a003e56b800f801e008614f802198b200865418021800e019a008c02500232b7c008c4b90023005c008c009002315cc008c02300230a8c008c42d0023007c008c031002334dc008c189002305d4008cd8900230df4008cf5f0023126c008c19500231c3c008cac900231cbc008ce5d00232b54008cac700230e6c008cd0500233804008c443002312f4008c88b0023000c008c28b00231d9c008cc5900230c94008c4e900232174008c31b00231164008c45f00233664008c02100231ddc008c13b002300e4008c2b500232b34008cdc900230d04008c29300231b6c008c0d10023368c008c6d100230b74008c06900231b2c008c7ab002334b4008c1f700230e5c008c6d900233654008c15500230f5c008c6c700233644008ce5500231b5c008c6c3002339b4008c0b100231b4c008c2f900233944008c15b00230774008ce4d00230124008ce8500233994008ceff00233a04008c09500230f9c008c3b300230194008c0c90023049c008c6df00230044020c12f008307ec09c403995be00e61518039897200e601c803f883200fe228803f88a600fe23e803f95ae00fe1f2803f853e00fe3288a8280732b7c01ccac70073005c01cc02100731ddc01cc02300731e2401cc025007312e401cc009007315cc01cc2a3007310b401cc01f007300c401cc39b00732b0401ccac90073002c01cc4430073032401cc0370073145401cc48d0073169c01cc09d007301e40a5403795be00de0af8037833200de1ee84a880432b7c010c01700431e24010c01f004305f4010cac900432b1c010c2a3004310b4010c4b9004315cc010c02500430024010c29d00431c84010c241004100c60be8031959200c6563803195be00c611480318dba00c614e80318e4200c63c480318f72008602d8021888a00860cc802188ba00861ee80218106127200fcadf003f005c00fcac7003f2b2400fc2a3003f10b400fc01f004308a4010c04f00431b74275401f804a007e004801f95be007e011801f958e007e1cd801f9582007e014801f9592007e25c801f8042007e00f8031825600c625380318e8a00c608780318f0200c618b8acc80530d6c014c07d0159008656f8021856a008615b8021802e008656380218736008656080219592008625c80218e5e008656a8021801600860128021801200861518021805200860188021806e0086136802181f20086064802195c200860598021865a00862e480218352008631180218132008201bc413006f0fac01bc349006f00e45704031812a00c624383ea80530094014ce0100532b7c014c01700533624014c37d00533724014cd3700533414014cacd00530d04014c6bf00530c6c014c4590053117c014cd9900531b6c014c6d100532b1c014c11b00530ad4014c2b700533d7c014c49b00530654014c70f00532b24014c4b900531cbc014cad500530e6c014c00b00530024014c2a3005312f4014c3c5005314ac014c31300530044014c0b3005300ec014cd1d00530b74014c069005308e4014cd2b005307dc014c6d300533654014c15b00531b34014c03700531b64014c6d700530f5c014c0b10053) (q (ReplayFast.packedGroup 5 0xc006c00d001f0ddc007cadd001f2b54007c399001f0d5c007c42b001f019c06c400b9592002e563800b959a002e0be800b8016003e561800f800e003e1c1800f8656003e565800f8006003e1bb800f95ba003e56a800f8972003e215856c8017002c007cacd001f06e4007c7f9001f2b2c007c00915b9000655d8000801b0114006c00b001b1a54006c39b001b2b04006cac9001b2b0c006c007001b0cac006c015001b0ddc016400b8022002e007800b8002002e5b7800b958e002e564800b800a002e0b5800b95ba002e56f800b801a002e56b800b8016005e2228017889a005e00b8019900e006600c801b803a006e245801b850a006e205801b8556006e56a801b848a006e143801b82862b3200cc00100332b2400ccb6f0033002c00cc44d0033003400ccad700332b7c00ccadd00332b1c00cc0050033006c00cc48b0033102c00ccad50033006400fc2451125006e0fd80198002006641680199c0200666c480198452006669b8019802e00665648019803e0066003801980ba006618d801984fe006622f80199b3200661be80198032006e6d0801b8d96006e1c7801b8da2006e695801b86e6006e6ca801b8d8e006e1c6801b87ae006e019801b958e006e300801b98b2006e13b801b801a006e745801b95ae006e0b5801b9ede006e00d8021957a008656f8021897a008677f80219a0a0086036802183d2008601e80218162008609f8021843a0086054802180ea00864eb830c803f005c00fc2d31599006600b8019800200665648019958e006656e8019905200660048019958600660038019851600663c080198e2e00663de8586802f003400bcad7002f2b2400bcadd002f2b2c00bc003002f002400bcac3002f018400bc0170033014456a40178002005e56480179586005e0038017958e005e414801786ee005e0e5818480172b34005cdc900170004005c00500172b74005cabd00172dbc005c8df00172b54005c01f00173164005cac900172b1c005c01100170064005c00900173684005cd89001708a4005cd3700170d04005c6bf00170c6c005cacb001709fc005c45f00173664005c6cb00171804005c00d00172b5c005c24500173a2c005c16b00173dbc005c01b00172b7c005c4bd00173bfc005c76b00171dd4005c82d00173804005c6d900170f5c005c00b002f127c00bc425002f341400bc8930559002e000800b957a002e5b7800b802e002e1ad800b905a002e700800b95ba002e564800b958e002e008800b800a002e46f800b95aa002e00c800b8012002e6d0800b9b12002e1be800b8452002e69b800b8682002e35f800b8636002e565800b84fe) (ReplayFast.packedGroup 4 0x5c002c01f000b15d4002c059000b009c002c055000b014c002c009000b12ec002c56d000b00b4002c257000b0014009c42d00270054009cac100271dbc009c73f00271d8c009cad700270d74009c089002701fc009c03500270fb4009c013005d00b61b0828280132b2c004c029001314f4004c2f100110076001801d959600761c1801d9586007600a801c80070084001c003005b0044016c033005b2b0c016c00b005b2b54016c02d006f05f400e4033802a0072018cac7066100b61bb8ac8801300245644005800a2b22015c38b159100a63bd8ac8804b1b94564402384ee2b22003c007159100865648021839a0bda005cadf00170204005c56d0017002c010cacd00430e0c565401f802a1532000c001005500760008084800b01cc002401b8446001200cc001088d005e1528004802b062c002401185420012007c00105a100361468004801712e456e400980c62b32002cacf00032b7c000cac900032b1c000cacd0003002c000c001000b2b2c002c7f9000b1dec002c2d3000b0a4c002c071000b1b94002c16b000b0e64002c057000b2a0c002cacb000b0d84002c793000b09d42074001800200160058005959a0016002800980122b72002cac9000b2b1c002c005001b2b0c006c217001b001c006c383001b0cac006cacb001b))) (q (ReplayFast.packedGroup 2 0x165658005805200160118005800600163c48005801a001601280058536001612c800580ae001620780059506001613a879280072b1c001c03100072b04001c0210007000c002cacb000b00a4002c383000b1e04002cac3000b1e24002c071000b0334002c015000b14b4002c025000b0074002c8d1000b) (q (ReplayFast.packedGroup 1 0x1e01480079596001e0088032800b2b0c002c02b000b002c56a4001958e000600d8001800e00065618001802a00060008005801e001600c800591a2) (ReplayFast.packedGroup 0 0x159a000656f8001800600060008005958e001600280078f02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6110000000000000110000000000000100020002010000000510210000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6110000000000000110000000000000100020002010000000510210000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x6110000000000000110000000000000100020002010000000510210000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [40, 45, 52, 56, 58, 88, 97, 113, 128, 184, 188, 244, 248, 253, 254] 0x6110000000000000110000000000000100020002010000000510210000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 44 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
