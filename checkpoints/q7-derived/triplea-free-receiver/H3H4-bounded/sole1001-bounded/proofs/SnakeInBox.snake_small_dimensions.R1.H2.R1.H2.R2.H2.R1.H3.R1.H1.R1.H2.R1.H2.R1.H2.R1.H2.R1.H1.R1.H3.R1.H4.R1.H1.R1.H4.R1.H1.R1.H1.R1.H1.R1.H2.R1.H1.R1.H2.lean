import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x14267d284)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee1642b853) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3c871) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1822fc50841)) (.fork (leaf 0xe21bc3584f) (leaf 0xbc571238))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14e86c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xde1a433863) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x11218d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1a23346288d)) (.fork (leaf 0x1f22043c875) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1ca2d452885) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1546a1540)) (leaf 0x1722d452835)) (.fork (leaf 0xfa1742a84d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c2364688a1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19e32463847)) (.fork (leaf 0xfa1e43a835) (leaf 0x120890))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1c230450899) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xde1b435863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635469853)) (.fork (leaf 0x1fa2043e86d) (leaf 0x12681c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc788e1)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 41 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 46 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14be9028a)) (leaf 0x16e2d459893)) (.fork (leaf 0x108159) (leaf 0xd212414809))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3846f8db)) (.fork (leaf 0x12621441803) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21bc34851) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1776e72a2)) (leaf 0x1f22e454899)) (.fork (leaf 0xd219c24829) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a464869)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x15229c52829) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x15eeb6294)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1c619c32863) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1922a444809) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21dc33837) (leaf 0x122894))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15229451885) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1da1b43584d) (leaf 0x11b886))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1b22e44c895) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3785f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x42004)) (.fork (leaf 0x15a2ac4682d) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 49 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x144858)) (leaf 0x1822c454891)) (.fork (leaf 0xf21642b849) (leaf 0x5209404805))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f236464859)) (.fork (leaf 0x2022043c841) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xfe1c43782f) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b458871)) (.fork (leaf 0x13a26c4a88d) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x16fed85ae)) (leaf 0x1822e45a899)) (.fork (leaf 0xee19c31827) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16e2a453887) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x157ea854e)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfe17c2d84f) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ce39471863)) (.fork (leaf 0x15224444885) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2344648c7)) (.fork (leaf 0x105175) (leaf 0x121892))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x2b3)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf61ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16e25c49887) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fe2043f87b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023f4788c1)) (.fork (leaf 0x1762b45582b) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 47 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x150e9a28c)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3846f89f)) (.fork (leaf 0x18a25444885) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1aa33462885)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1101f7)) (.fork (leaf 0x1c23045089f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x154878)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21c434829) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622a452829) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd219431845) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x105133) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x15a2744888d) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d63346588b)) (.fork (leaf 0x1021e43b875) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2a452885) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1141bf)) (.fork (leaf 0x1da1c43684d) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc3)) (.fork (leaf 0x15a2944682d) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 45 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x144e82286)) (leaf 0x1822c4568a9)) (.fork (leaf 0xee15c29847) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23846c899)) (.fork (leaf 0x1021f43c871) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1822e450841)) (.fork (leaf 0xe21bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x16ced229c)) (leaf 0x1722dc54899)) (.fork (leaf 0xee1bc33863) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23c4748e5)) (.fork (leaf 0x340580a012223044010) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1da3344684d)) (.fork (leaf 0x1021e434859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15229c51887) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x156ea6290)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x400708de1b836050060)) (.fork (leaf 0x12e23c43883) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1d432835) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23645c879)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61bc35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x115195) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b634c49853)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023f47c8e1)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 47 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1468dc)) (leaf 0x1762d459833)) (.fork (leaf 0xf61742d853) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x10712b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x12a22442883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1aa32462885)) (.fork (leaf 0x1e22043886d) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x153876)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21a432849) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2744a893) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e2344668c9)) (.fork (leaf 0x104a07) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15229c44829) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x161ebc296)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1c619c31823) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a23445885) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1c43684d) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1b22844c819) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x14968b288)) (leaf 0x10e1b1)) (.fork (leaf 0xf21642a819) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f636c698cb)) (.fork (leaf 0x14621c42883) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1de1fc3786b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1736df2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe21a433849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1a626c49883) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e32c6388f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e29c51827) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x14a864)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0x1be1fc2f81f) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c51863)) (.fork (leaf 0x15222442809) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1e43b867) (leaf 0xce595242))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62cc51883) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x2bb)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xe21b43584d) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x102151) (leaf 0x2023e478881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(inc h 43 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x15369f28e)) (leaf 0x1171b3)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x116a2b)) (.fork (leaf 0x3105209411822042804) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1aa31442845)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1c22844e891) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1558fa)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1d21c434829) (leaf 0x119802))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16a2744a885) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1c234464851)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1d22c454829) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x14d8ea)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea19431845) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a2344280d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a23346588d)) (.fork (leaf 0xf21dc34859) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161fb)) (.fork (leaf 0x16a2b452885) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xda1942682d) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10d1ef)) (.fork (leaf 0x1762744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1f23846c8d5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xea15429815) (leaf 0x73)) (.fork (leaf 0x17e2c45788f) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x143856)) (leaf 0x1822c4578a9)) (.fork (leaf 0xee17c2b853) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c236464899)) (.fork (leaf 0x1021fc38841) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1822e4588a1)) (.fork (leaf 0x1de1c43786b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1e23bc68871)) (.fork (leaf 0x17626c4981b) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219c31847) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3446684d)) (.fork (leaf 0x1f21e43a869) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1488e0)) (leaf 0x16a2944a835)) (.fork (leaf 0xfa1742a81d) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x400708de1b034050060)) (.fork (leaf 0x12e23c44887) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae32463887)) (.fork (leaf 0xf21d42a835) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1c230450821) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3b47586d)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d43685d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc708c1)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 126, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14ce9228a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe1742d853) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x10ea1b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19a32462845)) (.fork (leaf 0xe21b434851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe21a432849) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x16a2644a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1e2384688cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c4548a7) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x14b8e6)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1c619431823) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394718a5)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1dc33857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a29451885) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xe21b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10f1ed)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc3785f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x54028)) (.fork (leaf 0x1da2c4568a5) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x148689288)) (leaf 0x1e22c454891)) (.fork (leaf 0xf21642b819) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x106181) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1de1c43784f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a468871)) (.fork (leaf 0x1422744681d) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1706d95b0)) (leaf 0x1722d454899)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d2394648a9)) (.fork (leaf 0x1a625c49883) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1f43d85b) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x16e2a453827) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x15aeae55a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1be1fc2f857) (leaf 0xa213424845))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ca38c51863)) (.fork (leaf 0x19226444885) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a232462889)) (.fork (leaf 0x10a175) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102145) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c62cc558a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2b7)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fe2043f877) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x2023e4788e1)) (.fork (leaf 0x1762ac5188b) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 43 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 54 7 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 48 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(start h 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1478de)) (leaf 0x16e2cc51893)) (.fork (leaf 0xb614c2581b) (leaf 0x420740c815))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x14a25446885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x19a31442845)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc6585308))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1181f7)) (.fork (leaf 0x1c22844e899) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x181efc2a8)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21a424829) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2644a885) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e2384688c9)) (.fork (leaf 0x1fa1f43d875) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1d22c454889) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x165ec4298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1b432863) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x10a133) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15a27446885) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e43b875) (leaf 0x123816))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10f1fb)) (.fork (leaf 0x16a2a452825) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x118a2f)) (.fork (leaf 0xfa1b43284d) (leaf 0x11c888))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1762744d893) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1f23646b859)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba15429815) (leaf 0x6604c)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x145e84286)) (leaf 0x1822c456891)) (.fork (leaf 0xee15c29817) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c23644c859)) (.fork (leaf 0x1021f438841) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1822c450841)) (.fork (leaf 0x1de1c437867) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1422744d895) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x14f8ee)) (leaf 0x1f22e45b899)) (.fork (leaf 0xde19c31827) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a626c4a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1f22043c859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1576a754c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x10915d) (leaf 0x16a2cc1a833))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15222443885) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0xea1942a835) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c629451883) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x158900)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1ac3182b) (leaf 0x11a884))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10d1d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023f47c881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 47 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x14fe9828c)) (leaf 0x16a2cc51833)) (.fork (leaf 0xbe16c2984b) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x12a23444885) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x19231442845)) (.fork (leaf 0x1e220438869) (leaf 0xc458123c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17def42a6)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219424829) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x13a2644a885) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43d85d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1622a452889) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x14c868)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xda1a432863) (leaf 0x1021e438869))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2744688b) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b63346588b)) (.fork (leaf 0xee19c2b837) (leaf 0xd259d244))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1da1f43886d) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x60040)) (.fork (leaf 0x1da2c45682d) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 45 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14585a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b216424819) (leaf 0xb21240c809))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x14622c42883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x108a0f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x151872)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xf21a433849) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1622a4538a5) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x15deb4294)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x10aa13) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1922a448889) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfe1e43b837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2bf)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfa1b43582d) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c895) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x12789e))) (.fork (.fork (leaf 0x10c151) (leaf 0x2023c4708c1)) (.fork (leaf 0x1da2c4568ab) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 49 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x153ea053e)) (leaf 0x16a2cc52895)) (.fork (leaf 0xba16c2681d) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3105209411021441004) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1111c5)) (.fork (leaf 0xfa1e43a865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1822844e821) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1857032aa)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21e434829) (leaf 0xb0559232))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13a25442815) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1e238468851)) (.fork (leaf 0x1fa2043e875) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1d22a444829) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xca18c22825) (leaf 0x19231444885))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1da3346588d)) (.fork (leaf 0x1f21e43b859) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x19214424809) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2b452825) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1822fc588a1)) (.fork (leaf 0x1da1f43682d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x13a26c4581b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3e871) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x7f07e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 46 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x142e7e284)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c29817) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021fc3c841) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b62744d81b) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xee1a433863) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e23c4580f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1da3446688d)) (.fork (leaf 0xf21d434859) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d452825) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x148860)) (leaf 0x1722d44a835)) (.fork (leaf 0xba1542681d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21d432835) (leaf 0xc958b240))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x1c230450891) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x188f0a612)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf61b435863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fa2043e85d) (leaf 0x12689c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc788c1)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 41 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x14c69128a)) (leaf 0x16e2d459833)) (.fork (leaf 0x10c159) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c237c6d85f)) (.fork (leaf 0x14621441803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a32462885)) (.fork (leaf 0x1021c436869) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1528f4)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21c434865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a454869)) (.fork (leaf 0x13225449885) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1622a453889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x14b866)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1c61ac32863) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da394718c5)) (.fork (leaf 0x13623c4688b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21dc2b837) (leaf 0xd0599244))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1c436865) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1722644a819) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1ec3783f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x4e01c)) (.fork (leaf 0x1da2b45582d) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1448d8)) (leaf 0x1e2304588a9)) (.fork (leaf 0xb215c24819) (leaf 0x9211404805))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c698cb)) (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1de1fc3886f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1422744a81d) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1706d929e)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xce18c23827) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x1a626c4b893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x15a6ad558)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d639471863)) (.fork (leaf 0x15226444885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d2344648c5)) (.fork (leaf 0x108175) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1c629c51883) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2b5)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd618c2582b) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e25c49817) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe214424811) (leaf 0x2023f4708c1)) (.fork (leaf 0x1762bc558a3) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 48 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14785e)) (leaf 0x1762dc59833)) (.fork (leaf 0xf616c2984b) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12a22442805) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ca33462885)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x112a23)) (.fork (leaf 0x1822844e899) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1816fb2a8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1d21e438869) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2644a885) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c234466851)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d22a452829) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1656c3298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xd219431825) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x108133) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2744888d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1d63346584b)) (.fork (leaf 0xf21dc3a869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424845) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1171bf)) (.fork (leaf 0x1da1c43682d) (leaf 0x11c808))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x13a26c4988b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23646b899)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x64048)) (.fork (leaf 0x1da2b45282d) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 66 [68, 74, 2] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x145683286)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xae14c23817) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1f23846c859)) (.fork (leaf 0x1021f43c841) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x2023045c841)) (.fork (leaf 0xe21bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b474871)) (.fork (leaf 0x11519b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x14f86e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xde19c31847) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a625c4a893) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1f22043c869) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15229c51827) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1576a7290)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1da2b43682d))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14e23c43883) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19231c43847)) (.fork (leaf 0xfa1d42a835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x158880)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3a43c86d0d61a834c61092)) (.fork (leaf 0x1fa1f43685d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213424811) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 42 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 47 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 105 [106, 107, 109, 97, 121, 73] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x14f69728c)) (leaf 0x16a2cc51893)) (.fork (leaf 0xba16c2981b) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x18a25442883) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca32462885)) (.fork (leaf 0x1021c434851) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1538f6)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf21a432829) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a25449885) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1a233464891)) (.fork (leaf 0x1021f43d875) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1d22a453829) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1626bd296)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1c61ac31823) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744688b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a2a452885) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xfa1c43682d) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1b226444819) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x128820))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x5d03a)) (.fork (leaf 0x1622b44682d) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 45 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x149e8c288)) (leaf 0x1101b1)) (.fork (leaf 0xf216424819) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b634c6589b)) (.fork (leaf 0x12622c42883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1fc37867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x173ee02a0)) (leaf 0x1822e454899)) (.fork (leaf 0xe21a433829) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23c474869)) (.fork (leaf 0x1a62cc4d893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14a8e4)) (leaf 0x17e2dc59837)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d638c51863)) (.fork (leaf 0x19222442809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfe1e43b857) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2bd)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21b43582d) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b895) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c69897)) (.fork (leaf 0x1fe2043f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0x104151) (leaf 0x2023e4708c1)) (.fork (leaf 0x1622b45588d) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 43 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x153ea028e)) (leaf 0x1722d459835)) (.fork (leaf 0xfa1742d84d) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3105209411821441004) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc74879)) (.fork (leaf 0x1c23045089d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xf21a424829) (leaf 0x119882))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d638c658ab)) (.fork (leaf 0x1aa2744a885) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e238468891)) (.fork (leaf 0x1021f43a85d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1d22e454829) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1686c929a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea19431825) (leaf 0x15229444885))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2b446885) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1da334658c5)) (.fork (leaf 0x1f21e43b869) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19216428849) (leaf 0x2023f47d87d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1822fc5c841)) (.fork (leaf 0xfa1b42682d) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1131ef)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3e879) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3)) (.fork (leaf 0x1de2c45788f) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 46 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1438d6)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xbe15c29817) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c236464859)) (.fork (leaf 0x2022043f871) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822e458841)) (.fork (leaf 0xfe1c437867) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16c6d129c)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xd219c31827) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a22444788d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1a23344684d)) (.fork (leaf 0x1f21e43a859) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1566a5290)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xfa1742681d) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x400708de1b834050060)) (.fork (leaf 0x14e23c44887) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1d432855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a45c879)) (.fork (leaf 0x1c629c528a3) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1578fe)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x114195) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae34c49853)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 47 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x14d69328a)) (leaf 0x1762d459893)) (.fork (leaf 0xba16c2984b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x11a22442883) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c436851) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x17e2844f88f) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe21a432829) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10e1e9)) (.fork (leaf 0x13a25449885) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c2344668c9)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1616bb296)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a23445885) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1dc33837) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16a29451885) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xe21b43282d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1131ed)) (.fork (leaf 0x1722844c819) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1dc3783f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x5a034)) (.fork (leaf 0x1622b45282d) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(bitC h 20 0 2 (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x148e8a288)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xb215424819) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1be36c6989b)) (.fork (leaf 0x12621c42883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1de1c43782f) (leaf 0xc057923a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x13a2544681d) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1508f0)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xf21c434867) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1f43d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1ce2a453827) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x15b6af55c)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d639c71863)) (.fork (leaf 0x1922a444885) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d234464889)) (.fork (leaf 0x10c175) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x103145) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c62ac51883) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2b9)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfa1c43686b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e25c43817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fe2043f86f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762ac5182b) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 43 5 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 48 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x152e9e28e)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xf616c2981b) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1151df)) (.fork (leaf 0x18a2944a885) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462885)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844e891) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15587a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d21c434849) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1c234464891)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1622a444829) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xda19431825) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a27446885) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da344668cb)) (.fork (leaf 0x1f22043c877) (leaf 0x123896))) (.fork (.fork (leaf 0xd216424845) (leaf 0x110a1f)) (.fork (leaf 0x1ca2a452885) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xfa1b43282d) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x13a26c4981b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xea15429845) (leaf 0x70060)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 46 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(filled h 47 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x146685286)) (leaf 0x1e2304588ad)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x3205404805))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f236464899)) (.fork (leaf 0x1021e438841) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x20230458841)) (.fork (leaf 0xfe1c43784f) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23b468871)) (.fork (leaf 0x1422744d88d) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x16fed829e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xee19c31847) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a625449883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1f21e434859) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x157ea8290)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10c15d) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1922a444887) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x10d1c7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x121812))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x18ff182b0)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61ac3184b) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b235469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f4788e1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 47 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 63 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x15069928c)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf617c2d853) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6785f)) (.fork (leaf 0x18a23444885) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca354668c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1c22844f89d) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x17e6f52a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xf21c434849) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa2043e87b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14c8e8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xea1a432863) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a24446885) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b63346584b)) (.fork (leaf 0x106a0b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15a2a452825) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1101bf)) (.fork (leaf 0xe21b42682d) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x17627c4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1c23646b899)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x43)) (.fork (leaf 0x1da2b45288d) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 45 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1458da)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c42883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21bc36851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x176ee62a2)) (leaf 0x1f23045c899)) (.fork (leaf 0xf21a433829) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4648a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1d22a4538a5) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x15e6b5294)) (leaf 0x16e2cc53837)) (.fork (leaf 0x10c15f) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1922a44c889) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xf21dc33857) (leaf 0x122814))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x63e)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b22644a889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1622b45582d) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 49 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(finish h)⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1546a128e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xfa1742d81d) (leaf 0x14226410819))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c688a1)) (.fork (leaf 0x3105208c11021441004) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x120810))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1c22844e821) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15687c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d21a424829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43685d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1696cb29a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1da344668c5)) (.fork (leaf 0x1021e43a859) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47687d)) (.fork (leaf 0x15a29442825) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1c43786b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1b235464899)) (.fork (leaf 0x1021fc3e841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 46 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37e1a980df863a037e19880df863e037e1a480df803a037e06f8351831e0d466b6835199fa0d466c383519a260d466d083519a4e0d466c183519a720d466b483519a923562017c02f06a30d246ad402f805e0d4618f8d4a805f0cc4017c02f1a750cc618e833186a234aa18ec31d06630d4c68a431d86360c761988d0286370ab418dc31d19cd0ab666f82ad855a33820c7c18f1b1d006e00d831b86920c6e18f831b805e0c6e1a8831b86a60c6e198831b9b460c6e6d2831b9b1e0c6e00e831b9b0e0c6e06f831b9ada0c6e6ad831b9a960c6e69d831b9a560c6e68a831b9a02063e679818f983e33d206fcd8f01bf357c06fcc371ac100766c7801d9aea007661d8d768037007400dc351003700bc00dc34900370c7c00dc35300370c7400dcd8b0037363400dcd75003735dc00dc18f0037345400dcd2b003734ec00dcd4b0037356c00dcd6d003735bc00dcd5f0037356400dcd49003734e400dcd270037344c00dc01b01bf339c06fccfd01bf037c679401b99be006e00d8ce0831f0cc40c7c31d031f34040c7cd03031f33d40c7cce7031f063c670401d863600761a4801d863e0076017801d86a200761a9801d8662007618e801d862e00766b8801d9ae600766af801d9ab600766a5801d9a760076694801d9a56007668e801d9a2a0076680801d9a060076679801d99d2007600e8355999633421a8c35306a30d4468b43539a160d4e1588d0c86370d2418dc31b1ab90d266a783498006354218dc31f06370c6c6a6431f9a7e0c7e1608d40863700bc18dc31b1a7900be1aa802f86a200be696802f9a5e00be68e802f9a2e00be685802f805e343218dc31b063f0d54698431b863e0c6e18d8d1a863f0d2418fc31f1a110d261a98349869233c21a9c35706a70d4c66e4357a1ba0d5e86d8cc886ab0c6c1aac3511a310c6e18f831b8636341a18fc349063f0c7c677434986a60d261a48cda86a7436c1a9d0d9198d0d4618d83518662341218dc31f06370c6c676431f86920c7e18f8cd8869343641a4d0d719890cc618d8331863a33aa18dc31f06370c6c66b431fa1ae0c7e86a8cc2863b0c6c18ec31719a90c6e86a831ba1a6330218bd0d3062f434465f431186224282189d09f06232fe484e400b80163d7a17ec00b1eb90bd60058f5a85df002c7ac42e39eae002e5f78f5280130024005cc6b00150b8600482e198d2002a003c009000f319c0054005800a001e631800685b7001416dcc61000d0b4e00282d398be001a168c00905a331140054003800a000e619800680030004001cc2f00050b1e00082c7985a000a162c001058b30ac00142c180020b06614800285630004158cc2300050ab600082ad9836000a154cbfb05532fc460442a597f20a965f78c0685432fc4150cbfb18090a7e5f7829f97f2300a14dcabb00150a6655c800a852f2adc0054293955e002a148caad00150a3e555800a851b2aa4005428b94f2002a144ca7700150a0e53a800a84fb29cc005427794e2002a13aca6f001509ce535800a84e32994005426f94c6002a134ca5d00150986005826194b2002212ac00b04ab295c00442538016094e52a800884a3002c128ca510011093e50e8006849b2864003424b942e001a124ca15000d08f65098006846f279c003423593c2001a118c9df000d08a64ee8006844f276c003422593b2001a110c9d7000d084e4ea8006841f2744003420b939e001a104c007041327240024207800e081e4e38004840b001c102c9c50009080e003820393860012100c0070403270400241fd800e07f64df800483f3267c00141f7932a000a0f9c7fd000507c63ac800a83df1d4c00541ed8ea2002a0f5c74f001507a63a5800a83cf1d1c00541e58e5a000a0f0c7290005074634e800683931a6c00341c38d32001a0dfc697000d06f63498006835f1a4400341ad8d1a001a0d5c68b000d069e3438002832f1a1400141958cc6000a0c8c6470005063e3228002831b134c004418b89a200220c4c4cf0011061e2668008830b132c0044183899200220c0c4c7001105fe262800882fb130c0044179898200220bbc493001105c6248800882db123c004416b891a00220b4c48b0011059e244800882cb121c0044163890a00220b0c4830011057e2408008829b11f4004414b88f6002209bc475001104ce2398008826311bc004412d801204b6235800a82430024090c4690015047e004811f88ce002a08bc009022f1194005411580120456231800a82270024089c4610015043e21b800481ff10cc00240fd8862001207bc42d000903d6214800481e7109400240f188160012075c407000903a6202800481cf100c00240e187ee001206dc3f3000903661f88004814b0fac002409f800a027e1f28006813b001404ec3df000d026e1de800081330ee40004097876e000204ac2530001024e128800081230934000408f84960002046c18f001102260c68008810f062c004408583120022041c187001102060c2800880e7060c004407183020022036c17f001101a60b5800080bf05a4000405d82ca000202dc163000101660b0800080af02640024055812e0012029c095000901460498004808f02240004035810e0002019c05d000100c602d8000805f0164000402d80aa0002015c0510001006e0198000803300c40004011805e0002006c02b0001) (ReplayFast.packedGroup 6 0xe1e1c384cb98b20e2a264c38717e5131e20b84c788260a7a204c409098f2d2c263c273098f2a2415444c58bfa2ff2261cbed09872efc158c8d9123107665e58b4a80c31e54030c1d917d1004e158801380260182260d01d0983001480f44bf8ec21f2220fc7d7083d12f6254847e89770bfc19b417982f212ee0c3824282fb05f425dc18b048512e62f784b9830617ca259c2570529126e5f0849b8162126e0d8801e892b162c24acaa31695124e56e8b80892328ac150448f97562ff2246c7cd0551122e40e884e891302bc244c6b309131abc243c151090b01d45f04483969e120e65a8b4a88e720744274469977a11a65048b5088bb0bdc22ec2f108bb0be422ec45d08d311cc234448182d60a9223dc9fd08f727c41504043808611ee32c8be088c727b4231447397ee11ce5fe8473976611ce5f48473963a11ce239847b96ae2a42239cbfd08e72fa4239cb1d08e727b4239c46308e72084239c87508e711cc3b9446988ba11a617c846985e211a617b846997fa11a65d9846997d211a658e846988f611a6234848196b212065d68481851a2e3223dcbfd08f72fa423dcb1d08f7103c23dcbb308f711ec240c2a909032d64240cbad09030a345c6447b97fa11ee5d9847b97d211ee58e847b96ae11ee3c9847b88f6120643b8481904212065fb846397fa118e5d9846393f2118a23ecadf08fb13c45fa447b97fa11ee5f4847b844e11ee109847b90e211ee13e8ba688f30f542974477830211de0c3853688eb14dc23acc5d0a6111ce0d5885288e308d4237c1ab054111b611a82a088d728841504469881e11a654282a888cf103c232c7930551118e15084639442118e5ad8baa88c32a14230ca9105511176449845d910211765f6845d85e22fa222cc2f108b30c3c1d2445789d614ba227cbf7089f2884524444d93722fda225cb2708972c7c225cbe9089715ac5fe4449888e11265218437934e2fd221ac4b1086b12cc21ac65f0f7d10ce3bd84338ec60aa2218ca4517ed10be3b6842f8eba0aa20dcc1b9047510b62cc842d96da2ff2215c24308530854214c21d0549109e5f5842796ca109e38388c2884b282c212ca09084b280c212c101084b012c5f9442380fa2fd2210c5f517f9107e3ec841f8432107e154841f85c20a92208c5f317f9103e5f4840f8f0e103e40f8876881b2fb4488440b92222fb2204cb51081332bc5a7438d871a2fca203d0cf21bd00060008fde880b00047ee440380023f6a200c0011fb10ffe0008fd681bf037c74a43fd81be3a4a1fcc0df1d210fde06f8e8e87eb037c74643f381be3a2a00dc01b1c410d561aa8e0c87e30d5470543ef86aa38221f6c3551c0d0fae1aa8e0486630cc46f343e9866237921f3c3311bc50f961988de087c70cc46ef402f805e37521f0c02f1ba50c7618e8db687bf0c746da431b863636021eec31b1afd02d605a8d6487b702d46b14349869235521ecc3491aa50c7e18f8d4487af0c7c6a1413f827e34d203fc07f1a450f1e03f8d2086a70d4c68843c186a6343a156c2ad19c90efe1568ce2862f0c5c66943bd862e33421ddd0d119790ee65fd8b70876f2fec59743b597e224ea1d9ca4317ed0ea65f083a9803e0ea66058020874b24645f643a390be0af2014c02917c10e8640e83a1873e0e862ae8be884db2fac136c59704db0854136c26d05d50e7e40e839f90520e6e15e8be887331da4423439585fe0e5617b839597d20e565f58395903a21321c8c2f105790e064498b5286ff26d45fb437b95222d4a1bbc89916950dbe069836f81560dbe20a810686db1e2c1b6c79705510dae5f9836b935e0dae4de836b97ea0da619e838286cf2d745c2435d959e0d76568835d833e08ea086c0cd021b00e4086435997d20d665f9835982d20d660b583598a120d662858359870a0d6615c8359801a2ffa163c505058f143415240019fa600060008fd481bf3a1c06fc2c71d1100be18e802f9b7600be01780de86af0b4c150431d86360c7618e8356805f0c74017c02f1b110c6e05a831b8636359a18ec31b063b0c746b540b59abe02d66b080af815e02d65f180b58d7a02d605a8be086af36141abcd9b06af36741abc01d1afd0c6e18d83578692355a18dc31b06af0c7c6a3431b827e0c6e18d8d36827f01fc09fc13f1a4901fe68e807f9a3e01ee03f807b97c601ee33c807b80f62f8200dc3550037006c70743559c020d561688e028037006c1aacdfd1bd9006e198801b803637a2198cddb06630b146ee401b80360cc618e8331805e0cc66eb83319bb20cc66e083319b860cc619883559ad20d566c4835581be0d566dc83519b4e0d466208da881bf037c6cf43319b860cc66e083319abe0cc661c8d60805f0c74017c02f1add0c7618e83318692356218ec31d06630c7c6a4431d86360c761988d38803704fc00d431b827e0c6e18e8d26827f04fc18dc3531a2504fe18d813f855a04fe18b813f99fa04fe67f813f99e604fe67a813f99ca04fe668813f999604fe60a8ccc8037006c09fc31d027f0cc409fc02f027f0d2409fc31f027f36fc09fc0df027f367c09fcdbd027f36a409fcda7027f349c09fcd39027f352409fcd59027f35bc09fcd89027f35a409fcd6b027f357c09fcd61027f355c09fcd47027f34dc09fcd25027f347409fcd1f027f04fc1a8c71117c5037e01780df8636)) (q (ReplayFast.packedGroup 6 0x3ca23accff90eb30b4c7fd4757a0b21d5e003905a8eab41bc3aac4b720d91d4e83b8753801241e23a7d0b70e9f42e43a7c74f0ea32d9c5f5474fa1721d3e2d190b68e9b42a43a6c44b21551a8e35182a08e97141421047498cae1d263b887be8daf14bc36bc2430daf14cc36bc1330daf066436b47479ec21d1e4928f628e8b2fa43a1c0c70e8703345ff45d78bae1d0e4048bec886b1da421a474190ea2fa2382cbeb0e0b1c143a0c82709e91cfe32b8be08a4b149411f432f865e2fb239acbeb0e6b232c39a473d90461cf61358be88e77066c39dc1b70a091ce686390c88e6f20745f44735903a13d2399cbfd0e67192c399c70b0e672fb4399c8eb065d0bae1758bea8e63209c398c8210e63074c5f4470f81561c3a1b1c36317fd074e5f581d3861a074e13582ea838b07140e9c1d305491cbe27b82a48e5b067c121472b89d6090a385c70b17f91ca6299872982be14ba393c0bd07f51c8e71187238f2a389238ac79118011b263648242896f12dc38acaa117e51c4e5fa8713931e1c4e651898c8e1f012c08046398c722f82386c2f70e1b0bc4386c2f90e1b2ff4386cbe90e172c743774709870a1c26609838c8df30d4c03f40b997c602e603a80b88de719643df46ef975a2ff2371cf610dc724d47b141558dc61b8205dcbe3017718d405dc155017702ec34246cb8d961bbe36682a08dd301ec374c07d0dc102e605c86348dcf2c6c5a846e589d608fa371cbf50dc732044c946e1931e2fd236ecba917f91a6e55084568d331a6c34c46db8a661b6e29786db83061b5e0af82a48dab15045c346d197ee1b465ee86cf936a290a1d8cbf507630eac1d8cc1907611b2660b823e8d8f2a8c363ca990a6d1b1646886c591b21b165f586c584ae2fa2361c80906651af63eb86bd8f9a090a2d9c7710b65040e03a8103833608ea059c0b30207034c08146a1945a291a21ac4af086b10d45f9468582321a16091829e839b28240e6c44b16a1015e5f5805785ce015e02b82ea838307340e0c1c1054902ce34280b3820202ce61880b28d3f095c34fc26b10a11a764b3869d92e2300234dc30f0d37234c5f5431997ee0c665118a46860f0c1c18cc3190d372fb434cc8db17d1054603e81508143030c050c0a10215134e5e884d3959e2e02109c1290427134c14f41cb97ee072e52381cb8426290a0e3c1c70397072c5ff447f91a2245a0fdc2e917d5054e5f1815382a607ee61a815483eb07d40fdc1fb08fd0af65f482bd84d60af234bc9af0d2f26f41d3c3a717e900965f08025804a1a5e1c48697810e1a5e0bb82a48d2b223c1cc469381061a4e10a8693873e2faa0f1c1e305491a4603d869180ea15fa347c0a1016702cc14f45a396be168e2d18bfc8d1b2a64346c44b16a51a2e225868b8aba2d4a0adc15b17c51a1e5f4868785761a1e414868784d62faa342c1030d0b303c08342bb85762fa2341c8d90d072344341cbe90d072fac341c26b057519e658c86208ce32074338c8230cd70ba45f54669834208ea332c1a10475198e223866397ee198e5218663935e2fd232dc1b10cb706d432dcbe10cb7194c3df464b97fa192e5df864b963a192e46c8bac8c930cf41d3464797fa191e17f86478aba1042322c9f70c8b27ac150464197c6190638f864198fe1c7231dc23b0c77091431dc0830c7706041524637952e2d2a31ac15117c518ce277823a8c5b2fd4316cac10c5b0a5c4c9462b904a214a289c2610a270944289c5130c57184c5fe462797d2189e40e862791ca21da312c2ff0c4b0bc4312c3010c4b2ff4312cbeb0c4b2d745d64621912e2d4a30ecbfd0c3b2d7430ec8d10c3b2ee45d6438387062fca30dc71f17c5185e305832a8c2b2bac30acae905510ae615c8be88c272bbc309caf10551184637786118df230022fac2f7066517ce5f185f389e217ce15085f38dea1c7a232c78708c917ae33585eb8ce230022f3c9b50bcf26e429745e197da17865ee85e1901e24422edcbf70bb7290c2edccad1495175e40485d78c1a0caa2eacbe10bab19dc2eac9230c7117461e4852e8b77067c2dd45cf89d6173e306852e8b7f0c1c2dfc2f70b7f13d42dfc81d17d516ee0d085bb834a16ee5f085b38d72211a2d6c5050a6d119e5f4846788ce21da2d5c285108d16a65e48b4a8b4f1ae42d3c77110a11696275823a8b4328442ccc41d17e50ade15b8be88b1f2f842c7cc190047008c5f0458997e6162649185898cae162654f8589934e25622bfcbe30e31155e2ab900a8af3155c80445558aaa419a2b7c55520d115b62ab900c8ad7155c80745658aaa41aa2afcbe30abf1bfc38e4557a00a155e16d90068aab418c2aac2e120c9154e5f4855385fe0ada246c7cf0919154617f855197d2154617f855185ee1546183855197d6154640e887489831304811454f89824082296c4c1204914ae26090268a53422c294c51321191476465851d91a21476469851d97d214765fe851d8aba0ada28dcbed0a3718441994519800e11fa28acbe30a2b1c0c38e45058a0e141627f82a489eb230c5f544f18d5213c635f82a0857f0afc5f444e585a6139629f83fa89c726f4271c9b509b30e2c5f944d797fa135e2f784d78972135e28382a489a71c04269c12b17d513465f68910899f2fb4267cbdb12210e261c48bf2899b2fdc266cbdb0997269c521438797e6) (q (ReplayFast.packedGroup 6 0x2e63cd80b98b6e02e62da80b998f202e62dc80b9883a02e60ba80b9815602e638780b981720b3631a82cd82ae0b3608082cd820e0b365f082cd80fa0b3603382cd80de0b3602782cd80720b3602e82cd8ee20b365fa82cd8f460b365f582cd866e0b3619582cd8d320b365e582cd8e0a0b363db82cd97ee0b364fc82cd93da0b3615082cd971a0b3638382cd95ba0b3639a82cd859a0bee5f482fb878a0bee17d8bfe8f6f2a643d9c8130f7d1e8e2d787a388ba0cda3cdc79b0f4728245fb479b81461e6e5f1879b8b721e6e2d7879b8f2e1e6e0ba879b883a1e6e2db879b8b6a1e6e63c879b8f361e8e42387a3815e1e8e10587a38c6a1e8e0ab87a380fa1e8e08787a397ea1e8e19b87a386561e8e08087a3820e1e8e22e87a397961e8e02887a397d61e8e24587a397d21e8e06987a3853e1e8e1fd87a386ea1e8e1bc87a381de173a3cdc7750f371da43cdc7710f37121411d479782ea1e5a3ccc84f0f3306bc423479791260caa3c7c65906b91bce5a986f3963a2ff2361c4650d870aa433cc7610f85196603d865980fa1c621c8c8970b6509f613e82a887170e445f4435f8cea08fa051c0a306bf31641afc3c906bf0f541afcbf706bf2fd41afc38b06bf27b41afcbc906bf27e41afca4706bf0d7c32ccbe10cb319dc32cc8970cb31ae432cc7710cb31c9432cc8530cb3092c32cc1c905410d7e5e4835f98f20d7e0d8835f86be19665c6865995ba16921c5cbf707172f241c5c5af071716dc1c5cc790717225c1c5cb8d071716cc1c5cadd07172b341c5cbe107170e2c29b43b197ee0ec6523833186621c621c5cbf7071727b41c5ca4707170d7c1c5c5a5071706e41c5c1b70717066c1c5c847071714141c5c4f1071728845fe435f93da0d7e03d835f80ea0d7e38c83318e3a0cc612584f0836b0bc4199418995320626551852e8147028c0c4ca0917ed03be5668b8c814719e4051c5af014716dc051c5b5014731e4051c41d01472fdc051c9f901472f24051c9ed0147280c051c1890147028c077c2cd01df03bc0dac35f036b05d40dac1b506632f84198c1b1066308ec198cb8d066301e43c741b5953206d62d781b58b6e06d62da81b598f206d619881b5836a0e2e0cf838b83660e2e320838b8ec60e2e5f5838b8b360e2e152838b89320e2e29d838b82d20e2e5c6838b912e0e2e1c2838b96221bca1afc33706bf0cac1afc69906bf204c1afc89d12390cc614a8331912e0cc63b883318d720cc6626885281df0664077c0ef0e550b3629782cd8a660b3624c82cd894a0b360c182cd854a0b3636b82cd833203be04482948147280c051c9ed014727e4051c41d014702bc051c0ab0147028c077c0b701df1c7c077c71901df1d8c077c07b01df2fac077c5a501df08fc077c59d01df166c077c19901df06cc077c2cd01df0a7c077c2a501df0cdc077c49901df0d7c077c0ef0709062633c818983120cc65f083318cea0cc6198838b896a0e2e1c583b1815e0ec6055871887172a8c1c5c67507171dac1c5c41d07170e2c1d8c1750763175c1d8c101076319641d8c7bf112d0e2e38c86b885f30bc417cc2f907172ff41c5cbe907172c745d5433198f20cc65fb833197920cc65c68331959e173a0c4c41d03132fdc0c4ca0303132f240c4c9f9031331e40c4c041031302c40c4c10503131e5c0c4c5b7031316d40c4cc79031316e40c4c499031312940c4c18906632b745c6418997ea06261d88189867a062607f818983120cc6393833187160cc6152833181e20cc60ce833186620a7a33cc5af0cf316dc33ccc790cf316e433cc8970cf316cc33ccbe10cf31e5c33ccbf70cf312d433ccaa30cf3126433cc4a50cf312bc33cc9f90cf32f2433cc9ed0cf3188433ccb8d0cf31e6433cc7690cf32b7433ccad70cf32b0c33cc3b10cf3062433cc2a50cf30b4433cc2a90cf319e4361cb230d870a24361cbfd0d872fa4361c7c70d870bfc36147998d921e660c58799854a1e660cd8799842a1e66081879984761e665f5879980f61e663b1871c8f2f10743cbc0410f2f2fdc3cbcbc90f2f280c3cbcb8d0f2f0e0c3cbc33d0f2f173c3c7cacd17e91e2e23288728f131bfc27a47859442291a2d3c8510b4f169c3c2c7690f0b06e45f0478397fa1dfe2cb8bea8bbf112c2efc5df175d1df60ba876f8156040234bc9af0d2f2fd434bc0770d2d1db6029829e8d2f26bc34bc6970ecb0cf45fa47638dea1d8e37f82a08c7b06c45f043e190260cca1dec63d17c10c0618083bd91d62fa21c9cbe907270aa41c9c465072720d443b438f976e2e120acc38f02b30e4c5ff40f581ea0566087815886ab03cc1aac0fd02b10d4e43f848a8663099414a431793660c5e4d785ce824f049c14f418f84ae063e131818f97d2063e445818f963a01fe2328876803b00746cb401b803600be1aa802f805e01fe6fc8dec803b01fc00ec01d031f0f746cc407f831e01fe156807f99f201fe1a9807f80fe0c5e09f8317863e0c5e1a48317816a0c5e00e8d7a855b0ab418bc31706630eec198ccbb066332e4198c3bd0663332c198cc0d199900be198802f805e0f861ef83e19b520f866d383e187c21d8e6e087639882370a3aec75d0ec72fac3b1c7630ecb2fb43b2cf2b0ecb0be4794475d8eba1d965fe87659e561d964738f288ec73cac3b1c6991e511d76795875d860e) (ReplayFast.packedGroup 6 0x3c3c1fa43f39e160fca1f5c7f907d50f8e78383ea827f04fc1f147f9827e3c223f7cef110151fae777880a8fcf3bb440647e59dd620323f1cee9102d1f7e77388168fbb3b9443647db9dc621b23e9c7d310dd0f6e76f886e827f04fc1ed47d39dc204fe09f8ec28f9f3b1c09fc13f1d511d7609f8eac81bf3a0c06f47599d0a037a1ecce8107b11d5e73f83d887af39f41eb47559cf60f5a1e3ce77078d0f063aa83c0877f39cc1e0413f827e0efa3aace75027f04fc72c47539cba04fe09f8e3e8ea3390c09fc13f1c4d1d36715813f827e385237cc13f1c310fc66fb83f087df37d41f743ed8df20fb21a4cdf107d904fe09f83488df304fc6f943e99ba20fa22bccdcf07d10f9e6e683e68adf372c1f343e58ade0f9218fcdc707c904fe18f813e8adf372418fc31f1b550c6e18f8dae803b0c6c00e43dd87ba007218fcd91063f0c7c6bc456d863e35f2156c2ad0df1101e86584068ad7433420343bb99720eea2b2ccbb07750c4618887ce86270c4c3a6431186221f4a189c3131045155e2ab87de8aab1554416454f8a9e1d4a2abc5570fc515562aa88368a9f153c3aa45578ad615922aac5570add153e2a785548ad7415c3f24557a0aa20e22a7d0530ead14ae29587e68a5b14b43f544c1898220f21fec3fd107514ae2b5852a8a5b15b429644c18aae13021fec3fd0a9d15ae2b5901a8adb15b480c45578aae405a1fec3fd202915ae3ae856a8adb1d642b645578ea2155a1fec3fd0af11d767fb87ee8eb33fd43fc47519fe61d621fecff110810fe63ff87da87ef20043fd43f590061ff21f9c86510b90fae433875c87c7210c1f1cf0510bd0f6e76e886881bf037c3ee43d987fa20621ebc3f910350f1e1fb887487830fd443d43bf91120efe73883f2869337bc1f5413f9b8a0f8a05ac13f01690c7e18f83da827f04fc1a4431f877e0f6209fc13f063d0efe1eb83bf9a660efe1e383bf99ee0f021ddc3bf07770eec66745a38b461d421acc16706b11e1648e893887630ec45f1429d853a1e1225fc04b097d146e5e9851a8e4f0b4c39342cd8ed20b3217cc2f705f11e6e567879a83cf197c0f341f5800e07d234dca970d35196e0cf865a92b311fc5f646838d321a0a30bc61717d917d62fa8bec897b001c25e467f80f619fa1b5c9b506d50d561aa8be281eb03d45f145df96be177a2c7c58f005112e625c8bfc8873001421c44d580121352176c2ed17d50b9e1738bea856b0ad45f445ef8bde2ff2463c8c717d5245e48b8bec922b24545f6491392262fb2460c8c117d50eb61d68bf4870b0e145f94957974e2ff24a9cba517f9254638f8be2804300845f0487190e22fa2462c8c517d521e643c8be890ef21dc5f4487390e62fa238dc71b17c5253e5258bf6929b291c5fb494b949a2fda4a4ca4917ed251e4c88bf4928b001450f4943931a2fd23adc2d10eb525061708a7a927f25745f945f18be22ff2172c2e517d517b62f68bfc8bef17dc5fe493b92c62fca1dbc00714cd0b0622583b681170b04045432d865a2fb219ac33517d924e61998bec924f0cac5f6471d8e3a2f8a48dc71917c51c863908be28c87190c5f0463f8c7e2f820abc15717c50eae1d58bf487f70b4c1fd43af875e2fd248cca4317ed009e0138be0803f007c5f0468985821a22486c96117e5242e4ad8bf29213257c5f9490592b22fca480cbe30e3d107e111841e9067139c11d425d84ba20ce4198be883d72fac0f5c1eb120307b446248fd97ee290a47cc1b1047523de11f88f7847623de10e88f7842a23de09982a491e30f245f948ef97da23be5ed88e997da245a473c98b17e9239605888e180820402216c5a3085b10b45f548df97922e0246eca9511bb2a1c15448db8186236e069829e919f0b4c4e948cd97e6233620d836987920da6020836891930bc4464c2ff11932fac464cb5d17f90d9e178836785fe0d9e5f5836786ce2ff2461c87f118711943e348bf97922e0245dc81d0d0d0ab61568cf891133a5c74c487b9d2e3a6a43ace971d3921be7798ef690db3bcc77c48699de63bd2433cf1b1e3d219678d8f2090bf3c6c78e475d8eba3cba42ec75d1e61210e3ae8f2c8eb31d647ff48418eb23ff241ed029205920ee814902a8eaf1d5c82e48398eae417a3aac75520e120de3aa90728ea71d4c83d482d8ea641f2411d0a321491d363a690ac8e9f1d3c85d481b9d2e3a7a40cce971d41205e7798efa901b3bcc77e480b9de63bfa401cf1b1e45200678d8f248fff3c6c79347fd8eba3cca3fdc75d1e691fe63ac90008fdf1d6480147eba05240ba3f3d02920611f963ab90608fc71d5483a47df8ea641fa3eece971d451f6e3ae8f368fab1d3c85e402f805e387a3e9d0a3214d1f3e3a690ae8037006c71c442395aa108a3dec7990f7b211c3dec6c105411eee10d87bb80ce091225fc041097f013c25fc4bf17c11e8e50487a3911a2d423cdcad10f372b343cdc42304751e5e03e879789f608ea3c2cbeb0f0b034c3c2c2a705d31a14174478197c61e0621f87818246055a3b3cbf70ecf2edc3c247058ee21c163b4870597c21c1603a81b88b6f1dc45f0441d8f0210763b382a885f7281c5fb42cd8eea0b363b882cd890a16920f3c65703cf19840f3cbe103cf02a408040b98f8202e60f387be8147028c05cca0917ed028e2d780a3814602e65f180b98f2e)))) (q (q (ReplayFast.packedGroup 6 0x28667b08a19867e3d8a50bce57142f087c72a4a158c0a24e2503cbe9140f2e04503cb87140f0a3c503cb5b140f1194503c2a9140f281c1504a13867a284e03c801e94232f84508c07b11f1281e5f48a07906a281e4398a078356281e0de895093f72d8c4fdcac1171127d65f689f5924e27d62fa89f582ea27d65f589f597c627d63b189f5970227d65c389f58c8227d638e89f589e627d65b289f597c227d603d89f5854227d647c89f583721e62369cb870da72d94369c2a10da706ac369c6d313eb06f44fac95113eb05d44fac0ab020d27c640f89f18ebe213a4f4cb5313d32a444f4ca8513d318144f4cbfd13d3118c4f4c39313d32d645c349e78ec6279e5f589e784c6279e0e489e78cd6279e38182a093c306bc4f049e581622f824f1c24b05411c563c6871493c306ac3a0439f97da0e7e5fb839f92320e7e1cf89e18c0a27865c089e19696278627989df896e277e4448188846b2fa411acb25046b08d4438439f97d20e7e5fe839f963a2d4215ec39f057b0af45f549dd861e0af24edcbe313b71a140ab44898912276e3578be290630a84418c83110f1276646889d98d8a27665f589d9861e0e6a325c5050c970b1c32549d7867614623ecc7d913af1f5c15449d58c1a0cda4e9c65313a7197c4e9cbe113a727345f949d186720fea4e7ca0917ed1c263848bf2939b2fd44e6c3c91329272e24c89cb879214d2498c931119d27265fb89c988d625224e3cbe3138f19d44e3c6ad123527165fb89c588d6252221bc43717e5270e5fe89c3860e17ba4e0c68713831a0c4dfc30717f926f65fb89bd91120eca4ccc1671333177c4ccc999054926e65f989b987920e0a4dbc4b517e526ce5f189b38ec6186a4d6c6af135b1acc4d6c48517c526a675289a98e7a3a9a4d1d08d13470b1c84541cf9c4a073e0e78e22933f067c4cfc1a5133f06844cfc847133f1acc5f0497197d625c610a897184ce0bb22a3c54712e30d0428c43638a8e25c21adc35b06c526760338bfe88d7289c235499b80c2078a4ccc2d10c25265e0b382a4932b2fd44cac0790c91264e6d48993824a369a1b2cf7706cb0d947ba4991857626460b882be8c9319245fa446d837a11b24c7cbe1131f0ef44c7cc810c85263658e87408fe301ec3f8465597e6195632a898d9246241235aca830d6b2a3c15446a38d6a1a8a4c5c44b0571260624b898189460a9231cc07b0c7301f431cc0750c711bbe5a586ef84e62d4231cc6390ddf248c5fa46158552185630a86ee92ff2b745c64975941e18da377cb190ddd12b632987b6894312b4250c4a1054925c61a083fa92df0d1428c45dd8bba25be2f182ba92d32c8c154495b97d6256e216895b8f06256a20fc41f1189259e7d4896792de3e9a4afcf8912bf3e144afc86712bd258e58c8b5292c3107c4ad495f9f3e257e7cd895f9f6a257e7d8895f903221a640b88699fd621a67f4886990d2257e41b895fa09614b23c1c8cb0f0723643c1495d97fa25764688bea8fe31fc411d495b903a231249ec04517c123d65f688f58c1a249a444c5e710f70f545f947ff97ea1ffe4d988e68fbb19cc60043ff87fe3f923e9cf931f5d1f3e7c98faa8ebb3d9c7bd43eb9ece3e02177c3eb05dd0f8e1f187fe87db0fb43ee47539d8a1f721edcec507b50f061e08eaa877f0efc75543e587ca396a3a8ce411cb51d367208e608df3385c71443499c2e38ba156c2ad06910c7e18f8348827f04fc1f5c3eb0df31f4c1f6c7cf07db1d741e0c3ed07810d660af835887db1d4c1f2c75107cb0f943a643b183960ec21f2c6f907cb0ab41f6431b94122fda156c31b07c906d60da8bec816b0ab405a43dd855a0f7200ec2ad003921be156886e827f0ab409f43eb855a0faa3e9c2ad0fa51f3e15687ce8ebb0ab43ae43c1855a0f023a9c2ad0ea51d4615687508e9b0ab43a646f9855a1be21f6c2ad07d90f9615683e48adb0ab42b6431b855a0c6a43ac8f51669117e599893c86432ddc5ba431d8642117a00ec01d063921be00e8db087bb0f74437456d8ada36b205ac0b51b5921be05a8db2863702d418d47d58faa430a436c7d521810c4684a8310905b424c18845578aae4222296c82d211114ae295852c9047208c29648698a5640fa000cfbb0001206e7dd881a90cf3ee440d48659f1a3e8a42fcf8b1f4521767c68fa48017002c7b9480b80163dc23f7c80b1ee10fe63f783f88ffb1fbc3fe47eb8fd61ff2421cebb1da9210675d8ed681bf39ac06f47599cda037a2bcce6d0eb1006e00d8e5287d3006c72843df87be0fa218ec31d0af115b62b68d92816b02d46c9483da18a43221ddcccb077520ee66683ba8acb332c2b24839999a15922aac555210d153e2a790848a5b14b482048378a5a40ea260c4c120710ff61fe9036816b02d46bd401d816a00722b6c0b50ad91f5685a87d48e9f42cc3a74311a1360c42189d0990625155e8288556905b413c2ab452b9fde14aa411cfed0a5500067e8800090373f3c00044059f9a101240ccfcb0809100e7e48402902f3f1c20144019f8a1002406cfc308010ffe7e083fe80173d44005480b9e9e002a17ecf4d05f9200e7a582fc85eb3d2417a48019e8e0bd2177cf4505dd0b8e7a182ee827f04fc17147ff9e7e0b8a09fc13f1e810fe678c83f88ffb3c5c1fc43f79e2a0fda3fdcf1307ed0fd678883f48ff3) (q (ReplayFast.packedGroup 6 0x225c099caa5026705d4099cbe302672fdc099cb8702672e04099c28f026704cc0b1c5a902c72a0c0b1c94902c711840b1c24902c708c40b1c75f02c713c4423413397c604ce1c8813397c204ce5fb8133912e04ce2d08133948a04ce501813396ca04ce1248133849e04ce5f9813397d604ce4a681338e3a04ce4a88133808204ce03d8133930604ce057813397ea04ce19e8133879a04ce00f8133804e04ce26c8133870604ce3ba8133810204ce099816382c6138642784e1854a138639e84e189c22abe1758aaf831a0eb2552c39306690f2e3b983cb8ebe0aa206ccabd01b32b2406cc2a901b31d7c46140cf8796022a00cc0cf0033006406cc29f01b303641c34a37809228da0a6cbf3029b0f140a6c535029b14040a6c09b029b05341c645b7808616de02085b78b6e1efa540c8db020d0dee1bd8b8081b7036c342437b86f62a061c986fa940f2f8c503ca630c81154e46d855293cf05a41c249698ec20aa22b4cec915490e7e5f4839f91b60e7e15d839f8ad20a7a1bdc39306f72ff41bdc37b073f2b5c1cfcb87073f2a041cfcb5d073f2f8c1cfcbeb073f2fdc1cfca07073f095c1cfc66b073f225c1cfc769073f29bc1cfc853073f25441cfca61073f0b6c1cfc9e7073f27e41cfca4715050dee5fe837b97ee0dee1c9837b95020dee1cf837b97d20dee503837b91160dee58e837a873f2ff41cfcb87073f2d6c1cfcbf7073f2f8c1cfc39f12d32c744b4ca8312d327b44b4c9f912d328fc4b4ca6f12a10e7e5fe839f97c60e7e532839f97d60e7e12b839f85d60e7e10e839f8cd60e7e5c3839f84be0e7e537839f92a20e7e48d839f94c20e7e03d839f81a60e7e23e839f93220e7e11d839f83660a92109c70304250e4e5f6839387260e7e17f839f860e0e7e17b839f97d20e7e5f5839f873e25a64408969903a25a62458969970225a65c3896984e225a6147896997d225a6440896988ce25a64f88968873f0e7c1c946d387061b4e0b182a4873f2fb41cfcb81073f0bfc1cfcc53073f2e1c1cfc28f073f0e7c369cad70da72b74369cae10da71b4c5fa439f97ee0e7e5f4839f91160e7e4fa839e955b2d745c34a7197ea29c64d38a7087272e041c9cbed07272ff41c9c3010727295c1c9cbe907272c741c9c88b07272a0c1c9cb5307272a441c9ca8507271c2c1c9c393155b118c5fb470b97fa1c2e5ac870a95572c74555c88b16a52aa603a88f8954f0db4553c00913352a963ed8aa587e60b8a434c3eb10d33e74434cfb710d32064434c75d10d33e64434cfb310d12a8e2d08aa393f22a8e0838aa385422a8e00288da95432fdc550c45115431aec52f46f78ef22f82109c2130def1bdc54dc2db05412a5e5918b52952712d42e849299252233a519c04b1467131c08046d397da1b4e5fb86d394ae1b4e5f486d391161b4e23286d394661b4e49386d382ea1b4e50386d397fa1b4e18386d385ee1b4e3698bea94672fa4519c60514672ff4519c30114672c744f44835a06620d651990348c3f131c38743af906a187a0bfc17f075d2a3e06b829e951b2f8c546c0af151b02c4546c91b151b19d45f04a8b88d6123a503cbe9140f222c503cb1d140d2a26109866a95072d44541cc9716a92a065f68a8182ea0cd2369c6d310632a7c418c8f103111b4e5c386d396ca1b4e5fb86d397d21b4e5a586d394921b4e2d086d393f21b4e369883094ff2b0c53fcad7055127a65f489e9911627a64f48b50891b12344604a7d953e2fca537cb5b14dd281e5a98a0796a2281e5428a0793da281e4fc8a0694f70c045fe4a798b422d2a53bc88b14ef119451548f3925a24123adca990eb7222c3adca251455187e30f875a90eb23cc43ac8750581114635384518d760a8221cc451087106fe5ad81bf96b206fe23281bf90ee06fe43881bf837e29de11382a094eb2c841544a6b97fa29ae37a8a6b94d61d8a539ca6b054111b6125846c94e3248c4734a6f97ee29be3548a6f8d7e29be52f84f094db1904536c71d14db2f84536c07b0cd129ae2358a6b9636123a534cbf714d3269c534ca0312310eae5fb83ab93920eae4f682a086732fd419cc3ab06730e9c19cc33902b1299e14f8a6791b6299e12d82ba94cb2d745c34a6393da298e4fc876294c32fdc530c6f714c31c0c530c21314c30b4c530c2a114bf27b44e2428b85160aa20acc0cd02b3031c0acc15911b5297626f82a494b72b3452dcad114b72fd452dc23b14b701e452dc65914b31ae45f049e993d22fda52bc8c9170d27d64f689f593f227d252acbfd14ab0bdc5f54a5380f6294e33b8a538c662fd2528cbf714a3280c3674a4d815229362db88468a031424280c5010549292e0838a4b983a042a209c0d30827104c0834a4997ee29264f68a49969a29261188948948b2f8c522c9f9148b27b45224a4797222522522c2a1148b13c4522c84d148707244a84a4185e22faa51fc763147f2fac51fc2a1147f095c51fc6f70cd528f63818a3d8dee0a82385c28d0e1528e650a8462946f00e45ff4a35843e1d6a243c6ab090d28ae3e38a2b98f61f0224dcbe10937010424dc33d093701e424d425f97d6097e12f8a29842a0baa512cabd144b2b242324a1f89de2fd250ecbe1143b2f8c50ec6a7143b1c8450ec1c30c8528564388a15837e21da37dca1517d91bc637886fb8df6300250dc64d1801) (ReplayFast.packedGroup 6 0xc8c52ecbf714bb11f452eca5d16532f84594cb29165b280c48c4b298d922ca64d38b29889a2ca62f38b2997ea2ca63948b298a662ca62518b2980f22ca60c38b298c662ca60cd82a495cb246c572c71d15cb06b4572c24b0c8929765f18a5d94ba0e4256cc72915b314cc56cc4a31571299e2d98a6794ae2b9252ecbed14bb0c8c52ec47d14bb2f8c52ecbf714bb2fb452ec64114bb299c52ecbf514bb297456ccbfd15b30bdc56ccbeb15b31bfc56cc6f515b3191456cc91915b3113456cc5e715b314cc56cc4a315b3141456cc19915b308ec56cc6590d71297623e8a5d94ba2b665328bea94bb2f8c52eca6714bb2fd452eca5d15b32fdc56ccca515b3113456cc5e715b3252456cc44f15b31ca456cca2715b323dc56cc4510cb1299e3208a6797ee299e4d38a67929a299e0e58a6784962ca252ecbf714bb280c48c481580f223e20b1cbed02c704cc0b1c163102b20545c0499797c6265e33a89978d72246a40acbf3102b2b7440acacf102b183c40acae1102b2fd440ac4af102b0f24297416382c62e023bbc49b17e9115629784558a621156273845589b6265a1a9c77706a724cc1db41638266058e5f9816397da058e0b1835397fa0d4e301835388aa0d4e1a988158bea2faa1a9c13306a72fb41a9cbfd06a70e4c1a9c9f506a72f8c1a9c3530665119e57284668eb722d4424435385fe0d4e52d835397d20d4e3ba835288ab04cc22ac75b066506165f48185830a11560ac8455854a115612c82ba88a72fa4229c45508a7114c533475b97e61d6e099875b87261d6e4fa875b959a1d6e5fa875b97da1d6e24d875b82c61d6e5fe875b902a1d6e17f875b8eb62fa20b1c13302c70e4c0b1c33302c72fcc0b1c9f502c72fdc0b1cbed02c729940b1cbeb02c70bdc0b1433397da0cce307833293eb2fb44fac60f13eb24e44faca5d13eb2ff44fac2ff13eb27d45f44a5d8c1e29762578a5d97ee297623e8a5d8a5e29761ea8a5d923229763b38a5d95b229763078b2c94530104514ca5d06d5099e5f5826784ce28a252ec49d14bb12a452eca5d11ed205640a8b80958b0f24562c4ef0a5d20565f68815826620565f98815872620565938815902a2b165628b2f8c1e24e256cc89714892b165f18ac597ee2b161918ac5958a2b665868ad994b62b6652b8ad9929a2b660e58ad98eea2b665f48ad990fe2b6656c8b2f84922cbe5108b2f84962cbe2df8bfc95b313c44234ac5958a2b665f18ad988fa2b662578ad98a5e2b661ea8ad987922b661d88ad997ea2b6603d8ad98cee2b6656a8ad9847e2b6611d8ad997c22b6652b8ad988ee2b660cd8ad9836e2b665f48ad9854a2b6643f8ad985c22b664f882a8902b2fb440ac133102b205456cc60f127120565f6881597e620565938815826620561918815958a205640a8ad995922b6656a8ad995b22cba562cabd158b2b04562cac5165f2fd42e8c4af0ba120565f68815964e2056099881597e62056191881594ae20565f48815902a2cbe5fe8b2f962227d65fb89f588fa27d625789f58a5e27d61ea89f5923227d644589f4902b2fb440ac133102b0e4c40acb27102b2fcc40ac323102b2054597cb2d165f1dd4597cbe3165f2b34597cad1165f2c34597cbf5165f1fc4597c767165f072c597c49b165f114448d4a1b88562faa40acbed102b04cc40ac393102b2c9c40acbf7102b2fcc40ac323102b295c40acbe9102b119440acbe3102b21fc40acb2d102b205450dcc951437201c50dcacd14372c3450dc7c314372fd450dcaf314370ec450dc94d1437126c50dc667143728b450d4b2d97c62cb623e8b2d895e2cb62978b2d87aa2cb61e48b2d87622cb65fa8b2d80f62cb633b8b2d91f22f82594cbe3165319dc5944a3997d228e64458a3883d723240f5c2f103d5230e3b488c29653114448d48cd97e6233625788cc964f2b8c0994b21843a0baa57cc4f915f12bce5798bf6963f3ddc58fcc571ee92c267b08b09869e3d8a582c7630e35279602189e58cae27964f281009603225c4234aff9b522bfe3808da695fb1f2457ecb470f8918968198625a06a09f622a827d88a60a7a0f5c27d03d707ac312c62515f70a241544af989522be62a18af98366275a57bcd7515ef03546bb4301954a0c02067c049019d2bd67d48af598b63e9a579ca3112992bc6235894c86031dc43e1416385e2058e5f48163944a058e5fe81638602058e54c81639116058e58e8163942a058a035c21b00d701ac11f467b97ea19ee33d8a7095df3d84577c92d1ec513261c284c998aa1322576cbf715db11ac576c64512952bae24f82a489c3012c2704ae99932212213bc6dd04ef09dc2474ae79c4a2b9e1b68e2286c33ddc1b0c3611ee92b9643f8be8883f2fac20fc827083d2b8e5f68ae38c1e249a56fc46517d12b4e4728bf2918721fc461c8c315a71194565cc870f91188e4648b868acb0fcc2b2cfe90acb0b8c2b2c8170acb3dac2b2cfb30acb3dfc7cb43bb8aca0eee31183ba95771f1455dcc910f7d2ae60c382a4956f18d455bcc4102b92ad60ad8ab5984a055a559c7c9156732543e14ab182a22fd2557c41b17e52a9632b8aa580862a965f984e1883604021c9c39302650f3621e83cd88860a7a1c9cbed072705d41c9c60f124d0dee3e3876884fb07ac13e416388c62d5a099c37b02670e4c099cbed0267))) (q (ReplayFast.packedGroup 6 0x2754134c18f04d313f4134caa904d32f84134c30104d116261468589851e1cca134cbfd04d32fa4134cb1d04d31c2c134cb5704d31194134430181560c021bdc8db0b110c064ea830185e20c060c7830186820c060f5830186f60c062d0830196960c021bdc10106f7010c1bdc2cd0f850d065be834185260d0656080bb918202ee5fa80bb888e2d0a024cb4100932274024c0ab0093012405dca9901772b3c05dcad101771e6c05dcaa901771dd405dcbe101771edc05dcaa50177010c05dc101017716845a540499682012623e8049809202ee05d834195860d0656b834195ba0d065fa834186820dee25d837b97d20dee232837b90620dee404837b913a0dea1a0c33706830d0422e46798792062205dc04901770cdc05dc18f017702ec22e426997d209a65fe8269963a09a651c8bf6831f0c1c53d40bb88fa02ee55480bb97c202ee02480bb866e02ee5a080bb913a02ee05580bb8176063e25d818f8606063e182818f831e09a633c8269954a09a61ac8269800e09a6134899d8846267656a899d84de267611d899d97ea26760cc899d8a0a2676299899d879226761e8890486b32fac1accbe906b32e1c1acc28f06b311941acc96906b32cec1acc35908c125a6232896996ae25a63e18969964625a233cc89d0cf319e44cec269169519e65f58679913a0e365f4838d88fa0e36055838d970e0e36377838d96960e36147838d85520e3654f838d8d8e0e360c4838d88ca0e36168838d905e0e365f9838d8a1e0e361e9838d8a0a0e3643c838d94960e360d9838d81a20e364ce823a831f2fa40c7cbeb031f02ac0c7c5a1031f04040c7c043031f0e340c7c18f0cf32e1c33ccb3f0cf30a3c33cc4650c4d0e3623e838d800e0e36211838d95aa0e3611d838d97ea0e360cc838d8a0a0e36299838d87920e365f9838d94062fda0c7cbe9031f2fac0c7cb87031f063c1c6c28f071b2ce41c6c461071b11941acc82f10ed063e5c3818f96a6063e147818f96461b0a05dcbeb01772ff405dcb5d170d012623e80499682012644e80498156012619380498c1e0126302804997fa01260c7804995ba01265fa8049868201261ac804991b2012646880498d8a01265f48049970e01262d18049972601265cc804985d601263358049950601265a9804994ba01264a680498b42012605d8049896e01265f9804987aa01260838049820201260a18049828a012629a804980920e36048833886b320241acc89d123902ee05580bb956a02ee08c80bb8b4202ee08380bb81a602ee1e680bb80fa02ea1a0cbfd06832fac1a0cb5d170d063e302818f97fa063e307818f9682063e193818f88fa063e44e818f8156063e5b3818f831e0d0646c834191a20d06362834197d20d065c383418b460d065c9834197320d0612f834185d60d060fd834195060d065a9834194ba0d064a6834184360d06108834182460d0608883418b420d0625b834197e60d061ea8341820e0d0608083418a6a0d0646d8341946e0d0604d83418a020d061a0838c831f18140c7cbfd031f183c0c7cb41031f063c1acc89d06b32e1c1accb5106b32e444a4418f96ce063e23e818f9552063e5f0818f97ee063e302818f97fa063e307818f9682063e193818f913a063e055818f8b42063e501818f820e063e080818f97e6063e021818f801a063e024818f96d2063e1ac818f896e063e134818f88c2063e59c818f831e19e61688679970e19e64f486798b4619e65ae8679818e19e6069867985d619e60fd86798d0a19e610d8679842219e65ff8679878a19e60a686798a6a19e625986798a9a14021accbf306b311f41acc67906b3001c1acc42306b32b541accb5306b32cbc1acc23f06b32fd41accb1d06b3086c1acc21d06b30f241accbe906b30a941acc25706b3031c1acc35913952da61478b868cf3063c33ccb530cf3112c33ccb1d0cf32c6433cc39b0cf30aa433cc36d0cf12d9e3028b6797fa2d9e5f58b6796ba2e1a5a0c8f516812d7e32b8904867f0cfc5f94b47887e2d1e22288da8b13292c2c4c1070b13282c2c44b4380fa2ada5a0c1331683168c5c34ae9896e2ba20a8c44702a12bae2b0839a95d30624444cbf71113222448c4a6793da299e4fc8a6789e2299e1508a5b904e2132255c2310aa104ce0998b80872712ac575416389be058e10e823e8267058c099cbed026704cc1c9c39314b72b7452dcacf14b7183c52dcae114b72fd452dcbf714b72a4c52dc4b114b72fcc52dc5e714b7280c48c439397da0e4e0b1839382660e4e1c98a5b97ee296e2588a5b88fa296e3078a5b8bce296e50188fc834b069452dcae90b7527d625589f5893e10aa1c9c16307270e4c4fac13313eb2fcc4fac33313eb2d044facbed13eb2f8c4fac9f514b7296c533c1a114cf299c5f04b4197c62d060cf8b4193ea296a0b1c16317012cf63018bfc966f06cc59ac1990a092cbe10a8b2f8332091252ecbf714bb253452ecca51291058e0b18a5d97da29760998a5d94ba2cbe3078b2f965e24e2565cacb0f8d2cce5fe8b338aba2cce12c874a965f2fb4597cad7165f2b0c597c7ed165f230c597ca5717d129065208be8965b246c596c1ad0e392c9e5f18b278cea2c9e3208b2792362c9e125845094bb058c52ec39314bb2c9c52ec13314bb29741994b2990922ca6647884c94bb294452ecbed14bb) (q (ReplayFast.packedGroup 6 0xde0d48037815600de0248037806e0a46276829188920a46148829385260b0e25882c38a5e0b0e27082c397e60b0e22688fc852710945fb429185220a4e567829385220a4e2248293806e0a4e14982c380920b0e05582c389da0b0e56e82c397ea0b0e54982c3871a0b0e5f982c396962a7a148c049052306a4148c037052313b4148c0490523067c148c23b052301ec148c24305232aa4148cbe105230c04148cbf505231124148c33705230a4c148c0ab052313f4148c4e105231504148c4b105232fcc148c295052314bc148c92305233134148c2c305231134148c94705230a442a3c3370a8f063c2a3c5470b132fac2c4cbf30b1313b42c4cb7d0b132b542c4c8c50b131af42c4c7d90b131ad42c4cb570b130a0c49d454d85a214122a3c42517ed13f619b84fd89da13f618084fd97ea13f65be84fd95aa13f656084fd88ba13f65f584fd866e13f60cf84fd848613f60c784fd815613f627e85478dde151e15485478fb2151e462882489fb10945fb44498c1a00da0d4c19f0f3500de0248037815600de0d48037806e1126567844995c2112656e844997ea11261c68449889213f625884fd8a5e13f61e888fc889302ac224c049089306a4224c03708932b3c224cadd08932fd4224c38d08932b84224ca9308932fcc224c29308932d2c54f438d884a2fda182cb53060b329c5a84037835200de19b8037809200de0558037833e00de3cd8037970e00de27980378e5a00de22e8037847600de047803797d600de037803780ce00de5ae803797fa00de1828037889200de1c68037896200de29780378a6e00de04b803797fe00de01b84fd821613f6008820c889302ac224c42517ed0e360d4838d866e0e36024838d833e0e365c3838d89e60e3622e838d97d60e365ae838d97fa0e36182838d84760e36211838d8e5a0e36047838d91920e360c7838d85260e320d4c293035301240d4c0ab0353183c0d4c60503532fdc0d4cbfd035310940d4c1a908932fa4224cb1d16a106a602481a9815606a622481a9959e06a65fb81a9884a06a630281a997fa06a656e81a997ea06a630781a995c206a65a081a9864e06a614981a989fa06a65c381a98b4606a65ae81a9890606a65a881a997d606a625b81a9889606a658e81a9972206a612b81a9929606a614a81a9873606a617581a987a206a60d485478382151e0c3853489fb2e1c27ec48309fb2d4427ec5a309fb2d7427ec4b709fb112c27ecb1d09fb2e4427ecbeb09fb252c27ec25709fb0f4427ec39b09fb0aec27ec2eb09fb14d427ec29d09fb061c27ec54d038111265a08449864e11261498449809211260558449833e11265c3844989e6112630784498c0a11262d18449847611265fb844997fa112603e8449884a11265ae844997ea11265a8844997d6112658e8449972211265f484499296112612b8449934e11260fd844997e6112608c8449824628ca180c19f0f2d0b2e0b3839a85272d0444e40d195ae034656180d181a22b7a134cbf304d312dc56240bb97ee02ee2a080bb923202ee22680bb889202ee4d380bb8bce02ee2e680bb97ea02ee25180bb8db602ee0cc879680932d04024c049017702ec134c89d04d31834134c4ed04d309a4149ca9f05270624149cbf305270f24149cadd17e909a656b82698c1a09a619b82698bae09a6134829397d20a4e3b482938f8e0a4e5618464851b111c5fa42698bae09a63b482698f8e03460c780d1958607aa05dc04901772d0405dc89d017702ac05dc4fd01772aa405dcbe10177034405dca99017702ec134c27104d309a43db40bb815602ee02480bb81a202ee5a080bb8c1a02ee19b80bb81760a3654c828d90260a3627e828d95520a365f0828d85960a3653b8be88177063c05dc28d01770a4c05dc28f01772afc05dc70d01750b2e5a082cb80920b2e06882cb913a0b2e54c82cb89fa0b2e55482cb86022f82068c04901a302ac068c0d101af275406bc4fd01af108c06bcad501af035c165c23f05972fd4165c2cb0a8f111c0ae40d7800e035e4ea80d7831e035e30680d789fa035e5be80d78846035e56a80d78b4a035e11f80d797ea035e0cc80d7888e035e55b80d79182035e11180d7854a035e39480d78792035e1e880d797e6035e5fb80d7940623f2068c04901a32754068c18f01a31834068c4fd01a32d04068c89d01a302ac068c0d101af12ec06bc2f701af2fac06bc58901af2a7c06bc6c701af062406bcbf301af178c06bc50701af13fc06bca4b01af0f2406bcbf501af2b0406bca9f01af2fcc06bc4b701af2fa406bc46501af118406bc2d101af20bc06bc2a501af21e406bc54901af06cc06bc0d70a8f03142a3c5cd0a8f151c385c43f053d162605585899682162644e85898092162627e8589955216265f0858993aa1626068858985ee16263068589897616265f4858993aa16260c78589868216262328589859a16263e18269808609a6552826994f20402068c9d501a3063c068c60d01a313f4068c0ab01a32ff4068c26901a32a7c068c6c701a30624068cbf301a30254068c09701a3292c068c3d301a3017c068c70b01a32fa4068cb1d01a31624068c46501a31184068c87101a321dc068c0d1106320bc418cbff0e672fac399c0670e67086c11f470b819a1c2e5ff870b80ce1c2e11f870b80661c2e5a3815c84d3) (ReplayFast.packedGroup 6 0x14b641b852c971723345f0494184962506150894184622506114894096f32f245fb4b778f822dde64687c296eb20944244b7393da2dce4fc82a0948f291c5c34b7194062fda5b6c76317d52c165f18b0588a22c12584c175006d1de63bc8b098d722c265b68b099932211a351cb090d471a8c5f040a7814e0a7a296d04b0a592db63bc8b6d8d7221225b4cbf716d3280c48c4b6788d62ff24d4cea513533a9c4d4c9a916cf20a45f54b5f903e213a5a1c825109d0f7e30783de95a3269c568469d8f1a1a763c8869d8d3a11925a0d097168314a44164a95952a0eda4b5c96b12892cfe4cd8e22962b2a7c2d44afb83362bee10a824695eb0bc419b463980ea18e65f086398ee218e2577c46510f1109e5f58427903a109a56fc4650f852b662a08b8095a313a45fa4a0f953e283e5078b4a957f232c55fc8d1157f2fa455fc55d17f91cbe26e872e8d5b1ab45f14ab980f22f82554c633155308fc554c07114710e3611f838d83660e3250cc47d0a5d120604184809387157c4e1cbe31387114448d495f97ee257e38e895f965a2862434c50513851ede045894a8b0b12dc2c2c58516951d6602080b28d7b2fb435ec89d08151ad618386b585fe245a0c0c2450303060411d46618202198602187b687fb1ad41fec6bd10d104fe35a813f8d7a257a06fc6bd07f9013e330804f809e04fa00dc01b01bd15e600d87588adb006c2bc40b5809e02d21eec04f07b90fc6027856c869319841a442ad809e0ab200ec01d07e121be027886e90471af441142ef8cc20bbe02782ee87db19841f6c04f07d914ae35e852a8aaf1ad42ab46f98cc21be2296c6b50a59155635a85548a9f1ad42a748378d7a20da260c6bd09810f9602783e58cc20f921e0c04f078319841e04a8b8cc2386a53dc6611c3900be0178e368303060453dc08905490206040802683d7063c0f5c46503d707ac5f44a79913a1eda53bc7710f6d28e656c852e8997132c5fb4a1f959e287e568823a9433246450cc1cb1433253450cc9f913c527a623289e986da0e2a4e6cbe9139b15844e6c16b073526de44b89b797d226de58e840e933b2fcc4cec92316bd023e11d808f8486023e016808f811e2ffa4bec04312fb00fc3e04627831e189e313897d90f225f627a897d846e1d8a4bdcbe312f71d8c4a8497397da25ce447895892df01e4334496d896e25b658a844892d3112c4b4cb1d084125964b6896592ca300249dc05f146d24962ca8925887e173248fc8db020923f624c82a491e72ff4479cb1d12ad226e5f9889b8cae23ca240c1870901223624c8bf290d7141427648318d7220c63b888528e1713b4385c70b0a091e5e03d87978cfa08ea3a5c9a70e9726dc18b470d868e1c364928bf287533ea41d4c9731f4d05865fe81618bde05862f8816182c208f62c982a4811708f44a34031804200c61d4803180622ffa01ec3d3007b00f4045470b894a25ba36bc1930daf068c1524401923e233a1f4c80d07d310041f4c6c70f9d0f7e258852e86a325441a8c46d1291098e50f89cc84bb098c12ec25d17d5006e017801b87d2006e71d801b80360d467118351988e389200ec04f003b00741a8cdc306a337041a8c35107bd1b1e7de86c795ea3efa35ed0110d7b404c35eca0b17ed1ad684186b588fa4202017c02f0cc33844330c7751c25013e67a804f809e19865f986618cc233ca027ccf5009f013c679401b9c6a006a1efc86f07bd1a8e50c86a395de2fca05cc8a1017302e4351c7c10d472bec5a94185963a1e8a0acc18502b30564351c16b056d19265fa8649888e13f61e484fd89fa2fd230acf610c2b0d1c7b145e3868a06ee0dd85188a8f11942a342e985d22faa2c4c50517f9151e553839a89fb01dc32444f387aa2462234c8cb12390c063a58bfc83532f8405dc33d003d01264be804992f618fa01bc0370093012405dc0bb03532b440d4cacf03531e6c0d4c1a906032aa4180c77506032f84180c30108d312b449340bb817611a60248469806e11a64938469866e11a60c78469913611a6404891c8177012405dc0bb066d0e360cc83598e520d6655c8532868314cc1a0c4ff0dad035e3ec8242817700dc05dcbf701770e3405dc4f30177012405dca09017711a405dcbf7017700dc05dca0901770e3405dcae30177226c05dc0bb01af2ff406bc2f701af0bfc06bc18f01af00dc06bc0ab01af13cc06bc04901af2ba406bcaa901af2f8406bc65301af2fa406bc35901af0d0406bc0d712d10d66329835997d60d665f4835986b213f613884fd96ae13f65c384fd8f8613f659284fd96ca13f643584fd8d461bb2276c53309db316429b438d806e0e36024838d86020e365fb838d94120e36279838d95d22d2a05dc4f30177012405dc037017702ec1c64479895e2b12234c4b10893222429740bb97ee02ee50480bb860202ee2ed80bb95d202ee22480bb817611a65f98469895e11e2224cbf708932824224c44908d32fa4234cb1d16ad11264648b86871b00dc1c6c4f3071b01241c6c301071b2fdc1c6ca09071b2ba45a54301913e249a161c61517f9012601b80498c1a012630780498c0a01265fe804980920b0e01b82c3913e0b0e44682c3866a0b0e5f482c391922e1a149c8c105270724462429197fa0a4650a8a8a80932fdc024ca0900932524024c46900932e445c340378092))))) (q (q (q (ReplayFast.packedGroup 6 0x6924ccc8d913b1060e0c189988e331c645f1497392e62ff25fdcbfb17c52fbe5f78be28def02ac37b4c0f8c0612ea53bc89314ed279632f89e4951b02ac54645b7809616da552c653154924c64fc893094a719d452949dd90b62772256c89f095924863b9892092d72d844b54ab5956a2f8a3f8c7750fe10eee1dd8be0981b1afc467486b89d621aa497c73d05d50ede49783b6981727a43e34c0997922d2a603c9a7180f2fcc603c4af062d2cce5668b8095db269c5764a67970e299e5b28a6794ce2d2a57ecf9715fb3e6457ecafd1f212a2e4688ba68acb2c6c5ab43ef90de0fbe2b783ef87de1596545856597d2159676d856595ee15963ef8565816a15963fc8565863e15964008565869215960eb85659eda159672f85659f0615961e385659f36159675785659f6e15967648565903215963ed85658aca14aa482c22516a508864848221844224124b9c30d166517de5f685f7977225ca2eacbe10bab1ae42eac6570ba90f962f883e5989e17da00dc01b07cb210c1f2c01d07cb29ec1f2c02f07cb39341f2ce6707cb1d5c1f2ceb707cb3b441f2c7fd07cb1fbc1f2c86f07cb15bc1f2c3ef07cb2a2c1f2ce3307cb39241f2ce6307cb1d541f2ceb307cb3b341f2c7e707cb1fec1f2c80307cb3dbc1f2c86507cb0fc41f2c31f07cb0d241f2ce4507cb397c1f2c3c707cb3abc1f2cec907cb1f8c1f2c7f907cb20041f2cf6d07cb04fc1f2cf6b07cb0b8c1f2c3f307cb1f6c1f2c75307cb3b6c1f2ced907cb0efc1f2c72307cb2bdc1f24c05980a2fb254ac6b9152b19dc392492195aa24864908a948923288c2484c059026300e447840a97f71ae45fcc67712352fc60d08be08e8f1a8c3a3c74717e92fbe357891a97cf1d8c38e4be5953e2f965f98be597ee2f961ea8be597b60ec25ecca9f17b32fcc5ecc3d51231131665384c596a2131658e84c4977702bc5ddc0ab123518ee50c8bba826f18ec09bc13704752f362da8bcd8b462e225ddc52f1777171c5c04bb597da2ed64658916975f2a7c5d7c89d16952eae2258baa975b168c5c34bab8b462eae5c98ba697532fb45d4c89f08152e9e5fe8ba7860e10425d2cbed174b22145d1c8d9122d2e5e2498bf4972b2ff45cac411172b31c42f640e78202039e073810a96d32fa45b4c257172d11be5b4852e837706ec237c46f10f12da663885348def02bc37bc0a90def1bdc4234b338aba108257ecf8f15fb2c7c3ae4ae18a222ffa093cadd1709046e08d8126931b10144c6c52b131b3fa4201c8170807100c4c6c6c71f5910be542842e920f0d14152476b96361dae4f98b508e4f31243fb45dd83da0aa22a3c98d17d10f465f583d196ba2312161c5a305d508de277852e80a3014414f41d79c8a075e72381d79c76075e0e786f8837721dc0ddc23710f106760ba895e82b32ff40accbbb058503fe0b880ff82d6108207bcbe301ef18d407bc15b01ef1114342406596f200da01dc6a91389004e5f480138c1e004e5fe801385fe004e009803b901224e2009c01300772b3c01dcb7900772b7401dcae100772b5c01dcac30077225c01dc76900772fa401dcbfd0077157401dc2ff007700ec032c4b700cb12c4032c7c700cb0db45ca403b97ea00ee307803b8ba200ee297803b97e600ee1e88b688027004c01dcbe900772ff401dc55d00770bfc01dc60f00772b5c01dcac3007700ec032c54500cb1064032c59100cb128c032c49700cb03dc032c54700c903de5fe80f785fe03de30780f796f203de12c80f7966603de15280f78b4603de2c98b8680cb183c032cbfd00cb1574032c59100cb12bc032cbf300cb195c032c4b100cb12dc032c76b00cb0bfc032cafd00cb1f0c032c907127100ee5f4803b97fa00ee2ae803b85fe00ee567803b95c200ee56e803b97ea00ee5bc803b8076019622980658c1e019652e80658ba22fca01dcbe900772ff401dc2ff0077183c01dc6470077168c01dc03b00cb16545c3403b97d200ee5fe803b8aba00ee46d803b857600ee12d803b84b200ee14f803b89ae00ee20a803b894600ee2a1859080272fa4009cbfd00271574009c2ff0027183c009cadd00272fd4009cae100272f84009c1bb002702c4009c159002717bc009c4d70027191c009c5110027143c009c25900270674009c5dd002703fc009c39b0027031c009c0cd0027236c009c0870027020c009c0f70027043c009c58f002700ec009cbff00270194009415997c20566058815995c2056656e815997ea05660dd815997d205665fe81598aba056617f81598c1e05663938159966605662108159860205661cd81598576056628881598a1e05660ce815983ae056604381598106056606381598b1e056601d815997fe05660328159804205661a5815991b605660ac8ba381fa004a393cadd0e4f2fd4393c8cd0e4f2fa4393c55d0e4f0bfc393cb790e4f03fc393c45314b903fe2d180ff96f203fe56e80ff97ea03fe2a280ff869603fe20c80ff8e4e03fe2dc8b8681ef03dc07fc0ff0c8d077e0ef8bfe9077412441cc555211d005e5f080179076005e00b8838818b35d4062c0c51aed2e7e1f78a8a8377128c0ddc54303752e6e0ba871c972f236c15d434d97a62fda0ddc34d03752e563b48b95857a213a44dc9051137226c5c7c34f17c107560ea82a48a5b395c296c7d11ca914ae7f5852b8a56) (ReplayFast.packedGroup 6 0x1204028c0510bf1159e5f485679126159e15d86b4855f011c157c5fd055f00b4157cbe9055f1504157c893055f0a14157c287055f1524157c44b055f0abc2b3c68b0acf0c142b3cbf30acf26b42b3c5a10acf28342b3c1050acf01042b3c0430acf2a442b3cbe10acf2a9c2b3c7710acf1f242b3c4c50acf12044354047805a011e5f480478b6a011e44980478502011e14280478a96011e14380478a92011e3d1804797e6011e4308047989e011e2b38047857e011e4d680478b42011e46d8047808e1cae5fb872b91ca1cae060872b97c21cae3b8872b8d561cae429872b8e621cae413872b88522faa023cbe9008f313c023c2bf008f031c023c0cd008f224c023c68b008f17f4023c86b008f224c023c005008f12dc023c5fd008f1444023c505008f143c023cbf7008f27b4023c9f9008f0a84023c0470e571314395c7310e5730ac395c72b14ef2f8c53bc769042f13c44294047842e011e5ff8047808e29de275852e935b28245fb486197d22186449886187361ad23d1ca0317ed00b601687a397e61e8e2a087a397ee1e8e5018bae8de7168453b45f1950a2a5a262c8090e5503f654c8b52805b03f4016c5b5005b224c016c281005b0a14016c4c5005b00b42f8c5f10de7063c379c91d0de7202439545f185d617c646585f18c1a2efa016c4c5005b03f4016c541005b224c016c285005b0a1c016c5f1005b0244016c7a3005b2024016c5a5005b1834016c4eb005b2754016c02d0de71bcc430cbe510c326b4430c31b10c32d2c430cb5110c31ed4430c7af10c31bb4430c86110a52f9649d8be58b422f962aa8b4a8de7025c379c50f0de7062437947a3898a1e8e07e87a391261e8e48e87a3831e1e8e46c87a397fa1e8e2ff83368be313142f8c0fd0be316d42f8c5410be3224c2f8c2810be3152c2f8c2870be32f942f8c91d0be32fdc2f8c18f0be323642f8c8cb0be319ac2f8cbfd0be317fc2f8c9690be317c43d1c7a3186701445254be590262f96306886b89d613b2262c5b5098b224c262c281098b1524262c917098b2ed4262cbeb098b0c3c61b40fd898a03f65f980fd8a8203f644980fd937e03f62da80fd850203f614280fd8a9203f661b80fd865203f607e886b969621ae2c2886b953221ae275886b9112173a07ec89301fb26fc07ecc3701fb03f4435c8cb10d72474435c80910d71694435c17510d701ec435cbe310d71c74435ca6317ed03f644980fd937e03f661b80fd8cd603f607e886b963a21ae46c886b96a621ae48e886b896e21ae54c886b901221ae2d2886b8b9e21ae03d886b82722f9207ec9bf01fb224c07ecc3701fb21ac07ec68d186503ae40a8bf480a303f4028c0eb00a121ae5fe886b85d621ae4358bea98732d4c61cc8630f8d21ae10a886a986f301461bc917186f2ed461bc8d9186f2fac61bc2eb186f2ff461bc5fd186f10a461bcc33186f13ac61bc16709d913162628c3794062fda262c541098b224c262cb4b098b1614262c4c5186f2fdc61bc3b315a32b442f34c29859610a24dfc893137f30944dfcc29137d30d6413885294ef040453bc8e514ef012c53bc04314ef29dc5f04bbf866e245a49dca4b127724ec08048eb963a23ae5df8b50861f0c3c475c30711d72fa4475c8eb17f930ce5f58c3397fa30ce2cb8c338bfa30c612f8300985f1834617c72b185f13ac617c4810a6d17be3b485ee985b00fc0804c2b82ea103229cc4b70a73118429cc54d0a7130a61928c29912630a65df8c2992b230a66128c2997d630a64758c29861e2fa2613c6b9184f00fc5f04c25864a245a611c07b184701f4611c07918472f8c611ca59123530865608b8c8597120416546ad8b9e1ab62678bf683b725645f541d583b607521f7c07b07df01f41f7c6ad1235002e76d800b803a002e718800b805e002e724800b9cd2002e3ab800b9d6e002e768800b8fca002e3fd800b8af2002e421800b8fd6002e401800b80160fbe7b783ef90de0fbe2b783ef973e0fbe71683ef9c8a0fbe73283ef8eaa0fbe75983ef9d9a0fbe3ef83ef8ff20fbe40083ef9eda0fbe7c483ef90ba0fbe05a83ef863e0fbe37c83ef8e9a0fbe1e383ef9d5e0fbe76483ef8fb60fbe1f983ef85c60fbe7b583ef9f0a0fbe7d083ef90360fba60fcbd31709100635b840095c3143c570487b8cfa246a226c44d10f5307603e8632941b012c08240e98a0a03a618080e981d217c23eeca0d17ed19b633687dc98372ff460dc48f183732cc4a94c1997ee30665e786cf8d9e2fda0a7c07b029d30565fb8c15923230565688448829f053c48d4a95952a2f82087c2eb021f043c1764c119f22304658f8f8e96db067c319478997d61e265b2878885bf056c16fc2df047d02f612b866a814f02f405344679646119a551c797154719dc4aec1b117c119862ca86618b3a257230fc4ad0cc1015605580559496015602a861e816f105c05bc0b7154711044e84aa1964a2db253ec4fb17e925b6085896d81ce01422f7c0410bdf17bc53e40a18142131a2f7c03f0bdf010c3df43d5935e0f561ea8358847b17bc11ec5f1047b159c11e454f8a9e2a822aac96d12310c462aa831095431554848402f805e393a53dc02f1c99007600e8a7a84d709ac550c257109129be3538aa0818327b4551403b8d7e00ea00cc0c10031276665b8a6e90d717fc43541a5833e)) (q (ReplayFast.packedGroup 6 0x284c5f043a992ce0ea61d48a7594ea0a8254bc44d12312a1625b8a8595322b12197c0790c650c7622e832e826b0c7409a4a7794063022535cbc917ed29563578846941b2d0443649d184620a822eacbe10bab1dc42ea49ad97d626b640e89ad8ec613d249ed033127b124481a492d89de1c12383c70717d509ce13987c29203237456f48f1942e397a475cf8911d73e7c475cfa111d73e3c475cb1f1f0520ee41b883b898220ee825883a8ab7156c20848d397ee234e50284ca90f72d9443dcb5b14a921860cc88618366218615288618a0a218624b85368f47062c120477f925a2e3a398cfe30e6311347f0472b934e2fca234c80908d110be561842f95ae10be232842f96ee10be21787c88de70a5401646b5889a0f7a21bc4af086f13bc21b448d97d6123613b848d94d61232356c88312390e36226838d89de0e361c686328d1719dc53e461f97ee187e5e4894a846b08d430fca150541121e5f18487815e121a2fcc88711d505fe0bf83a68b43105c2d0c44313a10a3e5c0828f851e2e1a2cccbed0b33245c2cccbb50b33234c1cd458f8ee2163e3558c3487270e4c2c7c53d0a31152e44e861e816f152c05b45159efe145640b85159f3a3ec217dc2fb0b31119e5e98b80870f203c48e4053849a251a023c87b17c500b6023802d97c600b6016805397da014e0ba8052850f2fa4143c25508cd014e01688f4808f011c029c02d11e9011e0298047912e011e023828797ea0a1e016828797da0a1e2a0828797ee0a1e5e4828796960a1e2c2828795320a1e54f828791e2173a029c04700a72fd4029c02d00a72fb4029c28500a7152c029c28700a705d4029cb7100a71454029cbf300a717e4029c99700a72f84029c33d00a71a2c029c5a100a70104029c58f00a706a4029c10500a701ec029c053070f246c1c3c4f1070f00141c3c29f070f03c41c3468b94122fda2fccbf50bf32dc42fccbf30bf3126c2fcc6b90bf319642d2451593da2fda18bc93d0351011e016804797da011e3068047924e011e016804797da011e0ba8046833b26bc48c40478a82011e44b8047805a011e5f680478502011e14280478a96011e14380478bf2011e35780478d7e011e35480478d72011e5f0804797ee011e34580478b42011e655804793da011e501804789e2011e5f98047800a011e4728047808e067646d819d97d206760ce831797fa0c5e2358317963a0c5e4a6831796a60c5e25b8316833b225c0cecbf7033b1a2c0ceccab033b27b40cec4f1033b2fb40cec19d0a2b12dc28ac2af0a2b0c5c4af419d912e0676157819d8e3a067628a819d8abe06760ce86ad8efe19aa345cbf70d171a2c356cbc916951a2e5f6868b8c1a1a2e5e4868b89d62ba22fcc2850bf30abc48d456794062fca262cbc9071728245a5419d97ee067635f819d871606760ce84c59696131652484c59476131653184c589e213165f584c5849e0be21c5cbbd071732ac1c5cbfd07172d3c1c5c2ff07170bdc1c5caa117d10abe03d82af8cfa1692016c02d055f2f6c5fb42ab97fa0aae09682ab8b260c0214cc299118d0a9e5f482a787360a9e0e082a793361f1a010c0290043304c0104047820a011e020804797f62f82016c541005b224c016c285005b1524016c02d008f2fa4023c047054f2d2c153c585054f2d44153c44b054f2f64153ca99054f224c153c4eb054f173c153c6ad054f1314153c189054f14d4153c5fd054f1204153c8e9054f26645fe41db8f6e0a82028c3c517fd011e016804797d2011e2da80478a82011e44980478502011e2a58047850e011e023805180a2076e5fb81db9406076e4f681db93f2076e5f981db8de6076e4df81db9026076e34681db9856076e15d81db97c6076e46d81db800a076e27881db947e2402028ca0917ed011e0288047808e076e5fe81db805a076e5f481db8a82076e44981db8502076e14281db850e076e2a481db854e076e15f81db8576076e4c881db8896076e5a981db860a076e5f981db896e076e2d081db9126076e54881db954e076e5fb81db9412076e08281db941a076e02181db8082076e5f081db8ee2076e3e481db898a076e40481db985e076e21481da854f1684153c9bf054f041c153ca0917ed0146023805197fa0146016805197d201464498051850201462a58051850e014602882a7937e0a9e15382ab85560abe4cc82af855e0e2e5fb838b8b420e2e5f4838b8e560e2e5f5838b871623a2157ca0917ed04ae3cb8bf480a3011c028cbfd00a300b4028c5b500a30a04028c54b00a30a1c028c051025728245fb405197d20146028812b91b604ae2d0812b912604ae5fb812b8e5604aa028cbe900a3236c028c00500a31684028c89300a3038c028c05102570014095cbeb025719ac095c12b055f048c157cbf7055f2f8c157c9ed055f13c4480405192b201463be80518d6a2fda023c02d008f2fa4023c5b5008f224c023c281008f0a14023c54b008f0a1c023c549008f17f4023c04700a30abc028c56700a30a9c028c0510bf317e4345c5a10d17236c345c68b0e632fdc395ca030e570304395cbf30e57209c395c8e50e572f84395c7710e571aac429468b800a1a2e345872b97ee1ad64f686b593f217ca345c8930d1717f4345cc2b0d1705d4345c9590d171084345c481098917e65048bf680a30bac028c66b00a3) (q (ReplayFast.packedGroup 6 0x10c660e84318e8e10c60dc843198de10c65fb8431836210c60db8431909e10c62c584318aee10c6300843197fa10c65d2843188d610c615e843188622c7a637cbf518df13bc637c07718df2aa4637cbf718df1134637ca09123130266048bec98b7183c62dc175066d156e5fe855b8b2e156a608cbf7182328244e24bb996b62e1a27ec4fd17e91b8e5f686e397ba3012218cbf708631134218c3c9086310c4371ca0517e51556016884e860f0c1c2aacbf70aab28242aac6e30aab2ee42aac60d0aab322c2aac4eb0aab2f242aac555169515a64b28712860f2ee4183c175060d122662884898ad2313a183c3070911234e4698bf6860f2ee4183c175060d272617389c9811219aa469cbc513910c1e371830791ea0c1e37183078b960c1e5fb8307860e234e5dc88d38c1a234e5e988d391a630465f98c11895e3046504844897bf066c5efc21504892d7e5fb8b5f8bfa2d7e5ef8b5f97fa2d7e50489c8953701d43324433855210ce2198b5e862b0c545ff47079b4e1c1e60887078e0e2a6a5dccbed1773316c5dccbfd17732ee4637c6b718df1a94637cbf718df28244e24c6b800e0a9262dcbed18b7322c62dcc5b18d712dc635cbf718d72f4c635c8d318d72fcc635c4af18d728240ec4c5b8dc6316e1838c5b8bfa316e3598c5b97c2316e62d8c6b89d626a262dcbed18b72fdc62dcbd318b7322c62dc40b101126a603a89a99352316a406c80d18992836506873898d320046224c67940a319e4d38a4e98cb2f242494c639796318e0ec8c6393f61182604c809181130466d48c118236369a604cbed18132f2c20547d390021f4e76487d3988a1f4e3ed87d39f121f4e1f987d390ba1f4e1718c0887fb0ff43e9c3eb0fa730443e9cf9d0fa531861e38c5092c32fac4b0c8cb12c12d0e3af8b4298bf2ee462fcb5d170d31761808c5d8ab20a9262dc1030b59315e1718c4e886b202421a4c558852315661a8c558336091261ac429186b0a9461ac4db047d1b8e5fb86e397921b8a604cc4f027d2f56088815a973f1c1c6d347dd8ea20efa371c6a50dc71adc371cc8b0dc71acc371cbe10dc70c1c371c7dd0dc72fdc371c6e3173f28245cfc8df173f2e1c5cfc377173f2d445cfc4b7173f27445cfc94b173f113450c46e3860e1b8e46986e397e61b8e25786e38d4a1b8e35b86e399161b8e35986e397c21b8e3ee86e38dc62e7e5fe8b9f95e22e02010c02117c12bc623e8af195ba2bc629b8af18e76278e03a823a8dc72fdc371c46b0dc71b8c4f1c94d13c72e144f1c44d14311f765fb87dd97921f763ee89e397ee278e50489e3970e278e5a889e393a225223eecbf70fbb183c3eec6010fbb31b43eecbfd0fbb11fc3eec46b0fbb234c3eec6e30fbb27243eecbeb0fbb25343eecb850fbb1f744f1c44d13c711f44f1cadd13c71c244f1c53513c71b244f1c16913c701d460449a9836e08ea371cbf70dc72d6c371c6e313911f2e453884e8e6311943e5430797ee0c1e5ea83068b7f0bfc2dfcbe90b7f092c2df430795e20c1e64583078d6e0c1e3528307986a0c1e5fe8307860e1cc648b87308b7f09242df473197ee1cc64d787318d6e1cc6352873185fe1cc65f4873197ca1cc64a6873183961cc64f185be8c2b2a64262400b8e62002e4d4800b9bda002e30a800a80371cc400dc615003737b400dc9a900352bf630a8afc908737b45cf43fd8c2a0ff639883fc809f26a4027cded009d0ffe39883fe855b37b4156431f9bda0c7a405c61510151d7630a875c90471cc441142ef93520bbe6f682ee87d718541f543ed93520fb66f683ec8fdf18543f743c19bda0f064d483c0877f26a41df452d8a5a210e4d48842908326a4420c52d108131464d48eae989f18547b54c4d8e623f9a017c02f1ccd007600e8e32989700bc7344c4993523aca623c9a91d6d311630a8f6c988718547b74c418e623fa261fc7311fd530f600e8e30986f15044274c3597ee30d64d7851498673e6c619cf7f0fa73edc3e947079b521c1e4c98706985f14f4617c4a9185f0d14617c4f7185f06dc28c4c138bfe2ff24e8c24913a1302611d8c09836e10a2578caf117ed2f964a68be583962f9612482a0975f2afc5d7c42917d52bc65788baf97ba2ebe4d78baf94122462578cbed15e305d419a452b8922104228ac51517ed01ce038807380e60baa28acbc115e104fe398813f9f1204fe7c2813f9f4204fe7da813f903204fe000813f8a5604fe09f85159fd214566088514971f067c2154b7789622dde3078536967f15741cd4b1f890214d256fca03175d29ee34c8912906b131c0824637940618da2bccbf70af3410c2bcc8350af1263659f8e248fa73e5c2bcc7310af11d1e03e823e8d472f7448e43e98fa60fa22bccfb3131915b65f5856d823219aa03fc07f17d113262648bf28a5b00bc296c56d0a5b1a8c296cbeb0a5b15e4296c52d1cdd1a8e01786a3942e15b2017c01d005f00bc351ce310d471a8c3a3cbe90e8f29ec3a3c1cf1c751a8e00e86a3805e1a8e71887228c2b1d1c30acbf30c2b1a8c30ac61517e915b6733856c8ef71dec42342c397d60b0e23e82c389d60b0e27382c397120b0e21482c288ff11fc5f64aa184762a8611f8aa180e20d6253ac47d14eb13ec5c449ef80f206e200ec01d1bd911ce3b484728dc727bc15046158dc6185630a8be09427) (ReplayFast.packedGroup 6 0xc86501832197e60c862fe83218c0a0c86638832186420ee61dc88ee90eb272c21443b990260ee634c83b988ce0ee65c383b988fa0ee62d183b991620ee638283b98f320ee642783b997ca0ee649783b9889a0ee629a83b9894a0ee624c84288643280c190cbf306430bec190c89d064330ac190c28f06430c841dcc46106ab1d7c1aac84f06ab21d408043218b6e0402160c89d05832ff4160c60705831804160c5fd05831814160cc71058316a4160cb1505831254160ca8305831bbc160ca9905832fcc160c8ed05831ebc160c79905830d54160cb9505832fd4160c46705832e1c160cac105832434160c5a305831184160c1fd05830804160c9f105830b04190c3b906430c8459848ed913a133a43ac1ed097d1ec643a88ec80172ff4005cc7900171804005c5fd00171814005cbf70017410c005c56b00171ce4005d0bf001742c4005c86d00172d04005ca750017002c3d8cbed0f631af43d8c8090f632fac3d8c6250f631e743d8cbe10d551e7663e879d88fa119a312cb7306872d945c3400b9406002e7c8800b97e6002e105800b97d6002e5f6800b913a002e79c800b815e002e643800b8686002e58f800b8f5e002a1a1c0af0687280c1a1cbf306870bec1a1cbed068722741a1cb2b06872e1c1a1cb6506872dcc1a1c6ab06872f841a1c0410201002e1c0800b9012002e737800b97d6002e44e800b9686002e75f800b9e02002e6c7800b815e002e465800b963e002e5f4800b8eea002e3d8800b8f3a002e641800b8ee6002e57b800b9c76002e712800b97c2002e5c3800b80ea002e020800b851e002e533800b9156002e456800b8352002e00f800b8552002e6e1800b9cae002e6d4800b9f7a002e1a1800b8506002e312800b9eee002a643cbed190f2274643cb43190f280c643cbf3190f0bec643cc2b190f0a3c643c461190316dc0804c7d8362278a63dc6c118f71aac4e84c638202318e02187c294eb2ff453acc7914eb181453acbed14eb17f453acbf714eb29d42334b9587922e56277853494eb181453acbed14eb180453acc7114eb11f453aca75172b12dc5cac535172b113448c4a75913a2d2a1aac89d06ab07641aacb1506ab12dc1aacbf306ab2d0c1aac46106ab318c1aacb6306ab2fd41aac3c906ab29d423740f586aa03d607a8b948177010405d4c7997fa31e663c8c7b8c0a2fb263ccbf718f331e463dc89d18f7280c63dcbf318f72a6463dc81318f730ac63dc2fb18f702bc63dc1010b6d31e65fe8c7998f231ee3028bec98f32ff463cc60118f32a6463cc89d169531de5ae8b8c98eb04e41734c73935e2462637c09317fd316e2b788428bb311f45c045d3a066174e81a85d3927a174e2ec85d38ba6316e169845298230ca4608c03708cd30263628bfc835b06b4604c1af118d19ee5fa867b95ba19ea1cfcbeb073f0c341cfc66b073f15b41cfc123073d2c865f68b2191260e922cdc59b16412cae0ba8916963f213c58fc8a7170d2bfe0578aff8eea2bfe6418a1294672f945c346dd97fa1b7623586dc8d6f292c35bc0c3146513f60ba84fd89fa1ade5f686b797ee1ade63286b788ce1ade5c386b788fa1ade35b8aff88de2ad62268be492af2fb44abc8d912af21f448b492d8d562f82486c8df121b2e1c486c47d121b2744486c46f121b113430f44158076105603b8415815e10564a58415934e10565fa8415887a10562218415956a10565408415882a24365568bea91bb2b7460f46dd97fa1b7636e88dd92ae23765ad88dd96560a823dbc9230f6f1edc46ec90d11bb08a415048178d52205e35f87dd88d629723b5c4b70ed712d43b5c56703b11ade36086b797c21ade5c086b788fa2a6a342c6c50d0b1cf44274415882a1a1620c86848d6714dc359c47d08cd1a965dc82a08c4b1894352c003127913f65f684fd97b62fda155c11505550f8e46e873087b70f8c1edc7dd07b510c642184318ade10c61f384319b8610c657f80b486ef205c6204307863e1be20f3ca8703cf079c3df4077815e01de3578077860e01de5fa80778d6601de5f0807780ee0dde27e837786ee10c6223843182ea18d21bbc43106ef322c1bbc6b706ef1a941bbc92d06ef0ddc3b5cbfd0ed71dac58fc2a1163f2d6c5c3437788620dde496837799160dde27e83778d4a0dde35b837797ee0dde504837796a20dde1bb8b1f8c0a2c7e46f8b1f970e2c7e23e8b1f93a22c7e4ef861e925b2f245fb44fd886213f635984fd97c213f618384fd97ea13f664584fd925a13f658f84fd888e13f627484fd89fa30265f98a0e963f10c458fc92d163f322c58fc6b7163f1a9458fcbf7163f282458fcba516a124b65e58bec88631a94218c431125b2ff4496c6b7125b30246084431963e10c6359843197c210c6183843197ea10c603b84318d5e10c60578431886224b60ba863488632c7c218c30708632fd4218c447086324b4218c17508632c7c218c43118b70bdc62dcbeb18b70bfc62dcbe918b7207462dcc0918b7322c62dcb8118b700dc4274c0997922fda58fcb1f181310c4604cbed18131a64604cc8b122d2c7e5e58bec89cb0d2c272443188622c7e62d8b1e974b2e1c5d2c9d1129124be4978bea963f2f1c6024431860e10c635984318d4a10c635b8431991610c662d843197ea10c65f0843180ee10c65f68431979610c6604843189de)))) (q (q (ReplayFast.packedGroup 6 0xb8e35582e38d820b8e23582e396e6252215ac0af056b2e1c15acb5b056b225c15aca03056b0a4415acb1b056b2e4415ac415056b121c15ac35713b504f65f6813d912e04f609e891685232a7c148ca0316ad04f6057813d95be04f65f9813d823204f6541813d841604f617d813d93da04f6352813d8642040208ccb93170d00ee306803b8c1200ee005803b8b5e00ee2e0803b97da00ee44e803b976600ee1a9803b815e00ee08c803b8d7200ee2fb803b922e00ee5f0803b861e00ee382803b8d0a00ee0fd803b97ee00ee01d813d902e04f609e83f082332fb408cc89d0233002c08ccbb302330464148cbe905232364148cb1d0523130c148c5f9052326dc148c6210523082c148c46105231e94148cbf7052317f4148cb59052104665f681198b5e04662de81198b8604662e08119913a04660058119976604661a9811982320ad60b982b582de0ad659582b5881a0ad64df82b58bee0ad65fb82b590120ad638282b595be0ad634282b587ee0ad65f982b583f60ad613382b58ada0ad609182b5824a0ad609c82b5898e0ad611d82b592ae0ad600582b597660ad61a982b597da0ad640482b597ee0ad656f82b597e60ad610d82b584220ad660282b5913a0ad605782b5856a0b8e25b82e3829a0b8e51b82e38e86041215ac685056b2fdc15ac0af056b2d4c15acb4b056b112c15acb93056b2e8415ac94d056b2e3415ac2b505c72fd4171c97705c72514171c2e309fb2dcc27ecc7d12590ad622682b58b420ad64c282b591b60ad61d382b5856a13f619d84fd890221d208ccbed0233170c08cc89d0233002c08ccbb302330d4c08cc0af02331e0408cc1570233046427ec12509fb2fdc27ecadf09fb2fcc27ec4c709fb040427ec04109fb2f8427ec6ab09fb1b0427ec3b909fb11ac27ecb5b09fb251427ecb8d09fb054427ecbf509fb25dc4a643f9829a1d0a1fbc6e507ef04e417643f185f60fc65f983f1808204021f6c1b309650ee615083b996e61b9a1adcbf706b70bec1adc41b06b71cac4a5435397d60d4e005835396ba0d4e1a9835b8c1a2e1a1a9c00b06a72fac1a9cbed06a7227423f43218d560c860208be085c7120c171c79916e5002e5fe800b80160b8e3028bec8017002c5fb41d78852075e0eb82a485832a44160cad506a500f65f9803d808200f60d8803d80ea00f63dd803d848a00f6108803d858200f609f803d8a4600f6293803d89ce00f61c2803d98aa00f601e835a858305bc5ea41d78b3e0baa09fc1b113c5002e190800b9406002e5f9800b8416002e5fe800b8bfa002e638800b8c0a002e303800b801604fe160813f913a04fe1dc813f902604fe404813f9cde04fe486813f97ea04fe7de813f88ce04fe5c3813f8f3a04fe23e813f8b4604fe5f0813f827e075e6e181d78d4e075e48b81d78c4a075e5f281d78d32075e12f81d7889a075e23781d7894a075e24c81d78852075e61a81d782860b9a09fcbfd027f17f409fcad5027f181c09fc28f027f2b9c09fcbe1027f002c09fca17027f15ac09fc739027f42fc09fc601027f42c409fc86d027f2d0409fd043027f181409fcf39027f264c09fc1d7027f17c409fc2a9027f0eec09f401180222ffa09fc02f027f1d5c09fcc47027f30f409fc86f027f15bc09fc843027f38b409fce4b027f398c09fc755027f312409fced3027f210409fcd8f027f0fc409fc31f027f1be409fce47027f397c09fc3c7027f314409fcecf027f1f9c09fc3f9027f1fbc09fca03027f3e4409fcbf3027f082c09fc0af027f1aac09fcb73027f189409fc93d027f259c09fcf03027f1fec09fc803027f310c09fc865027f13f409fc02f027f1d5c09fcc47027f30f409fc86f027f15bc09fc843027f38b409fce4b027f398c09fc755027f312409fced3027f363c09fc3f1027f0c7c09fc6f9027f391c09fce5f027f0f1c09fcc51027f3b3c09fc7e7027f1fec09fc803027f310c09fc751027f0efc09fcecb027f1f8c09fc7f9027f200409fcc45027f04fc171cc4f05c70b8c1f6c3f307db1f6c1f6c3ed07ef2bdc76c41d797fa075e30381d78016075e50b81d7805e075e3ab81d7988e075e2fe81d795aa075e14781d795ce075e61e81d79326075e43781d78ade075e42181d79c5a075e72581d79cc6075e3aa81d79892075e76981d797c2075e42081d78ad6075e39c81d7a17e075e30081d7a162075e43681d79682075e50181d79f22075e30281d79e72075e6c781d797d2075e76d81d795ee075e3f281d7816a075e1fc81d7863e075e3f781d783ae0fde37c83f79cbe0fde1e383f798a20fde76783f78fbe0fde1fb85d39006174e62185d390ca174e76d85d39406174e5f985d3a086174e30285d39e72174e2fe85d38c0e174e05785d38d56174e5b985d38c4a174e2e98a6792ce299e7818a678ff2299e4008a67988a299e09f8a67989e299e1718a6787e6299e3ed8a679d96299e1df8a678ea213f671d84fd884a13f625a84fc921b13bc48641af835606be0d78872921b3074486c07d121b272c476c1b3092b066461a43b9913a102a01ec17300790c8619083b997fa0ee630383b98bfa0ee640983b998e20ee644e83b9892a0ee623383b988fa0ee629a83b9889a2462190cbfd0643181c190c6050643227420542c1913a0b065fe82c18c0e0b0600582c1815e0b0616083218416) (q (ReplayFast.packedGroup 6 0x2d94417c2a9105f1b0c417cb73105f20bc489c0431227000c489c87912272a3c0844875881621d648e8875831e21d247ec68d060117a656f8bf282fb11342ed417982fa05e60bc842087d7202435e431587d62bf2034c3e500d31084034c0690629179640986bc88a71794229c5e908a523ae5068bfc91232c3c1c6481b8332206e0d9881a8fa73b343e9ce5f0fa71fec3e9c7df0fa731843e9c4f90fa71fe43e9488589de221619d888583662216252851890fb0f2429d487582ea0cda1c5c8a1071521b61788a7a90bb150c42ec5050d65210e2658bf29083113448c483b84fa20ee001849090470bdc19b481b858e206e28286dc8c3f113430f4819970220665a5881988fa2ba240bc47d183d200e2838803966a10aa400c4a511f91eee49a87fe8eab14143aac7550549036e0ad80db81b618d2285ca9f0a172a145f945038a02140e5ff85038a16140a3cec76b0f3b113448c478197d61e065fe8781861a30c23b5c07d0ed713bc5504755893214c21ffc429048902ee05d8be081bf0ffc06f45579046155a1eccc4b07b100be0178754803b00747254757803a39221a4cc3d1c910ab61568348863f0c7c1a446f9855a1be2177c2ef189d10162028c3e85fb0bf462142f585ea31121ecc3d9188d1d563ab8c4687af0f5c62447518eaa31221f3c3e71085189e3138bea873f0e7c5f4472b8d9e30520ebc1d717d51b9e3008c5c8d8f224c3b5423d847a2ff2060ca090181189665586248d4f205c5fb4393822e0e4a074c0e917f90066006801885c72f5c17142e994120ba2161ca99058510d644884348d4b2b3450c440193fe1002165c113059516ae6018bec890f1aa4243428784a20a1a2d0c7750b5504f609e8bec830b183c0c2411d823a2faa071c41301c50f961f28bfc815b02b42d046978d3230920a8c15117c5185636089308c0f168c077446397fa118e5f4846391b2118e44e846388c6244a2bcc9f90d490a7634c829d93320a7614e82ba88c72c74231c89d08c717e4231cb5308c7118c2bcc7a5142912265f984899f2212261b08c3287e33b241f8ce4507e10f1e29683c7805e0f1e3ab83c7988e0f1e76883c78ffa0f1e3f783c7803a0f1e72483c79cc60f1e3aa83c798920f1e76683c78fce0f1e3fd83c790060f1e62183c78fbe0f1e3fc83c790020f1e62283c79f120f1e42e83c79f3e0f1e00083c7823e0f1e1b283c7931a0f1e7c183c79c5a0f1e7cd83c79c8a0f1e7db83c78af20f1e72f83c79f2e0f1e1e3848989123dfa281c503054917de45086148ba73e7c2e9c8eb1f21170640985c18d462fda2d7ca031699167e3ba859f833e1f0a171cbf705c72824171458d903230fa27cc8031885060603e81818476060627c818089ef08ec27bc4f7030115be5fb856f940a3062201c8850add0fa65f483e983820fa657582a486a7100c1a9c3e906a5162e2268382830b104c0c2c605030b2ff40c2c18517ed15be46c891c8a4f0c1c3a845238d2e2f8227ec7691601130e4fb89288003206c000c00109871b1c7da441596e62d42209c60708272ecc5fe440f973225321f8ce5f18c10d5e1b58be086a731041a9cc4d10750ac65f682b190fa0ac2190ca9116a50ba617d82e994062b4a005c00b00ed0b8e6398bf6858712dc161ca9f05872e545f942b595820ad656a82a8827b245409ecc93122d04665768bf681c7168c071c5af1711026e5f6809b90120e9201ec809185500ee154803b88c2258a005c03b0017002c01ecbb3007b00f404dc9d9170d00f65fb803d801600f65d9803d807600f601e809b8266026e2d1809b8076026e005809b97662e1a01ec00b007b00f404dcbe901372c7404dcbb3013700ec04dc8970137236404dc9b70137278404d403d801600f65d9803d86a600f601e80e388ba038e0ba80e3866a038e5fb80e3807a038e30780e38076038e01e80e38016038e5d980e386a6038e22e80e382ea038e44b80e3815e038e56f80e397e6038e20980e39822038e55680e3970e038e46f80e38b46038e5ad80e388fa038e38280e38f32038e42780e38772038e39e80e385a60ba201ec03b007b225c01ec00b007b2ecc01ecbed007b00f4071cbe901c72c74071c8d901c7103c071c9e101c72fdc04dc89701372e1c04dc28f01372d6c04dc46101372dcc5ab403d807600f65f6803d912e00f6005803d976600f61a9803d827a00f60b9803d82de00f6206803d937e00f6595803d8bee00f6602803d92ae00f65fb803d901200f615a803d8aee00f62c5803d8b1a00f6171803d823200f601e809b96ae026e3d7809b8d0a026e15d809b8736026e071809b819a026e08e809b81360b0e22685da81370e1404dc17701370b0c04dc5350137026c637411d823a0c8610d82ec807b002c01ecbb3007b0d4c01ec03b007b225c01ec0af007b082c01ec9ed007b1a9401ec6ab007b237c01ecbe1007b11f401ec03d06431c143cc42e397ee0b8e44b82e394060b8e5238290856b202415ac03b056b225c15ac00b056b2ecc15ac353056b02bc15acadf056b046415ac621056b2a0c15ac7af056b082c15ac2fb056b27b415ac6a5056b1aac15ac799056b00f45f0413d97ee04f601d813d801604f65d9813d86a604f6057813d970e04f65ad813d827a0ad62c682b5820e0ad608082b581a60ad615a82e397e60b8e02082e397c2) (ReplayFast.packedGroup 6 0xa26533828997ee0a2623e828991260a2614482ef94160bbe0ec82ef83122f62156cc7b17c10a2622b828993f60a265fa828995aa0a26560828995ce0a265668289a12e0a267de828980720a2653382898ede0a265f9828997ee0a2605d828997d60a2650b828993260a26781828988fa0a2644982899f220a2685882899cde0a264de82898e0a0a263cc828996e60a264b38289809e0a2623082898552037e5a980df8512318a027cbf7009f27e4027c799009f24f4027cb73009f213c027cebf009f14b4027c02f009f3b44027c7fd009f38ec027c349009f398c027c751009f3b34027c7e7009f1fec027c80b009f363c027c86f009f410c027c9f1009f07b4027cbe9009f3b6c027c101009f2bdc027c7df009f010c027c041009f02d4027c7f9009f1f0c027cbe1009f0eec027c3e7009f0bf4027c189009f277c027c5b3009f0ab4027c6f9009f2194027c371009f370c027ce45009f1d34027c867009f3dd4027c04f01bf0f0406fcc6101bf3e1c06fc75d01bf3b2c06fcf9f01bf1f3c06fc7db01bf3ed406fc3f301bf163406fc2ef01bf0bd406fcf8501bf0ff406fc31501bf3e6c06fcfb301bf3eb406fc37701bf203406fc83701bf130406fc0df0623412c188d0490623411c188c3110a9f153c4ffc31313ff1d3c4ffc7d513ff1ce43b349bd93f626f65fa89bd959a26f653389bd88fa26f644989bd8b0a26f631d89bc93f7299c4fdc76f13f72fcc4fdcbf713f7224c4fdc9fb13ff282c4ffca8503b127ee53389fb8ede27ee5f989fb8c92278e1e489e3958a278e098876a8c93224c324ca990c93204c324c5b7020102ee44980bb968602ee2e480bb941202ee50580ba8b9311f42e4c8930b9307642e4c6ef0b9311842e4c2b50b930a3c2e4cbf50b9319242e4c1510b930e445f040bb912602ee5a180bb88fa02ee05d85c997ea172656085c9856a172623085c996a6172614485c98202172602185c98e0a1f0a05dc89301772d0c05dc07d017702ec2e4c5230b9305442e4c3910b932f842e4c0410201148e4498523851e148e312852388c2076205dc7990177163c05dc77501751406426850195fe213a22bca6708af140422bcbf708af224c22bc76f08af2fcc22bcb8108af171c22bc4570a471b1c291c63b0a4727ec291c44d0a471724291ca0b12311056410841593c6105222bc03908af299c22bc76f08af2fcc22bc50108af281422bcbf708af2e0422bcb8d08af115c291cbeb0a47171c291c8930a472a3c291c52313ff27fc54ecbf5153b282c54ec9af12312a3e22e833693ff224c4ffca7b0b91148e03e89fe88af171c22bcbf708af224c22bca6708af2d8c22bcb6508af296c22bcb7308af161422bcb5108af148c22bc457151f2a6c547c3c9151f187c547cbe1151f2fd4547c61513a1296e2438a5a8a472fdc291c8930a471024291c8250a472134291c84f0a47320c291c523123129ee5fb8a7b975229ee2628a7b941229ee58989188b93012c080450188fa14065fb850191261406533850194f6140650585018b0a140628085c994ea1122280c8930a0300e4280ca670a032fdc280ca7b0a03282c280c6ef0a032d44280c1d90a0311f4280c5c90a031404547cb07123114065c38501851e140644985018b0a140654d85018c7614065f085018a02187a4ffc9ff0c6929ee23e8a7b912629ee5338a7b8ede29ee5f98a7b933e29ee4fd8a7b809604024cfca7b133f267c3cd4a7b97e629ee025810094eb224c53ac79b14eb2b3453ac5bb1561299e5e48bf680d314440344a0d955a2faa3b7c9270edd28162e48b8093ff16ec11d49e3964a278e41082a093b701d44edcbe113b701ec538498d83da26323b7cbf715bd140620e805d98f6211a01cc02d00730a1401ccbf700732f2401ccb81007311f401cc03700732fb401cc8930073276c01ccbf300731e6c01ccc7d007308ec01cc2430073307401cc9fb00732f8401cc067007301bc01ccbf50073185401cc03900bb282c40c4039805a00e65e48039970200e623e803989da00e65258039812200e63a2803997d600e610a80398ede00e628080398072017602e89e397fe278e28189e3812e278a4fdcbf713f728244fdc585089114060488501979214060168501970e14062d185018502140652585018e8a14065f5850183f6140610a85019276140604b85018a02278e098863a8e8b2f243a2cb870e8b2ab43a2cb650e8b163c3a2cbfd0e8b2dcc3a2c2a10e8b143c3a2cb510e8b2c943a249e1953216da4edcbf715bd276627d8b848f672a743d949b7885231d214dc29b11892406560890195aa24024cec11f13b11e863d081ba91d726745fa42d78b9a0b5e16b8242880f23ac20347398e72101a41ec83d080d14c629889b7936e14ba4ecc4db085526fe23e89bf856a26fe50c89bf848626fe16889bf894a0d624dbc4e70a0908b61168358931b0a2415a44ad8eea12b60cf84ad836212b62568be08a9b2f2c2a6cc5f0a9b27ec2a6cbfd0a9b153423047d985f62d2a2b5cc6b0fb1101e203856b882615aa1ecce6307b12616716801c92ef2b1c4bbcadb08c92106505884092c72fb44b1cc9308fd083e10789d0926313ac2e640c59aea03166bb80c5818a2a3a496c0ab125b2d1c525491380ce244e0ae891380661b92417ca0b105f2fa4417c5f1105f2e34417cb63105f))) (q (ReplayFast.packedGroup 6 0x2fe5b980bf890e03ca056cbcb015b11f4056c893015b0764574408f8202023e1bd808f86ea0fea00ccbf7003302b400cc2fb00332f2c00cc0370033040c00cc05d0033029400cc47d0033224c00cc039003313b400cc1db00332fd400ccad500332b0400cc08f003324b400cc44500332df400cc43f00332fa400cc463003317c400cc51100332cdc00cc50f00330aa400cc23b003326fc00cc2d10033019c00cc06f0033316400cc64b0033146400cc3750033042400cc019017f2ffc05fc0bf0193032414f408f8072023e081808f80ba023e5e5808f806e023e056808f83b6023e5fa808f9582023e56a808f88fa023e09f808f97c2023e382808f89da023e17d808f9126023e5c3808f855a023e1c0808f896e023e230808f93be023e168808f811e06ae5f481ab88c606ae23281ab903e06ae59b81ab8a0a06ae43981ab90a606ae11d81ab8a3206ae0d582cd80f6014e49a805380a62dca047c189011f0f4c047c3c5011f12dc047c101011f292c047c10d011f0dd4047c0c7011f023c166c1b3059b1534166c7330a05023e5e5808f970e023e2d1808f8966023e14a808f8a32023e04782cd941a0b361518300855b2f2c156cb87055b168c156c039055b040c156c055055b0174156c037055b02b4156c1db055b2fd4156cac1055b2b54156c47d055b04fc156cbe1055b1c14156c4ed055b27e4156c2fb055b224c156cb39055b07d4156cbe9055b118c156c5f1055b1194156c511055b2cdc156c2a9055b1b0c156c23b055b090c156c81f055b010c156c067055b01bc156c853055b0424156c745055b18a4156ca3517d507d659c81f5889607d64f681f585f607d65e581f5912607d608081f5808607d63e181f5931a07d642981f58d5607d631281f58af207d65f581f587da1e020edc88503b70f243b540ad97ee02b644980ad979602b637780ad807202b608180ad88fa02b602e80ad806e02b60ec80ad950a02b65fa80ad856a02b63af80ad85a202b625b80ad96a202b605681db89da076e50c81db827e076e1b981db8c3e076e5f081db8c2a076e0fa81db970e076e49681db97d2076e23181db8c96076e59b8518815b224c056c1d9015b12dc056cbcb015b1bbc056cb51015b00dc056c103015b0174056c47d015b00e4056c0ad03b72fd40edc2b503b70b440edc75f03b713b40edca1903b704fc0edc9df03b7187c0edcbe103b708c40edc61503b707d40edcb8703b724b40edcbe903b7118c0edc81f03b7192c0edcb3703b7214c0edc23b03b714640edc6ab03b701ec0edc93503b507d663d81f593a203ce4158852815b2f2c056c0ad01e72214079c3c901e7111c079c43d01e70a3c079ca8101e714e4231405d97960176449805d8c92017654c87d880ab015402ec10300bb2fdc02eca7500bb12d402eca1900bb109402ec44d00bb2f2c48c405580aa0176052805d820601765e5805d91260176079805d896a017650c805d83ea017617d805d96a20176377805c83eb040c0fac04b020103ce02580f3979603ce44980f3959a03ce55e80f397ea03ce21e80f38a0203ce35b80f397d203ce40f80f3933e03ce17d840880ab040c02acbf700ab012c02ac47d00ab2f2c02ac89300ab00e402ac70f00ab00dc02ac19f00ab109402ac29500ab076402acb5100ab0154079c4b701e703cc0faca7503eb1cb40fac4ed03eb28640fac20d03eb0dcc0fac1f5090103ce5e580f3887e03ce07982ad970e0ab65d582ad96421ee2052cbcb014b2b7c5fb405d889a017623e805d953601765f0805d97960176449805d814a01765fb805d9296017602e82ad97ea0ab656082ad8c2a0ab615a82ad883a0ab642382ad909e0ab63cc82ad98f60ab641282ad903e0ab623582ad970e0ab65f582ad97fa0ab62dc82ad8e7a0e7a02ecc1d00bb111c02ec77500bb01745c3420f9702083e5c6820f89d607a621685cc82072fcc081cbcb02072b7c5fb4039924e00e644980398072040e5fb810383d2040e081820f80ee083e423820f859a119a081ca67020707a4081cbf70207224c081c103041f2e04107ca0b041f171c107c1d9041f06245ec41038072040e53381038ede040e5f9810397ee040e22b810383d2040e5e681038512040e84b8103940a040e44981039f22040e85881039cde040e5c08103971a040e2e3810393c6040e5fa81039f7a040e177810397d6040e78181039326040e50b810389da040e3828103908e040e42781038f32040e39e81039226040e107810396e6040e4b3810396c2040e5ad810397fa040e28881038a1e040e027810384a6001e5f480078be2001e1548007800e040e16081038a0a040e0818be084a72fac129c10104a70c34129ca3704a70444335404f84a6013e573804e841f224c107c1d9041f2d44107c2ad041d0bd644982f58f320bd642382f586aa0bd610782f596e60bd65b082f588c20bd62db8100841f224c107c1d9041f2d44107c189041f277c107c461041f187c107c20f0c590ab644982ad8ebe0ab642382ad82020ab60c482ad80820ab6156861e85df224c177cb4305df296c177cb6305df2d94177c46105df2dcc5a5428991260a2654c828990260a265a582898b6e0a26505810083d32fdc0f4c89303d300e40f4ca6703d31dbc0f4cbf303d30a240f4c07703d328240f4c84703d321340f4c1e90b91) (q (ReplayFast.packedGroup 6 0x203c084cbd1021330ac0844125888e134a084cbd102132fdc084c5e102130e1c084c699066d040e3e583a481e72d9439a40df911e037e3b8884681af19145fb40c980820daa05dc7910177193455940ad911e02b63b880ad8cae1eca027cbd1009f2fdc027c9b51231006600c892680731cf45f54019912600660038019815e00660558019908e0066054801997c21dc2003c927000f00e4003c019000f001c027405580aa2e02047c46700ab07a45c6404f9796083a003c007009f2f2c027c893009f11f4027c04f00ab204c02ac31b00ab076402ac4b70891013e003804f80ee013e449804f809e0156423805588fa1c12027cbcb009f00dc5d44019800e00665e580198032013e5c0804f97ee013e2e5804f9412013e331804e8033001c00cc07700332f2c00cc893003302b400cc01900ab211c02ac75f00ab118402ac4c517ed00665e5801988fa006601b8019803201565048bf68033006402acbcb00ab224c02ac1d900ab12dc224404f9796013e449804f83b2013e25b844880332f2c00cc89314f5001e01c80078032001e00380499796083a003c055000f0bec003c049000f0064003c103000f2f2c003c893000f42c4003ce6f000f023c003cb81000f2e34003cbf7000f111c003c5cb000f1114003c5b9000f2b7c003c9f9000f2fd4003cfbd000f0a24003cf91000f425c003c705000f21ac003c84f000f1e64003cb73000f1c1c003cb61000f2d94003cb5b000f259c003cbeb000f3c0c003cbfd000f285c003c73d000f143c003c511000f013c003c00701772fac05dc30d0177047412940a5808202962db80a597c2029623080a5852e0552047c055011f0bec047c103011f012c080405d849a055202ac04900ab006402acbcb00ab224c02ac03900ab076402acb5100ab083c02aca9900ab12dc02acbcb00ab224c02acb8100ab2e3402acbf700ab172c02ac9df00ab1c1402ac94b00ab211c02acb9100ab31ec02acbfd00ab26a45f0404980320126081804997960126449804980720126024805585f601563878055970201565c68055841e015622380558b9601564968055888a01565fb8055887e01565fa8055827e0156382805597d201564fc805597c2015616080558a96015602a805d967201764ef805d82aa017614b805d849a0176232805d96e6017620a805d835e214a02acbcb00ab083c02acb8100ab172c02ac4ed00ab2fd402ac2c100ab2fa402acb5300ab2c7402acbfd00ab141c02acb3700ab08ec02ac24300ab01ec02ac05500bb2fac02ec42b00bb085402ec4a500bb146402ec7bb0a6101565f48055979601565c68055919601565b1805588ca20ba024c0190093040c024cbcb0093224c024c03900930764024cb51009312dc024ca8500932a64024cbf500932e04024cb8d0093083c024c5cb009324b4024cbf7009304fc024c705009314bc024cbe900932f84024c61f00931854024cc7b00930924024c41510a5006608180199796006644980198072006623e801980aa006600c8049811e01265fb804981ae012617d804980ba01265be80498b9a012605d80498e0a01265f58049909e01263cc80498b2e01265b9804997fa01265108049820201260218049808201265f080498b6601260ab80498c6a01260a88049824a0126211804997ea01264b58049928a012601d804983e2012202ec10300bb015402ec05d014b11f4052c019014b2fdc052c0d7014b13b4052c9ed014b0bec052c0a501933e44064cbcb0193224c064d0b1019339bc064c0bb01931c14064cbeb01933c0c064c79901930a3c064c0c9170d035e23e80d79796035e44980d783b2035e0c48bd8811f0064047c103011f0154047c05d011f425c047c0a5011f3e44047c47d011f2f2c047c893011f42c4047ce6f011f023c06bc2fb01af02b406bc0df01af111c06bcbf701af02ec06bc70501af2fd406bcfbd01af2fac06bcf0301af1e6406bc99301af285c06bcb7301af259c06bc04f01ad037e5fb80df8206037e02a80df80ba037e00c80df811e037e4f680df9796037e5c380df88fa037e17d80df815a037e27680df814a037e7c880df9126037e85880df9cde037e05d80df8e0a037e5f580df9e06037e3cc80c99326032650b80c996e603262bc80c9849a03265fe80c99f52032628380c9817e03265fa80c99f7a032606480d788c2035e06f82b481930bec064d097009d02fe03e80bf91ee2b12056cac1015b0a34147408f88fa023e5e5808f9126023e0ec8ae880a7288c029ca2100a71044029c30d17f90066081801980aa006602e801988fa00665e580199126006601c8019806e006600c805397ee014e056805385f6014e2768053827e014e382805383b6014e5f0805397ea014e56a805380a6023e2e6808f817e023e04780c997d2032623180c98be203262cb80c9966e03265f580c981ae256a047cbf7011f0404047c08f01930dec064ca1901930de41fd40bf8cc223a2029cbf500a711f4029c4ed00a72fdc029cbcb00a7224c029cb8700a7168c029c0bf00a72fa4029c46300a717c4029cb3700a70ad4029c9bf00a708ec029c2d100a7207c029c44d00a73164029c07b00a71414029c85300a71464029c48700a502fe56080bf85f602fe5fb80bf88fa02fe5e580bf912602fe0fa80bf870202fe23080bf831202fe04780bf800a) (ReplayFast.packedGroup 6 0x874070c21101c328e4070c98101c300d4070c1570a6d02ae05780ab81562932018c0c700632f4c018c63b00632344018cbfd00632afc018c699006303d4018c8db00631514018c53f00630384018c6b30063143c018cb870063168c01842fd97ee0bf65e9887482ab12bc0aacbf302ab128c0aac49702ab2fdc0aac8f702ab0bf40aacc5502ab11f40aac4eb02ab13bc0aac43702ab2f840aac81702ab1aac0aa428b89d6205a0aac1550517093432241ef97e607be03d81ef80fa07be03a81ef97ea07be5f081ef934e07be32b81ef924607be53881ef8f8607be31f81ef921207be56081ef83de0a2a17ec4a305fb125c17ec4af05fb12dc17ec8f705fb315417ec4ef05fb10dc17ec8eb17c10bee03e82fb97ea0bee03a82fb97c20bee03d82fb8c8a0bee4d382fb93b60bee32b82fb92460bee48082fb8c7e0bee4a382fb8c322592177c1b718a90b5626582d597ea0b362778448841f13ac107c44d0a5d07d603e81f597ea07d656089da83cf2fd40f3cacb03cf079c0fac9db03eb1e1c15a41af80ea06be39f863881ab2fdc06aca0901a903ce11c80f3851e06ba06acbf701ab01dc06acbd301ab012406ac2d501ab12dc06ac4af01ab125c06ac4a301ab10d406acbf301ab197c06ac63901ab1bb406ac0d501e72cac079c13d01e72efc079c79d01e72fd4079c9a701e71004079c92101e7319c079c65501e711b4079cbe101e73154079cbeb01e703cc0facbe903eb303c0fac62303eb23240facbfd03eb1b940fac41f08d5035616a80d5895e03565f980d58cbe035603b80d58dda035621a80d58c72035634c80d581aa07d642381f590a607d60fa820f90ae083e5f5820f859a2fa206ac69901ab128c06ac49701ab1dd406ac20f01ab2fac06ac8cb01ab234406acabf01ab2fa406ac1e901ab0354177c51d05df021415d42e388c22d5a16acbf705ab2f4c16ac04905ab112416ac47d05ab13ac23342d1836630d2166c0d501510ab61a38bf2851b2fcc146c045051b0cf44dc4289835e0a26382828996b20a2623e838e84a726844a64055856a015211cc4eb0e0908ce0f88233820208ce47282338086263a107c775041f1dc4107c48507fd07d625781f597e607d632f81f580ee07d631c81f5894607d624b81f5892a0ffa0f4c4a303d326040f4c30103d3136c3d141d98fb607663a981d99db607661df81d98e46149a079c0f30d9506be3af81af8ee206be3b981af8e0a06be5f081af855206be27381af80ea06be1708c5480d32ff4034c0690e8500c65fe8031911e00c634c8031914e00c62108031909e00c628880318a3e00c63ba80318ee200c601882408093224c0244157812e1d0a0a1c491129501265e880498092050e4098c2a81532afc45d4049809202a65e880a997ee02a60a180a98c6e02a65f980a9902602a62fb80a9953202a605580a98b5202a62db815680930124054cbf70153050c054c0190153002c054cbd1015318dc054cbf30153211c054c5f70153204c054c77101532a64054c9e101532f84054c5a9015302a40abca0b02010516604891682872f440a1c813028730140a1c91d02871a640a1c60f066d050636084c2824b0d0c32241098476042627383fe81cf066c073c1b70549038e3ba80e3833e214202ec9ef17c1015602e8b8c80931da4024c8930093203c024cbd1009330ac024cbd100932b3c024c109009306bc024cbf70093012402ac0e300ab224c02ac63700ab2fcc02ac80f00ab039c02ac055024b04940a0c8df02832e340a0cbf5028311140a0c43f02832d8c0a0c2e3028327840a0c14102871fdc0a1c07b028725b40ad41418f9a0506459814188120506427814194161df202ac0e700ab038c02ac0550c69039e02480e797ee039e44980e7959e039e40780e797a2039e35180e78282039e0f487f680ab2f4402acacf00ab06bc02acbf700ab012402ac0e700ab224c02ac80f00ab01ec02ac07d00ab08e402ac7f700ab2fd402ac49300ab25fc02ac055028722cc2aa40e798ee039e60988de81c7224c37b404997a201264498049901e0126615804983ea01260d7804997d6012622e804997a20126449804997ee01265678049901e012646f8049971a01262d1804981ce01260a1804981c601260a080498e4e01261738049828a01220a0c1090283224c0a0cbf702831c5c0a0c6750283211c0a0cbe102830ba40a0ca9903b1012644980498e4e0126497804985d60126427804985020122071cbeb01c7002c071c5c301c7038c0a0c5bd0283211c0a0c15d028308bc0a0c2d50529039e5e880e78212039e56780e797d6039e0fa80e7901e039e5fb80e7971a039e2d180e791be039e0d780e788ba039e44980e78c6e039e5f980e782ae039e0a080e78c6a039e07b80e7888e039e5fa80e785c6039e4f080e682832e340a0c5a3028107d644986f683d322ac5c64143835e050e5f5814388ba050e5678143901e050e5e8814380f6050e03e8143828607a639381e997ea07a630382e681c7002c071c0e303d324bc42941af912606be40781af97a210320a0c1af028305040f4c23305cd06be5c681af8b4606be31a81af846606be11c81af925e06be17581af80aa06ae140884e82af002c0abc5c302af214c0abc63502af08cc49741098212055e307815797a2055e4498157901e102a084c8930213)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4029c17300a72fa4029c69900a702ac029cbf700a72f4c029c04900a70214029c07500a701f4029c06700a704e4029cbe100a72fd4029c77100a7036c029c06900a72fac029c97100a7014c070c55d01c31154070cbfd01c31134070c68501c31d9c070c1cb01c32534070c2ed01c31ef4070cb9901c308ac070c6d50965014e5e980538b22014e31d80538c2a014e226805380a603860e880e18a82038642e8bfc80d32f4c034c0db00d31dc4034cbe900d31a64034cabf00d32344034c58f00d31644034c63b00d30384034ca6900d31134034c0cd00d32fcc034c91900d30f14034c62500d316d403440db9416036e20d8842810b2fa4042cbf7010b2f4c042c049010b021406dcbeb01b703cc06dc0db01f3157407cc56101f32ff407cc10901f30bbc07ccbe101f32f4c07cc0f501f31e6407cc84701f31b0407240f5821203d60cc82d081cb234c072c46b01cb27b4072c94d01cb083c2bc40db8092036e5fb80db97a6036e07980db81b603962c880e58c76039622680e5923203964a680e593f2039607280f597fa03d623580f5973203d636a879881cb0124072cbf701cb2f4c072c0db01cb1644072c63b01cb1134072c91901cb280c072cbf301cb2b14072cbf501cb27e4072c0f301cb02a4072cbe101cb014c072c54101cb2cbc42e4053929a014e0e580538f32014e3de805397ca014e02980e58b6a2e1a070c68701c306ac15d40db9416036e20d80db85aa2fca042cbf7010b2f4c042c049010b2afc042c8d1010b2ff4042c08501b7164406dc63b01b7113406dc91901b7253406dca0301b727e406dcbf301b72b1406dcbf501b702a406dcbe101b7163c06dc49101b7189406dc5b5151502a65fb80a997a602a602480a9935202a657880f48127163c049cc7d17c10216468808597fa021655f80858062021617e80858d320216055808597ee02165e980858092021650580858836021607c808581ca02165f980858152021628e8085857602162658085810a024e5fa80938a62024e23a8093889a024e28380938126036e42780db84f60602049c77501271dc4049c7af01271eb4049c89b003d00c65fb803197a600c6018809397d6024e07980938126036e25b80db895e036e25880db97e6036e06080db80fa036e0f780db8846276a060c4a30183125c060c155018330d4060cb2f108d024e024809397ee024e5e980938062024e5f580938156024e079809397d2024e06a8093862a024e0838093819a024e06380938202024e02180938d32024e06d809380f6024e03a809380fa024e033809380de024e04980c197c203065fa80c197e6030627080c181c203062ae80c197fa03060c180c183a2030606081578c2a055e235815683a318ec0e8c44d03a325340e8c1cb03a31d9c0e8cb9903a31b543de40c18896030605580c18582030630a80c181822d5a0c1cbe103071aac0c1c8530307074432140c193da03062bc80c188d60306060818389d6060e4358183968e060e2e6818386c6060a070cbe901c31644070c63b01c30f14070c4f301c31d0c070cb4501c31f0c070c1dd01c32774070c39b01c3095c42740db8092036e5fb80db97a6036e17e80db8062036e5f580db8156036e07980db81aa036e5f480db862a036e08380db8202036e40280db8d32036e06d80e18ac2038615180e18212038608e80e185de0386070825997c2096647685b281b72fdc06dc0ab01b72fac06dcbe901b7035406dc10701b7034c06dc10101b7010c06dcbd301b7012406dc59101b718ec06dc0db04b309641a3cbf3068f13841a3cac5068f01041a3c4f3068f2fd41a3cbe1068f2d141a3c2c1068f16cc1a3c831068f1f0c1a3c543068f2a9c4ee4259889a096634c82599406096654f825986fa09661488259949e0966485825983ca09665d082598462096614187b0806302ac018c31500632fa4018cbf700630124018c03104b301d412cc07d04b32f8412ccbf504b31dc412cc58f04b309641a1c4b7068712bc1a1c4b106872fcc155c92103dd096655f825997a609662c882598c76096630a8259889a09665f28259923209665c382598a7e0302018c8d100632afc018c0ab00630354018cbe900630c54018c1010063010c018c10700631a64018cbf700632f4c018c049006300c412cc4b704b312c412cc4a304b308e412cc7c304b307a412cc06104b3266c12cc30104b30aac5d641e997fa07a65f481e9874207a61cd81e9909e07a612c81e984f607a211cc775047308e41a1c5d90637090418dc1e90637022418dc083073500c655f803197a600c62c880318c7600c62268031806a00c6018831b92320c6e501831b94c60c6e5f9831b958a0c6e020831b952a2fd218ac049062b2fdc18acbd3062b282c18ac41b062b2fcc18ac4cb062b2fd418ac4ef062b01f418ac84115510c4625b831189621efa0abcbd302af2d140abc61f02af14bc0abca1901eb13ac5c0409380ea024e5f080938ee2024e037809380fa024e5f580938d32024e5fb809397a6024e0248093835e024e4ed80938282024e355809388fa024e50c80938a6e024e04b809397fe024e10880938a22024e04980f58a2e03d65fe80f58d0a03d623580f585d603d62ef839a81c3034c070cbeb01c32f4c070c0f701c32e1c070c46701c3168c070c47d01c3099c070c23f01c3) (ReplayFast.packedGroup 6 0x3864c080e18a4203865f080e18d7203865f980e18316038611180e18c6a03860ad80e187a2038646380e1823603861f280e1888a038207bcbf701ef01a4382408b811a022e483801e810b0214045c07b01172fa4045cbf701172f4c045c03101172cac045c0ab01170354045c049011701a4045c075011701f4045c067011701bc045c0f9011714bc045c53701172f84045c70501171134045c09701172a94045c1830117022c07bc74301ef025407bc33711d103ce17580f3925e03ce13d884e81172fd4045ca4b0117041c045cbf30117282c045c35b011705043db408597ee02165e9808580620216042808b90122472042cbe9010b2fdc042cbd3010b00c4042cb2b010b02ac042c0d5010b0124042c069010b0214045c08b01e7128c079c0c101e72fac079c23b01e708fc079caa101e701c4079c44d01e72604079c22301e703cc07bcbfd01ef2ab407bcb5d01ef230407bcab701ef2d1c07bc10701ef282c48c40f397ee03ce5e980f3806203ce59580f397d203ce25d88e881c3163c070c14101c304940a1408b810a022e5fb808b97d2022e5e9808b8062022e595808b806601b65f5806d95ea23a2019c04900672fdc019c069006714dc019c23f00670244019c52f0067025c019cbd3006700c4019cb2b006702ac019c0d50067022c019cbf30067292c019c3d3006701b4019c74300672f84019c03301c3056c070c15d01c3245c070c5b301c32d1c070cbbf01c32c241b3408b8092022e5fb808b80d2022e11f808b88ee022e11d808b97a6022e018808b9656022e055808b8a6e022e06a808b811603865fe80e1955a03865ae80e1971a038607080f397ea03ce0a880f3922e03ce35380f39612211a070cbfd01c301c4070cbf701c32f4c070cb2b01c302ac070c92101c30384079cb4301e72094079c7d701e706c4079c36f01e70f44079c5d501ed03865fe80e196ba03865e980e1856a038630980e185c2038613b80e18c3a038607380e1854a038611880e1944203865f080e183661ef2045c4bb11d102165fb808580d21c12036c41b11c100c65fb803197a600c602480318d3200c6018806d919601b65f5806d80da0216042808b807a022e09c808b828e022e079808b80d2022e03a808b81f2022e5f0808b8a5e022e226808b814a022e173808b8ce2022e335808b8456022e427808b90a6022e140808b85ae022e355808b8d8228ca042c08b010b202404240a58b460382045c04901172fdc045c06d011703e4045c0ab011700c4045c8cb011701f4045cbf50117030c045c06901172364045cbfd01172354045c8d701170354045cbd301170294045c8110117022c08040f980ea03e65f080f98ee203e603e80f986862fd2045c07b011701d4045cbe101171dc4045c0ab011701f4045caa50117060c045cbf5011714bc045c53701171134045c44901172534045c0f901171384045cbf30117248c045c08b0c8903e603a80f997c203e63b880f997d603e603e80f980f603e617d80f997e603e61ba80f981f2054e4018153966e054e2a184bc81f32f8407cc77101f3213c07cc85501f32f8407cc77101f3211c07cc6c101f31e6407cc9f101f32fd407cc44d01f303e40a9c63102a719340a9c94702a725940a9c1cb054103e65f080f98f8603e607c815397e6054e5a284f281f32fd407cc90114e1029605580a58062029603680a580fa02965fa80a58186029603a80a597c202963b880a5809202965fb80a580d2029646c80a597fa029606a80a597a6029655280a58622029605580a58202029608380a5801a029603a80a597c2029655280a58ee2029603e80a597ea029603380a580f6029629780a5806a029622680a5818e029606580a5814a03e627080f997e603e60fa80f9924203e649180f987c603e623280f98e6203e631f80f983e203e659d8872814b02ac052c075014b2f84052caa5014b1dc4052c07d014b2fd4052c1e7014b2aec052c7c9014b2fcc052c275014b1e1c052c2b5014b02945c640c397ee030e5e980da80db00c4036c8d900db2ff4036c8cb00db2fac036c69900db2fdc036cbd300db0124036c06d018700f4061c0f3018701a4061c23f018708ec061c21d01870854061c86101872604061c5310187213c061c7990187211c061c9a9018714dc061c44d01872f84061c505018716cc061c6c10187052c061c0c301f304ec07ccbe501f319c4070c783170d030e0a980c385ba030e4988a32806b14bc01ac537006b00d4570406d80da030e404808597ee02165e9887480db2fdc036c0ab00db00c4036c8cb00db2fac036c04900db01a4036c8d900db2ff4036c69900db2f4c036c70500db08fc036c23b00db0304036c21d00db2184036c52f00db26a4036c79900db211c036c44d00db2f84036c6b900db1b04036c94d00db2f94036c49100db2e1c036c55b01ed014e06980538186014e5a38053879a2e5a018c03100a7202417e403197ee00c603480318062014e25b8053895e014e258805397e6014e029806d80fa01b6382806d85562fd2029c03100a7125c029cbf700a701a4029c05300db23dc5f540538062014e024805397ee014e03480538d32014e5e98053957e014e46880538472014a034c47d00d313ac233405383d2014e25180538636014e03680539302014e18080538db6014e0c585248063)) (q (ReplayFast.packedGroup 6 0x363cc800d909e0036296800d91460036452800d914e00363f5800d9cae00366d4800d971a0036610800d8fde0036017800d816a003656a800d856a0036573800d88c20036768800d8dde00364c2800d9c5a00361c0800d8fca00364fc800d9cc600361d4800d850600363fd800d927a00363a8800d9eee003627c800d9d9a003642f800d9f0e00363ef800d90ce00367cf800d8ff200367da800d98d200362c6800d9f0600367cd800d9f6200361bb800d906e0036825800d8aae00365a0800d8faa00363a7800d8626003641c800da0920036260800d901a00367d6800d9f2e00367bf800d98ae00361f9800d8fb60036764800d98c2003672f800d9c8a0036723800d9c760036183800d896a00366e1800d82920032033c50f00cf1444033cb3700cf00b4033c23b00cf2494033c29500cf019c048c25b012328dc048c743106902165fb808597a602160048085815602160038085965602165c380859032021645380858c4a0216049884e80df0024037cbf700df2f4c037cadf00df2fcc037c0ab00df0124037c06900df017c037c85300df211c037c25d00df209c037c82500df148c037c5fd00df00b4037c4ed00df2cdc14a405f97ee017e034870480132fdc004c00900bf2f4c02fc60f00bf180402fcbfd00bf017c037c2b100df1824037c00b00df0214037c80900df2fac037c28900df214c037c82100df207c037c28f00df2e1c037cb5b00df2dcc037cb1d05c5017e02f806f801201be042806f97d601be037809197ea0246024809197ee0246034809197d20246300809197fa0246307809198da02463048091801602465e980918512024660e80918e8e0246035809190a60246423809184d602460d98091842202462148091922e02462b080918d3202463418091939a02460638091819a024629a8091878602461e78bfe810b0024042c601010b2ff4042c609010b2fdc042cbd3155901be004806f809201be300806f97fa01be304806f98be01be5f5806f97ee01be5e9806f970e01be2d1806f892601be034806f97d201be307806f98da01be005806f815601be144806f908e01be135806f810a01be0d7806f97e601be20d806f80de024625980918ae202462a28091853a245a037cbf300df01bc048c06701232fac048c22b01230664048c2e5012303cc048c14d01230444048c13901230c24048c10d17fd02165fb80858012021603480858c0202165fe80858c12021662f808597d602165e98085892602160058085851202164238085827e02165f0808590a602160558085970e02165ad808588ce021607a808585c2021615a8085905602160f88085931e02165528085965602165cc808596e6252202fc00900bf183c02fcbf700bf2f4c02fc809081500d642d8ed88067111c55640318dee00c631a80318cea00c635c8031956e1c92006c23b001b08fc006c4770dad00265fb800997a600260188009801a002604d8009965600260048033866e00ce055803381aa00ce024803380d200ce03a803380fa00ce033803381f200ce29780338a6e00ce5f08033812e00ce04a80338cf600ce5f98033883624ea006c031001b0214006c009001b01ec006cbf7001b2f4c006cb2b001b02ac006c0d5001b0124006c069001b01d4006c07d001b019c006c06f001b03e4006c52f001b14dc006c705001b2f84006cbf5001b025c006c0c3001b2a94006c101001b041c006c183001b0034019c033006b2ffc01ac03500bf145c02fc6150db900ce0428033806200ce0048033809200ce5fb803380d200ce033803380de00ce07c80338a6e00ce2978033812e00ce055803380fa00ce5fa803397a600ce595803381aa00ce03d80338e0a00ce03a803397c200ce2268033818600ce0838033820200ce5528033830600ce07b8033812200ce0708033858a00ce02f8033819600ce3c28033902200ce08d803397e600ce27080338066049640f81258f0e21e2019c0c1006700cc092c27310e1046e0d7811b83ea046e41f8aee81231d0c048c2b30123024408dc59102370a1412140f7801a03de03e80f78a5e03de03a80f797c203de07080f78a6e03de04b80f7889a03de03780f780ce03de4f880f7908e03de06080f78d8203de3c980f78a2603de36e80f78a2203de01a80f78e8603de06580f7964621c2070cbf501c301ec070c42301c324cc3ff40c180fa03065fa80c1856a030615480c18dd2030614b8b8c806701f4019cbf500671e4c019c69d00670ad4374400997ee00265e9800980620026004803390122472004c08500132fdc004cbd3001300c4004cb2b00130124004c069001303dc004c03300130024060cbeb018323a4060c45d177d01b65ac8c20801308fc004c23b001301c4004ca3900131134004cb2b001302ac004c48b00132074004c13f0013067c004c85300132f84004c6ab00131ae4004c6c100132a94004c15b00130b7c004c81b0013109c004c4ed001314dc004c1bb00130a84004cbf3001312dc004c98100131e4c004c22100130024036c92b0d8500ce5fb803397a600ce0188033965600ce036803381aa00ce018803381ee00ce024803397ee00ce0348033810a00ce11f8033847600ce0388033947200ce226803397a600ce5958033815600ce2458033903a00ce01980c1836203061b780c190a6030625780c18182) (q (ReplayFast.packedGroup 6 0x1b6427806d8e7a01b6335806d8ada01b6091806d898e0bd2029cbe900a72fdc029cbd300a72024029c45900a700f4029c00900a72b7c029cbf300a702ac029c84700a71a7c029c06d00a72fd4029c07d00a7126c029c03100a710f4029c05300df110c037cb6900df0734525406d92fe01b6249806d8b4601b6016806d85d601b611784b280a30034028c04900a32fdc028c00900a301a4028cbd300a32b7c028cbf300a30144036cbf500db0f24036c09100db0124036cbf700db0024036c06900db0034036c05100db2fd4036c74700db3074036c70500db2f4c036cadf00db2fcc036cbe900db211c036c69f00db1684036c08500db076c036c69900db0c9c4744051800e01460068051809201465fb805180120146034805197a6014656f805197e60146055805197d20146028806d801601b600c806d89da01b634b806d80de01b612b806d827e01b65f0806d8d5601b60368093805a024e1fb80938966024e1658093845603d2037cbf700df2f4c037c00900df0144037c00b00df0064037c69700df0124037c06900df2b7c037cbf300df13b4037c00700df0034037c70500df2fa4037c79900df213c037c73d00df01b4037c3f700df0874037c21500df01bc049cbfd01272004049c06901271124049c9f901c901be2cb806f8a0a01be335806f827201be09d806f847601be0a585cc80db01a4036cbd300db2b7c036cbf300db119c036cb8700db2064036c5a300db27e4036c26700db0bac036cbe500db1134036c3d500db129450c4051800e0146024805197ee0146004805180d2014600680518e0a01465e9805195be01465f98051815601465f48051908e014634f8051827e01465f0805180a201b6016806d896601b60d9806d80ce01b60b9806d8d2e01b61fb806d823a01b6108806d885201b624c806d932201b6165806d8a6a01b61e2874280cf0024033c2c100cf211c033c85300cf02ac033cbf700cf2f4c033c01900cf17f4033cbfd00cf019c036c06d0075019e2fe806797fa019e30a806795be019e5f980679056019e1dc806796be019e00280678466019e20b837a80a32fdc028c00900a30124028c06900a30034028c70500a3211c028c13f00a32f84028c61500a30b04028cbe900a31a7c028c85300a3001c028cbd300a32b7c028cbf300a302ac028cb8700a30a3c028c5a300a3019c028cbfd00a30c34028c1d300a30e7c028c05100df099c037c11d00df19ac037c21100df105c037c17300df04e4037c23b00df03d4037c49900df0fe44c840678076019e5ad806790560ee2028cbe900a30c34028c1d300a30e7c028c26700a30474028c66b00a30874028c21100a3105c028c11100a30434028c05100cf2004237405187a60142003cbf7000f0024003c069000f0034003c705000f2f4c003cadf000f2fcc003c0ab000f2fa4003c067000f2024003c03d000f1164003c00700df2fd4037c06f0127002c049c0770067142c019406f90a601be45b806f915201be5c3806f93aa026a003cbf7000f2f4c003c067000f00f4003c009000f01a4003c00d000f1c14003c0ab000f25fc003c06f000f001c049c8b10127002c049cbfd0127208c04d40678092019e5fb80678012019e0348067801a019e382806797a6019e56f806797e6019e033809397ea024e1e480938e8e024e16c8093859e024e0428093908e024600580918e5202fa042cc1d010b2434042c1b31851019e024806797ee019e004806780d2019e00680678e0a019e5e9806795be019e5f980678156019e5f48067810a019e03780678016019e03b80678032019e276806782ea019e61580679656019e0b7806782e6019e4b180679152019e5fe806780ce213a037cbf700df0024037c06900df0034037c70500df02ac037cbd300df214c037c06f012322a4048cbfd01232cac003408597ee021603480858e0a02165e98085970e02160428091916e02460058852806716a4019c5b70067282c080400d97ee0036004800d80d200365f5800d97a6003656f800d815600365f9800d801a00ce468803396ba00ce59580338e0a00ce003803397ea00ce1e48033806602464ca809197c202462c780918122024e42380938b66024e005809382a2024e28580938c4a16a2048cb8d01232c2448b400796ba001e4bf80079842001e5c68007800e024656a809180160246315803a801b0024006cbf7001b2f4c006cadf001b2fcc006c0ab001b0124006c069001b2fac006cbfd001b0034048c3c9012311bc048c4b701231294048c4c5012316a4048ca0b012301bc048c00b01231dac048c809012300f4640400d97fa0036004800d97ee00365e9800d95be00365f9800d97d600365f4800d97ea0036037800d8016003603b800d801a024624980918ed202464048091807a024656e809192fe024604780918976040a047cbf7011f01a4047cbd3011f00b4047c92d011d00365f5800d97d2003657b800d97fa00365fb800d97ea0036037800d80ee00366c7800d87ba0036218800d80920036004800d97a6003656f800d97e60036034800d80160036276800d8a0e00367de800d8a52003639c800d9f220036055800d9e02003676d800da162003684b800d9cde0036003800d82ea0036595800d82de00360b9800da086003679c800d8e0a0036042800d80ce003675f800d9686) (ReplayFast.packedGroup 6 0x38634c80e18a8603865f480e18aba038621080e181c203ae5f580eb915a03ae32080eb812a2f82070cbe901c322c4070c25701c30bac070c25f01c30b2c0eb40678a82019e5fb80678daa019e2d180679592019e55e8067817e019e47d80678d32019e47f80678182019e5fa80678a86019e46c80678d8a019e468806780ce038607080eb973203ae5f480eb97d603ae17580eb936a03ae4a480eb885203ae10e80eb809203ae5f980eb941603ae17080eb930203ae1cd80eb855203ae4cd80eb82ee03ae25f84c881cb1134072c91901ab082c5f240bf817e03565fe80d5827a035606a80e1881e1b5206ac57501ab113406ac0bf01ab2ff406ac13d01ab234406acbeb01ab236406acbe901ab1b1406ac69901ab151406ac54301ab0aec06ac39b01ab1af406ac81301ab0354070c10f11b5035624080d5885203560b280d58a6a03560348bf6817f160405fc0bf01ab204c35e40bf8a8202fe36a80bf8b4602fe09e80bf8d3202fe05f80d5973a035621080d5974e03565c080d588fa03562a280d58a86035618080d581aa038625780e18a4203865f980e194ba038613e80e184ca03862d580e19012038664980e18682038661880e18902166206ac54101ab1b5406ac5a301ab04f406ac0bf01ab2e7406acb8101ab151406ac54301ab1a6406ac42101ab2e9c06aca1901ab113406acc3101ab253406ac8cb08a502fe2a080bf97ee02fe36a80bf8b4602fe2b980bf8aba02fe5f480bf817e035609e80d59026035634c80d59196035612f885c819b2fac066c9eb019b1914066c9f7019b06b44bd40cb8c0216b2063c187018f0b2c15240c39022030e32e80c39356030e339868881832f4459940bf922a02fe64d840a81573e242e940a997a2102a04dcb3f17d1017654c805d80ba026e5678b8080bb204c02ec88300bb2e0402ec47d00bb2b3402eca2500bb2fd402ec7c700bb28ac02e409588fa02565678095959a03aa049c883012723642e04091882602464888091801a2cf2047c49b17e5021603c808597c20fba03ec8d1123901be130806f84a201be12a815880db001c5f640678d32019e46c806791a2019e1338be880bf113402fc9b50a5d01564cd82bc80a700b442640519cbe01461838e46809315845d7403d805a1a52018cbe9006321b4153400d9786100a003c893000d00261e18742800f001c004c009001b0144006c00b001b0154006c853001b207c006c053001b0124006c00d006301f4018cbf700632f4c018cadf006317c4018c03d00632fcc018ca7f0063126c018cb810063111c018405597ee0156034870480a70124029c05100a7002c1cc4049801a0126028804980fa0126024805397ee014e004805380d2014e0058053800e014e5e9805380a6015660e8055847e015656f80558e0a01560d98055833201565f9805590a6015640e8055904201565f580558852015648680558a0e0156325805597fa01562fc805596b601564fc83b880a7211c029c775183901465fb805180a2014e5e98053901221d2028c05100a70034029c00700a70024029cbf700a72f4c029c04900a70064029cc1d00a72cac029c05300ab216402ac84f00ab0a1402ac1db0bd1014e1c08053860a09a2028c00d00a31dd4028cc1d0ed10036003800d801200365fb800d97a600365fa800d801a01464bf805189260146028805380a6015600580558bfa0156429805597fa015641080558bf201565ad8b7280a72fdc029cbd300a70034029c03d00a7014c02acbeb00ab015402fc45d066d01565fb80559012133a029cbf700a72f4c029c00700a700342344051801a1da2019c71300670ab44a1400d97ea00365fb800d80120036034800d800e00365e9800d8be20036382800d806600360ba800d92ae00365fe800d801a014600580518bfa0146429805188ce014640f82b4801b2fdc006cbd3001b001c006cbf5001b00cc006c175001b255c006cbfd001b0024006cb2b001b0294006c697001b2b7c006cbf3001b0034028cbeb00a30124028c06900a313b4028c50700a30144029c4a500a726dc47b405197ee01465e98051800e01465fa8051806601460ba805192ae01465fe805180920146004805180d2014656f805197e6014627680518a0e01465958051814a014634b8051801a01465f580518e0a01462f88051889201462378051815201464f6805193f20146226805197c20146160805180a2014e59b805381ea014e12180538272014e0a380538182014e10f805383f6014e3c38053875e014e140805385ae014e5f28b8680a32fd4028c9f100a301543de403397ee00ce004803380d200ce382803397a600ce00380338be200ce00c8033801600ce4298033908e00ce40f8033827e00ce15a803397c200ce233803380ce00ce2fe80338c1a118a006cbf7001b0024006c007001b2f4c006c8cb001b2074006cb2b001b0064006c00b001b214c02f40078012001e5fb800797a6001e56f800797e6001e0558007801a001e03480078e0a001e003803380a200ce4048033807a00ce0298033801600ce03b8033806601b6006806d97ee01b6004806d80d201b6382806d800e01b6028806d80a601b603b806d801601b6055806d97a601b601e806d97d201b6404806d88b201b656f806d97e601b65fa806d92fe01b656e806d892601b62d1806d811e)))) (q (q (ReplayFast.packedGroup 6 0x1f140ebcc850f8d02a60548bec83a72fb40e9c2ff1271074644f84d0838708642b541bf853213d20d7c07b019903de07b8132835b0a1c1e54035806a3b6a0d5c44f09e1062e5fb818b97a624620c4c8871745060e1278b7283032f8c0c0c67d12bd05de4f6857882e72f144ab41458826051630681458bfa05120b7cb5702df120c0b7cb1b02df2c740b7c58702df14fc0b7c2a102df2fa40b7c00515010576125815d849e123a009c0131701056e320815b915a245a0abc9ed02af27e458241558d1605320a9ca7317f905465138b26829b01ec0a6c6750475052e191814b864e052e209814b91ea052e099814b8b462e1a07ec88b01f905265f6814998a605260ba8334828f36a40a3ca3d1b4d050e4fe8928817f114405f414197ee05065f1814194ba0506510814188d60506513814189e205065218848827f072c4bd413997c604e635c81398c8204e609c891a82771fc442441398fe21d6a094c43b0b99049636781258d6a2462091c6a902471afc28a411d82221e5a08dc03f0237068410641118cee2fc2087c441053d0436237810d894a043624c842a820706fc5f440f997d603e678180f9942e0f6a07bc5b5175903d65a580f596a603d637580f590c61f02075c1b101d701e431940cd819a2f8a072cb4b01cb2f640c440e18b362faa066c7630e39032e5e58b808183023401440a9902602a205fc9290ec5019e5fc8be280072f2c001404d97c60136358891a80071504001c007000702fc001c04d0007183c001cbf700072e04001c47d0007000c033c44900cf019c060c64101831c74060cbe1018301ec060c8f90183124c060cbf50183280c46640678a82019e003806797c6019e36a80679702019e05f8067809a019e307806780ce030600180c19432030622680c1929a030612480c1839603062d180c188fa030619280c18a8a03062a180c18182032e45e80cb819a032e5f280cb947e032e10980cb965a032e5f480cb9392032e33580cb80f6032e06580e184f203865fe80e18476038640480e18d8a1ab2066c541019b2fdc066c04d019b02fc066c60f019b2e04066c47d019b000c066c9f9089103062a080c1800e03065f180c197ee030636a80c19702030605f80c1809a030630780c18006030650c80c1889a03064a680c1849203060e580c188fa030622480c197d6030645680c194ca030645c80c18ec603065fe80c1819a030610580c190ba03065f980c1923603062e880c197ea03060cc879680071504001c00700072f8c001cbf700071b54001c5a3000702fc001c06700070c94001c60f000715cc001c4af00072fcc001ca5d0007000c060cbe101831904060c0c101c30384072cbeb01cb2994072c6f50a55038600380e197c603865fb80e1895e03865f980e1800603865f080e18c82038606080e18daa03862d180e1817e038603380e1864a03862a280e1917a038610980e18cd60a02060c6bb0985000e44780038a82000e003800397ee000e257800397e6000e52e80038ae6000e5c0800388fa000e05f800380ce000e19280038182000e572800380f6000e47c80039012000a060c54101832fdc060c4af01832fcc060ca5d018315cc060cb81018311f4060c0bf0183019c060c3250183132c060cbf501832054060c8090007000c48e406780ce03062c180c1817e030602680c18c1e03062a080c181822e02001c5410007001c001cbe300071b54001c5a300072e04001c0bf0007183c001c5450007150c001cb9900072ff4001c01300072e9c001c3010007232c001c27d00072724001cbeb0007000c070c12901c31244070c6bf12a1030650c80c190822fda033c0bf00cf0134033c60f00cf1504033c00700cf2f8c033cb8100cf1b54033c28f00cf11f4033c0c100cf2fd4033cad500cf0cdc033ca5700cf07ac033cbe900cf220c033caa300cf246c033cb2d00cf0394033c47d00cf183c033c3df00cf1a94033c06701c312bc070c9e517e503065fb80c18a82030600380c197c6030602680c19702030623e80c1851e030636a80c1817e030630780c1866e03062e880c18d32030652b80c190f603065f980c194ba030606080e1923a038640480e1902a03865f080e193ca038607080eb81d603d622680f58bce03d61c680f5994a03d625b80f58cb203d622880f580ce03d611480f583d603d6137893e81d7001c075cbe301d72f84075c64101d72974075c69901d72fdc075c91901d7072c075c64501d72b94075c45101d70724075c1c301d706f4075c7f101d70ef4075c87901d724ac0f540e18c1e03862e880e197e6038652e80e197ee03861ef80e1896203865b680e19112038603d8ae481831504060c0bf0183183c060c3370183295c060cbe91105019e50c8067896e019e3e18844809b204c026c04d00cf227448e405d95122faa026cad9009b1504026cacf009b2b24026cabd009b11f4026c0bf009b23ec026c699009b23fc026c0c1009b2fd4026c007009b2f8c026c543009b1b54026c5a3009b019c026cbfd009b180c026c0e1009b232c026c05d009b2fac026c96f009b0d74026c19f009b2f84026c07b009b1964026c9f5009b2e3c026cb2d009b1aec026c2e1009b03fc026cbe5009b0aa4026c20d009b2c1c026c761009b013439840e1817e038603380e197fa038630180e1800e038636a80e18b46) (q (ReplayFast.packedGroup 6 0x3d65f080f581ea03ee275824681eb2fcc07acc2f01eb168c07ac60b01eb2fdc07ac22901eb10a407aca0901eb062c07ac94901eb03ec07acb9901eb0a2407ac16912e500365e8800d913e0036003800d801a03d610f80f58eea03d607a825f943e097e5f7825f9702097e27587f081eb001c07ac07b17dd0036003800d801a03d603d80f5923601da006c29d001b2f44006c89f001b204c006c1c3001b003407aca9901e900365e8800d902600360e1800d9196003634c800d814a003612f800d801a024644f80919532196a006c56f001b2fcc006cbf7001b001c006cbd1001b227c006c813001b070c006c077001b246c006c00d01230244151c0a505471a64151ca1f0547119c151c15505472f84151cc2f05472824151ca9905470c04151c44b16ad0a765e8829d913e0a76409829d89a20a760e1829d91960a765f5829d801a0a765fe829d8d320a76003829d8b760a765fb829d8ade0a765f9829d814a0a7612f829d854e0a7650f829d88ce0a762ff829d85460a7614e82a982260aa62ac8300854f01ec153c14700ed0a8e44f82a397a20a8e4ba82a397e60a8e00382a3853a0a8e08988fc853b1cbc14ec23b053b091c14ec9c7053b087414ec429053b2f8414ec4a1053b15242f1415f97ee057e5f0815f8cee057e4d7815e83bf2fa40efc25703bf1d0c0efc2bb03bf0ae40efc30b03bd0a6e5f6829b912623ba14cc82716510a5e404832c85132fcc144c44d0513301c144c76507110a1e2a98be8850b0c0c49c428397060a0e6588b86824726bc091c123123501b60ba806d800e01b6141806d971201b6142806d84ce01b618e806c850b232419a42838c1a0a0e0038926806f2e3401bcb81006f00dc141c6b905071afc141c6a9050701dc141c0af01e32f84078cbf701e32944078cbe501e326bc078cbf301e31134078cbf501e3076c078c04101e30cf4078c43b01e31104078c07901e30414013c4e3004f009c078c0f10ed90a064828b4a84fb11f45c04279847609e623e8b8084ef2fb413bcbc512b109d651e897084e72fdc139ca0304e71614139c5e7076509be1308918807320a401c403181c200c202ac05517d109ae3df826b8f9209ae13a85dc83f32fdc0fcc9a503f32c5c0fcc1f9129909a64668bf484c3106c130404f841e013e20d804f809e2fca133c60d04cf104c133cbe904cf001c133c18504cf096c0994265852e0a6a036c26500db01b4133c17504cf001c493426597d6099603682658826099630682658c0a09965568bfc80c3388c030c0611c4909861bf8bf282ef2ef40bb41d19012074207ec20101f9096e2d18b8684b3001c12cc71f17c509565fa825597c209561a783b4835f044c1e3407580ea06ba05fc6ff017d094e449868484a32f9c5f140db81b62fda11cc2ef0211037e00180de845b1b9c5fe422189621b1a0c4c18917d9045608a899c83db01c411641c3913e24720acc115072505261f58bec81a32de40684147800e246a07ec205028d03be5f680ef9126178204ac89d012b2d2c54c40938446070a01bcbe3006f05d401bcbe3006f00dc049c007124d00ee44c803b912604ca01bc605006f00dc01dcbc7007718345c04037912e00de54c8037812a00de077803797d600de5648037957a00de566803788ba00de5fe8037978e00de01b803b81fa00ee01d80938c42024e5a580938d1a024e3af8093844a024e42980939056024e42380939696024e5fa8093812605265fb814994ee05265b9814997e605260028149816e2da2049c57917ed00de44b8037953200de04a803781de00de5f5803797fa00de01b8093978e024e30580938aee024e5fb8093970e024e2d18093812605260998149941205265238b5681272b34049cbf501272b24049cabd012711f4049cbe30127204c049c0930293246c0a4cc230293287c0a4cbe902931fc40a4c5bb02931a7c605409581de02565f5809597fa025601b809597c6025635c80958d7e0256354809597c2025654c8095912e0256566809597ea0256567809588fa02564b7809580f202560b18095812a05261108149943e0526427814981ce0526170814983f605260f681498f8e0526586851481df2ff4077cbf701df225c077cbc701df00dc077cbe301df2d74077c0ef02932fd40a4ca6502932e340a4c60b02932af40a4cac9029318dc0a4c239029305240accbf302b31ae424d4149912e052601d81498ebe18aa01bcbc7006f002c01bc149006f2ff401bc251006f063c01bc323006f117401bcbeb006f2d7401bcb8d006f00dc0accabd02b32b240acc79b02b30564129c77516e90526003814884a3001c128c175066908e644b8239968600ea0a3cb9f028f051c5f1423397ea08ce03c823382c608ce0738233847608ce50f89d8845f063c117c2f70f1101de3578076845701e4115cb3317e908a624e8229895210a2110c47d04432b34110c9ef17e9087e52a821f908e01de03b8be283f72af40fd42139696083e5058bf684172c3c50c41fb95920aa2028c7df00a31f8c028cedb00a33b24028c72300a3014463041f5836e20ca0f8cbf703e3280c39541ef97ee07be516825283d712bc43e40fd963a03f20ecc31f03b30fc40ec41e997ee07a64d286a082bf287428a413182be04c63978131885604c609885cc83cf15a45fa41db97ea076e27d899483af) (ReplayFast.packedGroup 6 0x28b403eca2f00fb2ff403ec60d10d100de5fb8037806200de5ed8037913a00de3468036807b0da45f94037800e00de0288037889600de5fb80378b9e00de27580378c1a00de22680378a6e00de0b38037807a00de5fa803792be00de33b803797c200da01ecac5007b142c01ec5af17e500de003803780a200de2758037876200de03d8037855e00de33e803781ce00de0c3823e8063001c018c051006300c401bc5cf006f113401bc4eb006f0a8c01bc60b006f2fdc01bc26f006f227401bcbdb006f00dc01ec003007b15d401ec5b3007b00f403ec6a900fb1afc03ecbe100fb09cc03ec8cd00fb0a5403ecbf500fb2ff403ec95f00fb1cec1574037800e00de028803797ee00de5ed80378b9e00de226803789d600de15180378c1600de2c8803782ce00de0f8803792be00de5f9803780f600de562803797ea00de15780378cfa00de33b8037847e00de5f0803788ee039a018c0510063182c018cbf7006309bc018c81300632f74018c0df006307c4018cbf3006300c401bcbfd006f1aa401bc6bf006f1ae401bc229006f0d5c28a4031913a00c65fb8031902600c6351803184de00c63058031806200de2c88037957e00de5f5803781be00de03b803797ba00de2ac803780a200de05780378d5200de35f80378d7200de01b807d81e201f65f0807d959a01f6567823280630144018ca99006313ac018c0df006301dc018c0af00632274018cbf70063204c018c6a30063182c018c26f0063000c018c53d006314fc018c575006316cc018cbe100631afc018c03100fb2ff403ec07d04a7164c129c59504a71e0c129c28704a72fa4129c99b04a7236c129c97d020901f65fe807d97ee01f65ee807d974e01f60f8807d907601f65f9807d81922532018c00700632a64018c89d00632fdc018c81300631a8c018c18f00632f74018c07d006300c4129c76904a71fc4129c9ef04a72fd4095c9af12bd00c65f5803191b200c6129803081bf13ac06fc00701bf014406fc0df02572ff4095c89d02572fdc095c81302571a8c095cbdd0257182c095c03d02572afc095c559025715d4095cbeb025707c4095c91b02572fcc095c07b02571fc4095c847025704ac155c1b3055706c4155c42905570d7c5f0412b80a204ae03d812b8f2e04ae123812b97ea04ae4eb8428807b182c01ec26f007b227401e40df913a037e30580df84de037e27580df825600f62c8803d8b4200f601e80df81be0aae11d82a98d222f82095c00702570144095cbf70257182c095c81302572274095c6a302572364095cbe9025713ac095cbdd025701f4095cbeb0257063c095c563025707c4095c91b02572544095cbf302571fc4095ca610257211c095c6c502570bb4095c04902572be4095c1b3025509be13782a9841e0aa65eb82a98b9e0aa6226818a84df2274137c20f04df0aa4137c26f05572a645a5426f841e09ba154c20f0553173c154c4eb0553183444442a7858e0a8e30482a389d614da14acbf7052b11ac4a640c580060a5204fca7717ed02760038dc080a3001c5f140019f22000629680019c760006437800198b600063ab800187b2000676880018ffa00063f780019cc600063a880019d9a00063f380018ff6000627c800190ca000604e8001813e00061b08001818a00067c38001816a00067cf8001863e00060ec800180a2000600082a387ea0a8e1f982a398d20a8e62b82a39f0612220d7ce3b035f2fa40d7cedb035d05960b282a382d614d2019c71300650a76020810485132fac144c121051301cc215426783ea2a8212fc89704bf1dcc423425788d6095e49b88ce820f02bc083c077020d08a64f0889682eb0874364406d85ee01b62cb867080671b84019c0330b150196073842a80bf1dd402fc76900bf1dc402fcab90b49002e258805e800f002c003c00700cb2fb4032ca6b00d9006647883d68017001c005cbed0017002c00cc17515c5002e003800b97da002e0ba800b8452002e003800b97da002e00580198032019647a80658826019631183348017002c032c00700cb2fb4032c06509f9002e003800b97da002e0ba800b8016249a114c00704532fb4114c1750453099c493421f90fe122a0e8c59d03a313a409441c383a22fb207dc94901f711c41a840f5913a2472051cbed01470bdc051c5ff127102463bc8be0801b2f44006c89f001b001c006c077001b246c006c07b001b0034048c21f01231dd4048c7f10123287c048c4eb17010036003800d97a20036006809197d2024640980918386024644f809189a2024604880a381ea028e5f580a380ee028e48d80a380f6028e4a880a392ea028e5f980a38d32028e12b80a3895a028e04a80a3943e028e50080a393e6028e5c080a3947a028e051866a81eb204c07acbd101eb070c07ac07701eb227c07acbd101eb001c07ac91b01eb254407ac07b01eb22b407ac8a501eb2e3407ac84d01eb12b450f409197a2024644f8091902602460e18091800e024603b8091923602464a8809180f6024607a809197d602464568091914a02465c68091909a02460488a1e81eb227c07ac07701eb03d407dc77501f712b442340f597a203d640980f5838603d600380f5913e03d626880f5801a03d65f480f580ee03d62b780f5923603d603d80f58d3203d650f80f5970203d65c680f58c1603d60aa80f5866e))) (q (ReplayFast.packedGroup 6 0x24c4604037800e00de028803780ae00de4098037901200de306803789d600de018803781be00de078803797e600de62c803790d600de2528037893200de550803789fe00de03d803797ee00de4f6803793f200de01b80e9923603a60748bf4806f001c01bc037021f094450d40f196e2037e02b80df9026037e48780df9012037e30680df89d6037e01880df896e037e06f80f1894603c625780f197e603c60c580f1899603c622680f197ea03c66118aa081d301e452c40df913a2d2a02bc05717ed030e00380c39236030e3f8884680af010c02bc89d00af2f2448e40439206010e47f80438186010e5fa80438086015e0c7805789d6015e0188057896e015e44e80578c1a015e06f80578962015e2578057892e015e25180578f8e015e5f980578e92015e5f0805780f2015e07880578f06015e465805791b2015e42a805797d6015e61b80578852015e0e8805795f6015e2e6805780ae03a6074810e81e300c4078c0df01e312bc078cbf301e32fdc078ca0301e32fa4078c0c301e32fd4078c03101e312dc078c89d01e3037c078c4b101e312bc078cbf301e31d24078cbe101e301e4078c04301e31f1c078c7bf01e30644078c1f301e3001c078c05101e300c4078c4af01e32fcc078c65d01e3128c078cbf701e31834078c18f01e313ac078c57b01e32974078c91901e31b44078c1f701e30794078c44d01e32554078caa101e33004078cc0d01e317ac078cb2d01e31c74078c49101e32714078c61101e31bf4078c97109ad037e5fb80df8186037e02180df831e037e27580df8062037e44e80df93aa037e0bd80df97ea037e25b80df96a6037e5a580df8716037e56f80df8896037e10780df97e6037e25a80df8b6e037e3e380df9872037e5f480df81be03c621d80f1888203c646d80f1820a03c615d80f1938203c613f884e81bf014406fc00701bf2fa406fcbf501bf0f2406fc26301bf2f8406fc6b901bf20c406fc03901bf1c6406fc3a301bf270406fc07b01bf077419c40c3800e030e02880c38086030e01880c3896e030e44e80c397ee030e07880c38186037e02380df8cfa037a078c00701e30144078cbf701e32fec078cbe101e32274078c07b01e31a4406fc71d01bf0ec406fc74b01bf301c06fc9b101bf268406fc7c701bf1efc06fca4901bf07cc06fc19101bf1bc427840c3800e030e27580c397f6030e5f080c38d92030e06180df8c1a037e01880df8476037e0fa80df83da037e62c80df94d22fca061c0510187010c061c4eb018700c4061c4b701872274061c07d01871e5c061c1ff01871f1c061c7bf018707cc061c19101870144061cacd01872fdc061c1f9018726bc061c66d018707944a6407d800e01f65fb807d935e0ec2021c051008700c4021c4b7008713ac021c7f100871dd4021c769008708ec021c77100872f84021c07900872fd4021c2430087063c021c89d00871834021c04300fb2fa403ec78300fb232c03ec8d700fb236403ec8d500fb2fac03ec11500fb085403ec98100fb17c403ecb5300fb0a0403ec3cb00fb112c03ec86300fb25a403ec30100fb04c403ec4a700fb129403ec14f00fb1f0403ecbf300fb13c403ecac100fb193c03ec0c303cd010e003804380a2010e30680438ee2010e5f080438eea010e27580438ed2010e11d804380f2010e5fa80438486010e3f88043831e010e0188043896e010e44e804397ee010e4ea80438afe010e5cd80438762010e35f8043934e010e603804397e6010e1408043894a010e1ea804384a209d201bc007006f039c01bcbe117f500c62758031800e00c6028803197ee00c65ed8031913a00c601880378b9e00de3068037889a00de29b8037889200de0e5803783e200de4af8037929a00de4fc803797e600de03d8037958a00de5fa80378f2e00de33b803797c200de0d880378e7600de5fe8037944200de235803789e200de30d80378392169a018c00700630144018c031006f010c01bc03700fb204c03eca9900fb01f406fcbf501bf2fdc06fcbdb01bf09bc06fc0df01e32f84078c14d01e3246c35c40df94a20a32018c0370063204c018ca99006309bc018c03101bf01f406fcbf501bf2f8406fcbf701bf2f6c06fca5101bf2fcc06fc04101bf0cf44dc40318ee200c60288031913a00c65fb8031902600c635180318062037e54c80df9456037e0f980df8086037e0a680df97b6037e53c80df8ca2037e32680df800e037e02880df97ee037e52480df8c82037e48d80df92be037e22880df934a1bc2021c05100872274021c5bb00870144021c007008709bc021c031008700dc021c89d00872fdc021c81300871a8c021ca99008701f4021cbf500872f6c021c775008729e4021c7c7008707cc021c1910087010c06fcb2d01bf257c06fc71d01bf269406fc9bb01bf1bc406fcb731695010e5288043800e010e0288043832e010e03d804397e6010e30680438792010e29d80438086037e01e80df9372037e5f080df8676037e32080df8cce037e33a80df83c2037e60080df847e037e0f480df80e2162203ec00700fb014403ec89d00fb2fdc03ec6a300fb2f6c03ec9af00fb060403ec95f00fb253403ec07b00fb1fc403ec79700fb19dc03ec1e500fb08fc03ec11100fb2f8403ec07100fb29e403ec7c700fb06dc03ec1f300fb064403ec66d00fb) (q (ReplayFast.packedGroup 6 0x4a60e28129838204a65f4812990fe04a640e8129837604a661b81298c4e04a65b783ca814f0144053c1a1014f127c053c031014f028c053cbfd014f029c094c6bf02531aa4094cc2702530834094c16b02532fdc094c2a302531454092c26106d5029e2a080a78062029e30580a79272029e17880a797d2029e44080a789d6030a048c051012301ec048c67d048900960288025848e0096121802580f20242005c00b004b00c4012c60b004b117449c400b800e002e5f5800b9236002e4a8800b916a002e005802589d604ea005c00700170144005cbeb00170094005c91b0017182c005c19f0017002c053c2af17e9002e028800b800e002e48d800b833e002e0aa800b97c2002e4bd800b85b6002e216800b89f6002e094800b96f6002e053800b862e002e5fb800b827e002e0058bf2808b001c48d4025800e0096028802580620096305802592720096098802596f60096464802592360096467802597d2009603d8025834a00962d2802580a200960aa802597c2009603d80258cfa00965fa802589f600961a78025848e00960ac802592320096092802589620096226802597e600961d68025808a00960c68025804a083209cc4fb12dd04c64fc8bf6825b0144096c007025b0534096c1a5025b04e4520412b92a604ae60d82a6823b00c449c4119800e04661988050817f02fc08ccc0717e902fe30180bf89d202fe2e880bf97e602fe30180bf979202fe52e80bf940602fe08a80bf852202fe11880bf806202fe49c80bf8b7e02fe00380bf80a202fe05180bf83a602fe5f580bf97d202fe08c80bf97c202fe05f86408233014408cc0eb02331da408cc81d042d04564458115913a04560e98be8821f24f45fb40f39f7e03ce4c38fbc81d313ac13e40d7948e2d42042c44d03150036003800d801a021634c808581d2021606b8085913e021603b808584fa02165f7808592a202165c08085970e021612d808580f602163fa8085915a02165f580858fe2021611d808590a60216423808581e602160d8808584f602160d98085885202165f080858ca6021637680859876021642b8990801b001c006c051001b0454006cbf5001b035c006c89f001b2474006c809001b0034042c27d010b245c042c0e9010b01dc042cbef010b2544042cb81010b2e1c042c085021f030c087c10f02331fc408cc23f023309e408cc1b3023309ec08ccbe10233214c08cc653023322d408cc6ed02332fac08ccc3b023310a408cc18b0233113408cc8910233059408cc3270233061415f4115800e0456028811581ae045644f811584fa045603b811597de045655180c281b7036c08ac2cd17e9043e03b810f81ae043e0878115913e045613e811591f204560dc8846821f001c087c07b123503a65048bf681bf001c4bd40d781ae037e01881c281af13ac06bc07701af035c06fc00701bf1fc448d40d7800e035e02880d78062035e60280d781d2035e06f80d781ae043e275810f821e04565f7811580f60456551811597ea045654b8aa8821f227c087c077108d03a65048bf681bf037c074ca0917ed037e06b80df89d6037e44f80e481af01dc06bc89f01af183406bc5fd01af182406bc9cf01af134406bc91701af2ff406bcbf701af131406bc1cd01af1ebc06bc7b501af214c06bc6ed01af30ec34140b7800e02de02880b7816e035e5fa80d7954615fa04fc051013f001c04fc14f013f246c04fc7f50475024e08e805080af072402bc1bd0a8d010e003804382562fda01bc007006f014401bc8f7006f10ac01bc07b006f305c01bca59123500c60188037896e00de44e8037806e010e2518043894a010e04f8bf2806f001c01bc051006f015c01bc809006f13ac01bc03700871b94021c6c9008701ec021cbe100871ae448d4037800e00de01b804397fa010e02b80439026010e48780439012010e02180938c1a024e27580938062024e25b8093913a024e06f809381ae024e5a580938502024e5a980939632024e078809397d6024e07480938126043e24c810f97e6043e4fe89b281e312dc078c09f01e3223421440e997d603a65ae80e9852603a602880e9800e03a65f580e9918203a637f80e98e3203a623d80e980f603a65f980e998b22a8206bc00701af00dc06bcbfd01af015c06bc80901af13ac06bc03101af035c074c98101d301c4074c23b01d301ec48d40d780a2035e01880d780ae035e40980d7892e035e21480d797d6035e25780d797e6035e07880d78086035e30680d789d6035e09680d786b2035e5ae80d78526035e46080d78dfe035e06b817c81bf014406fc03701bf2ff406fc05701bf204c06fc90f01bf202406fc04301bf183406fc4eb01bf00c406fc89d01bf1aa406fc6bf01bf037c074c49701d310a4074c0e9021f043c08ac1ed022b113414a410f80a2043e102810f80ae043e018810f895e043e5f9810f8d72043e5f0810f8d7e043e354810f806e043e5fe810f921e043e404810f865e043e08c8bf481e3088c078c219130103a602880e997d603a635c80e997c203a635f80e989e203a63b180e980ea03a65b580e9847603a646080e98446039a06fc05101bf1afc06fc6a901bf12dc06fc0e901bf10a406f40e9896e03a65a580e9893203a65b88bf281bf014406fcbeb01bf0a0406fcb5301bf0a8406fc76301bf2c6406fcb6b01bf) (ReplayFast.packedGroup 6 0x3c00fc283003f007c011c8971099007e003801f916a254200ac4df17e9004644e801197a600464268011916a2e1a007c60f001f12c4007c00f00232fd4008c4ef002308dc008cbf700232b14008cbf300232dc4008cbc91111003e003800f9236003e049800f88fa003e005800f91be2fda005c0510017001c005c00b001f1504007c53d001f00c4007c60b001f2fdc007c617001f05ec007c04b001f24e4007c059001f0304007c1a1001f00fc007c00f0023028c008c2f100230bcc008c42900232ff4008cbe900230054008c5db0023083c008c4eb002310ac008c24700230094008c07b0023018c008cbf50023011c008c123002302bc008c07700232ddc008c3df00230414008c4b10023025c008c011023500565fb80158e96005653e812a801f0304007c03f001f2fdc007cbeb001f0054007c00f003f12c40924015800e00560058015818200560d080158a7a005601880158c16005630b801582f6005649c8015831e005602c8015896200562758015823600562e78015854600562408015812e0056123801580f600560318015923600562af8015838e005639b8014801f0144007c00b001f1504007cbeb001f0304007c1a1001f00c4007c60b001f24e4007c18f001f0234007c6a9001f1afc007c515001f2ff4007c2ff001f2fa4007c81d001f003c00fc4fb003f04e400fc025003f1f4400fc8c5003f231c00fc24f003d003e028800f800e003e5f5800f8016003e046800f8a7e003e35f800f8062003e305800f9272003e30b800f8d52003e28a800f97fa003e142800f97ee003e057800f8182003e0d0800f80de003e01f800f82f6003e025800f80b2003e5fa800f801e008e0498023979e0ec200fc051003f2fa400fc6bf003f21fc00fc7a1186d0056028801597d2005635f80158962005608d801590fe00563ca81ba801f001c007c051001f2fd4007c47d001f1714007c5b1001f1cbc007c053001f1c74007c0cd001f1b84007c8e7001f1c04007c2db001f1c34007c023001f007c007c02b001f0054007c00f01bb0a7c06ecbff01bb0e7421c408d800e0236005808d8a820236060808d83420236037808d807e0236018808d8096023630b808d9236023603d808d824202365fa808d81260236023808d81220236397808d89ee023609b808d811a037659480dd8236037601480dd903a03762b980dd81ba0ae2090c00702430144090c0310243002c090c54102432544090c6f502431bfc090c91b02430304090c60b024324e4090c4fb02431fc4090c84902432074090cbe902430bfc090c12117f9030602880c1800e030601880c18c1603065fb80c18096030649c80c197c2030635c80c1814e030603780c18326030636b80c18e5e0306060812997d604a648d8129825204c603d813197d204c611f813185fe04c60c3813197fa04c65bb8131978204c6098813b827e04ee4fc85da82631134098c4b10a75030602880c197c2030601880c18d72030630580c19272030617880c182522fa2037c05100df001c037c6b900df055448d400b800e002e028800b8182002e27d800b8c16002e018800b97ee002e025800b9272002e0c7800b8262002e5f0800b8d72002e053800b9236002e32c800b82aa002e11f800b801601be0d1806f8dae01be214806f830e01be111806f97d601be5bb806f918a01be5e7806f904a01be40e806f97d201be17f806f80de04ee0fd8b8c82630144098c0c1026313ec098c60b026300c4098cbf7026324e4098c18f02630684098c079026304e4098c12b0263091c098c13102772ff409dc0a302770bfc09dcbeb02772fa409dc7d10277207409dc7890277231409dc00b02772dec09dc1cb09e104c6003813180a204c65fb8131976e04c63b38131839604c61d8813189e204c63fa813180162e32095c03f025712c4095c1250d6904865fb81218bb6048610781218c8a0486258828c8183001c060cbf701832fd4060c74b01832fec060c0c102432f241d840c180a203065f080c183420aba029c07b00a70304048404b80a2012e305804b80a6012e24f804b8242012e0b8804b809604ae08d812b8d722f82090cbf702431644090cbc9024307c4557404b8062012e305804b97ee012e24f804b9272012e0c7804b8896012e2ac804b8ac2012e0b8804b82da012e0b3804b97fa012e151804b9782012e090804b8262012e095804b93f2012e025813b969208d2095cbf702572f04095c5db02571cac095c44d02570984095c12b17e5012e003804b80a2012e08d804b97ee012e107804b9406012e5f9804b809604ee106813b899204ee3ba813b97ea04ee3d4815e82632524098ca5d02632534098c20f02632fcc098c44d0257012c1c24121800e04862ac812197fa048601881218c1604865fb8121893e04860b38121854604865e08121889604860298121824204ae089812b927204ae0c7812b944204ae0ae812b825604c6390813180f6002a094c00702530144094c91b025306940aa40a7800e265a029c54100a7014c053cbe1014f01441c84053893e014e08f80538226014e053805397d6014e094805380a604c65f481318382046a029c87f00a72074029412980a204a6053812997d604a60d08129893e04a608f8129822604a61708129806204a63058129927204a60c781298d7e04a66138129841a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1a001c0690007000c004c60900131804004c60f001331b4004cbfd0013245c004c47f00132fac004c0a90013008c004c80900131b14004c09d001301ec004c1090013047c004c11300132364004cbe900131584004c99900130754004c69900132644004c9cd001302b4004c17b001308fc004c53500132fd4004c21b00130f3c00440ad88fa032a04ec147013b2eec04ec0c5013b00fc4ae406997a62fda011c89d00472fdc011cbd30047102c011c60f00070274001c00300471a64011c0a700472f84011c1c700472024011c02300d300c4034c28f00d32e04034c1cb00d3004c034c49300d32b5c034cbf500d3230c4664003800601a65fb806980d202b60e880ad83b202b65fa80ad81d602b65f080ad81ba02b601f80ad801e02b607180ad829a02b63f880ad96da02b60cc80ad836602b642980ad815a077645281dd97e607765f581dd895e077620d81dd83d6077661a81dd82ce16420ecc17b00f907465fb81d180d207460ec81d197ea07460be81d197c207460d881d18162074636481d182be07460e880c483b32fdc0ecc0eb03b317440eccbe103b32fcc0ecc0dd03b300fc0ecca5d03b3003c0ecc0e303b3092c0ecc7f103b32aa40ecc85303b311340ecc1c903b3191448c409d81ea0276409809d83b202765f0809c83b320240eccbf703b306c40ecc0b103b303ac0ecc0c503b32fd40ecc06903b305ec0ecc6c903a304440e8c0890317113451c409d813a062e5f5818b97ee062e07a818b9012062e409818b81ba062e092818b831607460e881d997ea05f20e8c38d184502765fb809d81ea0276404809d90260276034809d813a07465f081d1902a07460d881d18d9207465fa81d182be074610a81d1947207462268110813b2fdc04ec0f5013b202404ec069013b00fc04ec147013b053404ecbf7013b03d404ec1b1013b2f8404ec1b3013b066404ec813013b02740e8c06703a330d40e8cbf503a3125c0e8c4ef03a317440e8c5670891072e40481cb81ea072e05381cb970e072e24981cb97c2072e5cc81cb97ea072e52e88cc838f2fb40e3c809081506760ce8bf682132cbc084c2d10211027603d800e8003027400040518b660142003c007123503ee00380fa838b02740ec415582aa01420a6c14d00a106ae0d5805082a3001c0a841c3845e01420abc00702ad056e003815a8303001c0c041c1800e257a0deca3d00a105060038140809b001c0264067800e019a0d2c00712a1033600380cc80bb017402841a3800e25ea0d0c09d060d067e04e831e832f027462d4193935a01420c8c2af00a106362468050830f19b40284185800e246a00dc09d003505f60038bfa82f72a8c0284171800e257a0b6c007138d05963bc805082c7001c4e1415f8f2e01420acc00712f5053e003891a827f20c4028413b94de014209cc007165904de0038a068263001c4cb412f947e0142096c00714d904ae529805082531144028412594c60142091c007148904860038718823716ec0284111800e0ec207bc76300a1038e32c805081bb001c32040db8b66014206ac0070be50306003855e812f13c402840938cce0142048c66f00a102360038950810f001c38d406f8cfa0142031c67700a1016663f805080a719d4028404f8d620142025c6bf00a1011e3548050807f1ae4028402b800e04ba014c71100a100963818050803f1bfc0284015800e1c72007c0071235002e5fb800b801e002e03b800b9792002e011800b801600560078015804a00560578015802a007e00f802981ee00a65c0802997c200a6192802988fa00a60958029985a00a610789188047003c011c0250047008c5fb402580a200960d080258d722f82011c0070047002c011c51b0047003c011cb8100472e1c011c47d0047007c011cbe10047008c012c669004b287c012c60f004b1fd4012c6b5004b0f7c012c939004b0214012cb2d01a9008e00380238016008e00780238a36008e00f802397c2008e5c0802388fa008e03d80238456008e35a83b0803f014435c401580a2005600780158d7200565f08015802a007e03d801f80f2007e5fa801f80fa007e003801f8762007e07486b4802b014400ac00f002b02bc00ac077002b1ae400acbe1002b309c00ac6bf002b1aa400ac00b002b00a400ac015003f183c00fc4b1003f083400fc087003f007c011c20f01b5007e2c8801f88aa007e55a8b86802b287c00acb85002b168c00ac133002b013c00acbe5002b12c41b5400f800e003e028800f803e003e5f5800f801e0056005801597ee00565e780159236005600a802380460096012802b834200ae0d1802b833e00ae0c9802b97c200ae01c802b970200ae141802b834a00ae23e802b825a0fa2012c007004b002c012cbf7004b246c012c07b004b003c012cbcf004b287c5c04023800e008e005802397ee008e00f802397d6008e48d802380f6008e0078023979e008e011802585e200965f48025804a00ae50f8b80804b0694028401580a2005603d8015843a005600a802583420096088802597c200965fa8025814e058a00ac07b002b091c00ac0910029008e1998023800e008e005802397ee008e48d802380f6008e0078023979e008e44e802381c6008e50f8b80803f014400fc00f003f002c00fcbf7003f2f3c00fcb81003f2ccc00fcbf5003f1e3c00fc00b003f) (ReplayFast.packedGroup 6 0x3ae3cf80eb952203ae56180eb84d603ae2d180eb909e03865e480e18a16038609980e18652026a069cbc91701033e3d380cf97ee033e5e480cf8f4a033e54880cf953e033e3d580cf896e033e5c080cf82da033e5f080cf9792033e26780cf95ba033e56180cf885e033e06880cf97ea033e1b680cf919a033e01e80cf81da033e0e682b6818f2fdc063ca03099902de275810c8113224c044c84701131fc4007406b815e01ae01f806b97c201ae39d8a1280bb01e411c402d8bfa13b2012c025005901565eb85e4804b2f2c012c031004b1af4012c813004b2274012c149004b04f4012c4eb004b009402acbe100ab06c402ac0b100ab03ac02ac6c900ab1bcc02acbf500ab022402ac14500ab1b1402acbfd00ab1c2c02aca6917e5009644e8025827e009612e802580d6009644e8025827e009612e8025807e00960018025979600960188025827a009634c802589d600960cc80258366009601280558bfa01565fe805597ee01560c4805591a20156056805597d20156070805597e601561528055816e015602e8990804b2274012c13f004b0974012c003004b2f2c012c031004b04f4012c699004b0524012c4eb004b0394012c0c7004b0724012c8a5004b0154012c66b004b0094067cb7317ed031e06e80c7802a031e5f080c780f6031e0d880c789d608ea02ac00300ab06c402acbe100ab227402ac03100ab2f2c02ac40b00ab204c02ac1b300ab066402ac69900ab038402ac2a500ab2fac02ac78300ab198402ac59700ab2fa402ac99100ab236c02acbfd00ab0b4c02ac0dd00ab06c402acbe100ab04fc02ac4eb00ab06cc02ac19900ab038402ac2a500ab072402ac0cf00ab0bb402ac0c700ab05f402acbf500ab0b0c02ac9cb00ab2d4c02acbf300ab112c02ac65700ab01542cf4085840a0212067c025010b0ee45fb405d81a601765f5805d91b601762ce805d80ba0372035c6f300d702bc035c0b100d72f84035c1550241019e001806781ea019e4048067801a019e5f0806788fa019e033806b97ea01ae042806b825601ae5f5806b825201ae03580cf829a033e44e80cf827a033e01880cf9772033e06e80cf81c6033e5c380cf84b6033e31980cf847e033e08480cf8366033e10880cf81e2033e5fb80cf815a033e5f980cf972a033e56280cf8a12033e0b380cf8a1a033e19480cf8296033e067810383be040e4798103963a040e2fc8103944e040e190810393f2040e0978102829b2c4407a412b827a04ae0188a64810b2f84042cbfd010b0214094c0f502532fac094c813025303d4094cbf7023f019c08fcbf5023f000c08fc809023f11f408fc147023f038c08fc12b023f042408fcb37023f272c08fc0ad17e502165fe808580ce02165fa808581ea0216404808588fa021608f808597ee021609b8085828e02160718085810a04a60958129847e04a60d9812983da04a6302813c823f2c4407a41178006045e0568bf6819711f4065cbf3019712d4065ca93019700f4065cb0b0425031602980c5807e0482056cbdb15bd029625b803c813b222c2f8409b9796026e07a809b8d32026e001809b913a026e267809b84b6026e5c3809b866e026e302809b97fa026e5dc809b9726026e46c809b9506026e5f4809b85d2026e4f6809b93f2026e097809b97c2026e094808c80d3034c034c8db00d31a3c034c41900d31104272404988360a72011c893004700c4011c02300932dfc024c1c70093008c024c47d0093000c024c89300930124034cbe100d300fc06140498046012623e80498d9201265bf8049809201a608b8069836e01a611d806980f601a630480688093008c024c47d00931b24024cb7f00932df4024c0310093224c024c04901371dd404dc271013706e404dc75f013701e404dcbf501370ad404dc2e10137182404dc42901372fac04dc9610137245c04dc69901372afc04dc8d1013705e404dcbfd013701f415240498046012623e80498d9201265bf8049806201260018049912601264278049908e01263cc804980720126025804997ee012647480498dc6012634c804981360126304804997d20126024809d8d26027651c809d818e0276226809d854602764a6809d852a02762488160813700c404dc02301372dfc04dc0030137224c04dc9170137213c04dc039013711f404dc48b0137255c04dc0a501370a2404dc0e10459020e24b8083894600da011c02301072f2c041c08301372ff404dcb8d01372d6c04dc0030137224c04dc8470137012c04dc7990755020e00180838046020e4498083909e020e01880838106026e423809b9796026e48b809b8d32026e5f5809b8b2e026e497809b84da026e2fd809b8816026e025809b8f32026e275809b971a026e409809b83162f92041c023010700c4041c0030107224c041c84f01072f2c041c9170107229c5c640238046020e27587f080fb020c03ec0890135008e011807d979601f6018807d912601f648b807d802a01f64568b8c80d3308c034c11100d32fd4034c44d00d301f451c402397d6008e5e580238eea008e01180698c1201a627580698fe201a61218069842a01a6034809d94720276226811080d3008c034c4eb00d31fc4034c77500d308ec034cbcb00d3308c034c07d17e9008e40480238062008e44980238816008e5e98bf68007000c44e400996ca)) (q (ReplayFast.packedGroup 6 0x1e5fb8007800e004603380118006004604a801197d60046532801180220136025804d808e013204ac007012b227404ac067012b000c04ac013012b036c04acbe1012b2fdc04ac03b012b2e0404ac47d012b2e1c04ac0c3012b1b2404ac04b012b011c04ac215012b2f9404ac44d012b28e404acb33012b26d404ac22b012b098404acbf5012b28a45f94067800e019e5fb80678076019e5c38067813a019e04a806793da019e4fc8067813e019e5f5806780ce02e609c80b983060052033c01300cf2274033cb8100cf11f4033c25b00cf01ec033c7f100cf08ec033c8f900cf046c033cbe100cf018c033c05900cf0374033cbf500cf019c05cc1bd0173142c05cc18f017323fc05ccc39017302f45f4409f9702027e23e809f8026027e004808e812b001c04ac89d012b00ec04acb81012b11f404ac095013f2d2c04fc4b70891023e09b808f9422023a04ec007013b2fdc04ec89d013b00ec04ecb81013b11f404ec25b013b2e1c04ec013013b027404fcbeb013f117404fc0c3013f012c04fc03f013f011c04fc09b013f2f8404fcbe5013f048c04fca03013f05dc04fc6c9013f113404fc24f013f2fcc04fcbfd013f087404fc215013f005404fc12d013f01ec04fc983013f1fc404fc23b013f2fd404fc84f013f06dc04fc0e7013f142c04fc039013f1d5404fc2e1013f03fc04fc68d013f2c3404fc0d907350276003809d97ee027644e809d80120276091809d8136004600882588137012c04dc04701372e945414007800e026e12d809b80ee04ca026c897009b0024026c03b009b2fdc026c28f009b096c026cb81009b013404dc949013703ec04dcba50137124404dc64701372fa404dc21f0137207404dc2710f150136004804d82462fda003c25b000f001c026c8950265001e00980078076001e5fb80079702001e12d8007809a001e0998007800e026e03d809b9412026e48c809b9306026e4488bf4809b2e04026c847009b11f4026c7f1000d00ee307803b8c0a00ee5fe803b97ee00ee5dc803b970200ee23e803b84b600ee01d804d809a026e04d809d8fe2001a04dcbf70137096c04dc03b0137026c04ec9f901ad026e12d809b8076026e5dc809b809a026e429809b8772026e0e4808c809b012c026c0470771004e0958013809a004e3b4801397ee004e009809b8c0a026e307809b97fa026e5dc809b912e026e27e809b8f32026e02583b88027225c009c04d00272fdc009c12b0027029c009cbe100272e04009cad700270a3c009cb8700271da4009c49300272fd4009c8470027213c009c7990027012c009c03900272f94009c44d0027082c009c4b70027004c04dc8190137188404dc1230137329404dc6250137112c04dc24f0137032c04dcbeb013727a404dc01501371fa43e34013809a004e053801397c2004e04d80138ed2004e09580138926004e5fa8013802602760a088cc81372e0404dcacf01372b5c04dc28f01372e1c04dc04d01371da404dc12b0137124c04dcbf50137059404dc87f0137119404dc43301372f8404dc84701371e6404dc09d0137012c04dc8cd01372a1c04dc09b013f11345f2409b82ca026e5f0809b919a026e307809b88fa026e1ef809b8a66026e094809b8a26026e404809b8fd2026e195809b9736026e4a08a5c811f0494047c157011f2e6c047c2e917c10136249804d97ea0136026808f825e023e08b808f818a023a026c09b009b03a4026c04d013f124c04fc8a1013f2e0404fc7ed013f2b5c04fcac3013f034c04fc65b013f02e404fcb4b013f274c04fc6df013d026e04d80d1809a034609580d18006034609780d181c2034607480d18666034630780d18a5e034625b80d1970203463f680d18fe6034606881d681c32b3c5c0409b889a026e249809b97ea026e1e4809b97ee026e5f9809b94062462026c09b009b2e04026c12b009b002c026c493009b2fd4026c47d009b2b3c026c7f5009b2284026ca0f009b2fcc026c4b50099026e095809b8016026e249809b97ea026e097809b9012026e44e809b97ee026e5c0809b970e026e12d809b8fea026e070809b813605165cd8145827205160c18b4a825f096c099412b97da04ae44e812b97da04ae404812b899e2fda094c1650253230c5c541218efe0cfa086c06f019904264a4810997ee042651381098356211a081c18f02070bdc081c2f1020728545b340738b2e01ce0398504814b2a7c05240f5808203d63478100817b22bc05e40619c4a0186711806180c2078a076c41301db0d3449c40eb80de0052069c0e901a7071c069c0d301d703ac076c60d092503ae5fb80eb81d603b64ef81c081a703b4069cbf501a72a7c069cbf301a72a64069c3c901a7071c069c4b701a7173c069c0d301eb096c09940f1831e03c617c818c81db2fd4076c0eb01db2a64076ca9f01db2fcc076c4b7009b0f24026c46f009b2ff4026cbf7009b2824026c139009b01344e240eb953e03ae5f980eb80a603ae03780eb89362fd2069c1c701a700c4069c0d301d70ca4075c50b01d72fdc075cc6517e9034e01880d381362fda067cbf7019f2f24067ca99019f1e94067c4cf019f033c069c60d01a712dc069c5cf01a7142c069c44d01a706045fa40cf97ee033e5e480cf819e034e5c380d38f4a034e26780d38f4e034e3d580d381a603ae56e80eb97ea) (q (ReplayFast.packedGroup 6 0x226010808997922fda010c03100432ff4010c205004305f4010c20100430154010c86b004313ac010c507004313fc010c73b00430224010c09b00432fac010c07500430904010c08b0041026e275809b816e026e0af809b889a05c2044c4eb0113026c044c0af01110276041809d80b602762fe8bfc80b7410c02dcbf700b7019c02dc08300b7026c02dcebf00b714b402dc05b013b3ef404ec967013b03f404ec86f013b065c04ec209013b080404ec10f013b027404fcbed013f3ce404fc173013f224c04fcbc5013f3b6c04fc277013f003404fcbeb013f3c0c04fcd8f013f285c04fc7eb013f2bdc04fc02f013f1fbc04fc0b5013f3b4404fc19f013f01f404fc7e5013f007404fce65013f00643e9409d84120276100809d97ee0276235809d8c1a027608e809d85e202765f5809d803e02765b5809d818202764a2809d92f2027600b894c8137080404dc2050137009404dcbed013713ac04dc60d013706d404dc007013703345f5409984120266100809997ee02664d78514800f01ec003c063000d020e0418099812a026604c809b97fa026e17f86fa81332ecc000409597960002041cbed01072f2c00040678106019e04a806797da019a04ac083012b093c04ac09501332b745c140958106025600f809597d602563068095806206d2041c06f002901fe71d81c480fb391403ece4700fb38ec03ec1cf0341016e737805b80de016e02d807d802a019e44980679012019e127806797ee019e46e80678062019e5ed840a80b739bc02dc05b00cf2fac033cbed00cf0bc4033c06700fb093c03ec93900fb03b403ec60d024d019e5f6806785e2019e037806797360cd202dc20500b708040864059844e01661128550809f2074429404d97e601362748678806724e4019cbcb00670004019c93900672024019c11d0067224c019cbcb081500ae100802b83fa00ae04b884c80130024015c4af00572fcc015cb7100570094015cbed0057074c015cbe900572074015c009005712bc015cbf3005724e4015c769005721fc015c8530057006c015c94f005726d405f401b8096006e2df801b88e2006e25580968013006c004c54100130094004cbed00130134004c02b00132ff4004c1d300132fa4004c81d0013028c004c9390013063c004c76900132fcc004c41b00131644004c44b00130024019cbe1026100265f98009883600265f48009951a0026466800980820026445800997ea002643b80098e820026037800992ee00260758009801200ce06780338066013e082804f84ca013e36c804f80fe013e1db80f6809b0494026cb71009b0374026c0eb009b09a45f0402b8bb600ae568802b977a00ae4a4802b944e00ae0a8802b97c200ae466802b97ea00ae03781188037280c00dcbc90e55005e5e48bf68027104c009c60d038d0046037801480131b34004c1850013013c086400791f22f82001c0af000701dc080400197ee00065c38001800e00065f680018006000600080098012004600880139126004e14d80138246004e453801381362132008c0010023001c008cb8700230044009c015002722b409e4011800200460018011800e00465f6801197ee00465c0801188fa00465c38011815a004644e801182f600465f9801182b61dda000c00700032fb4000c89d00032fac000c01300030004008c00700232fb4008c00300232fdc008cb81002311f4008c40b0023245c008c6990023004400bc147002f01ec00bc17b002f08ec00bc23f002f2fd400bc1b3002f06c400bc0ad002f02a400bc429002f2f8400bcbf3002f047c00bc9cb002f2ff400bc16b002f059c00bc6c5002f23641cd401197ee00460008011800600465c0801188fa00465c380118026004600880178272005e00a8017849e005e5b9809a802301ec008c059002318f411d4001802600065f58001942e00067818001800600068588001800e00065f68001801a00066c7800197ee000679c80019702000623e800184b600065c38001a08600067378001a17e000675f80019126000614d8001899e000634c8001802200060258001807e00060238001813600065f0800197ca00060878001841e00060918001940600060bb8001947600062268001961a0006002800181fa00061268001849e00065f980019f2200065fe8001880e00067d48001802a0006237800180f600063f88001930600060798001896e000624c800184420006252800184760006427800197ea00065a980019c76000600080178852005e07380178e76005e01c80178896005e00d80178bda005e26a80178cd6005e07a8017802e00ae02d802b813200ae1cb802b8056013609a845a8023224c0264003800e000e5f680039702000e23e8003800600464498011802201360a3804d8fe2211a008c01300230044026cbeb009b001c026cbed009b2fdc026c003009b224c026c40b009b2e04026c47d009b2e1c026c04b009b011c026cbe5009b2c34026c04d00cf2ff4033cbb900cf048c4e2404d889a0136041846e8023001c008cbed0023000c008c893002323a4008c6990023102c008cb81002311f4008cb870023004c008cbb5002311fc008c8a7002322b4008cbfd00232134008c84f00230054008c04b0023011c008c775002301ec008cbe500230904008c44d00232c34008c07d002311bc008cc6d1471) (ReplayFast.packedGroup 6 0x74001cbf7000700d4001c01f00070014001c05b0007004c001cbe10007019c001cbf30007000c00cc0010033104c00ccbd300332edc00ccbed00332ff400cc2ff0659000e01a80038026000e5f08003803e000e02d8003801a000e5fa8003800a000e5018003912e000e54f800380c6000e0018019816200665a580198bae006603480198bde042a009c03f0031000e032800397fa000e00e80038026000a00ec201003b082400ecbf7003b11ac00ec061003b018c00ec035003b007c00ec00d003b2fd400ec205003b2e6c00ec055003b068c00ec0dd003b252400ec021003b01ec00ecbf3003b02bc00ecbe1003b083c00ec441003b0d2c00ec363003b010400ec1a9003b020402e400380ca000e001801d97fa0076107801c80070194001cbfd000700bc001cbf70007018c001c00d00072fd4001c00500070804001c209000701cc001c0af000700fc001c00300fb041c03ecbe100fb010403ec8db00fb029403ecbf300fb110403ec34b00fb280c03ec16f07f501ce1008073841201ce5fe807388d601ce01a807396d601ce0308073800a01ce3bd8073810601ce078807380a601ce14b807397c201ce2f780b280cb0184032c2ff00cb17fc032c0311271018e5e48bf680c32fb4030c89300c32024030c4cf17ed00d601a806197da01864048061912601862678bf6806b2fac01ac03500c30bc4030c03100c3183449c405d97ea01765f9805d8792017626c805d82fe1b4a02dc077011901565b8801c806b2de4000402f97ee00be504801c80432fdc010cbbd00430804010c209004311ac010c01f00430014010c2050043113c010c1a300430374010ca5d0043083c010ca09004302bc010cbe100432fcc010c041123d00765fb801d977a113a00cc053010500465d98000801b2fdc006cbc9001b0034008c019002300c4008c60d0023004400ec015003b007c00ecbeb003b0bc449c4011803200460068011803a0046306801180220086275802197ee008603d802180c600860c8802197c200860cd802183ea00861338021889a008618c8021929a0086510802197fa008617f80218e7608f200ec019003b003400ec099003b2ff400ec2ff003b00c437d401997ee00665e48000801b2fdc006cbed001b003400ccbd3000100365fb800d97da0036449800d801a006613b801997fa00665fb801982fa00665f08019802200662fe8019818e00665ed801997e600660208020801b2fdc006cbed001b0824006c17d001b2f84006c011001b0804006cbeb001b2f6c006c0c7001b2fcc006c041001b0194006c015001b01ec006c055001b13ac006c00d003300dc00cc2390033092400ccbe50033252400cc44d0033083c00cc9e70a6900365f6800d841200365fb800d80220036012800d912600365f5800d97b60036032800d802a003603d800d92ce003679c800d9e06003675f800d9cde003650b800d805e0036768800d81fa0036437800d832e0036006801995ee00666c78019816a00660cf8019803a006603e80199cca006600c80359d9a00d63f380358ff600d627c80359cbe00d663080359d9200d63f180358ff200d66348035815600d67da8035804600d606380359f2200d65f98035a16200d648b80358d3200d60be803597c200d602e8035a08600d602d8035840200d60878035a12e00d61458035847200d6332803597be00d63f8803582be00d6089803586ca00d671d803580fe00d60308035934600d67c1803587e600d60d08035905a00d67cd803598ae00d67d880359efe00d64278035880a00d67cb8035806a01ce07c80738eba01ce1a98073862601ce3a780738faa01ce41e807380e600b2032cbf700cb05f4032cbe100cb031c032cbf300cb0104032c05d00cb093c032c24b00cb2534032c94900cb1134032c9af00cb083c032c28b00cb00dc032c53500cb1c24032c38300cb05a4032c34500c900de24c8037894a00da008cbf700230044043cbed010f2f6c043c893038d0046043801197ee00465e48010810f021c044c20101130814044c089011700c4045c2f1127102260868bea810f104c043c60d0021020e00f808680bb13740ba405b97ee016e02e805b8106016e17f805b97fa016e5de805a81070174041cbed01071a64041c29b17ed016e02e805b80b6020e1788083861e020e14d8bf680b7017402dc05b01072fb4041c69901070a6c5fb40678082019e050875880b72fac02dc05d00b70bfc02dcbfd00b72dac02dcb8d00b7016c033c20100cf0814033c9890199017602e806780ce020e04a893880cf0174033c05b00cf019c041c17d01072f84041cbed010701e4041cbf70107224c041c4fb01072f6c041c40b0107071c041c813010708ec041c0c7010706dc041cbf301070f245504067823a0176033805d8c1a0176209805d80b6017607e805d90de01760cb805d97da017679c805d804a017627d805d9d7e0176449805d8bfa0176009805d97fa01765fb805d818e0176737805d84ee01765f9805d9f2201760be805d92ae01765f5805d9e0601765f0805d942e017603c805d80ba020e33281ae80cf104c0004011824e0046127801080b7016c033c17d17c1016e02d806797ee019e5e48a6880b72fcc02dc04100b7019c02dc05b01072ff4041cbed01070bfc37d406797e6019e02d806780ce020e0418089813a)))) (q (q (ReplayFast.packedGroup 6 0x9e5f58027929a009e0de80279042009e036802796e6009e013802d82ba00b642a8a2a80530074014cbf700530014014cbbd0053008c014cbed00532464014c44d00532c74014c88b00532d5c014c4b700532a642e7402787c2009e5818027831e009e43d8bb080372fdc00dcbbd003707a400dc88b003728c400dca21003704ec00dc0450037024c00dc0910035001600e800589d60012010cbeb0043064c010c24901a9006e38a801b9456006e403801b8fe2006e05d8c00800b0074002cbf7000b2f24002c023000b2fb4002c897000b00bc002c0af000b01dc002c03f000b2f84002c02d000b00a4002ca51000b2fcc002c41b000b0104002c049000b0084002c123000b001400dc01b004f2534013c44d004f301c013c1db004f2fd4013c441004f01e4013c33d004d006e017801b803a006e5fe801b8bf6006e011801b97da006e44b801b803624e2010c03f00432f84010cbf700432f24010ca5100432fcc010c0410043106c010c04b0043011c010c0af00430074010c02300432fb4010c89700432ff4010c5fb00430674010c94900432464010cbf50043006c010c49100430324010c0210067284c019c49d006712e40734029805e00a601f802997c200a60258029805200ce00e8033804600ce5f68033912e00ce5fe80338bf600ce19980338bea00ce00d803397d600ce5fb8033979200ce4a48033929a00ce4f68033889a00ce03a8266805b00bc016c01d005b2fdc016cbc9005b008c016cbed005b225c016cbfd005b00b4019c333006702fc019c01b129900b601f802d97c200b60d8802d97ee00b65e4802d94a200b65f9802d805a00ce5fa803382be010a017c02f00670074019c02300672ff4019c033006f2fd401bc035006f028c5f54035803a00d644b803580be013a019c02900670074019c02300672fb4019c89700672ff4019c5fb006700cc01ac395127100ce022803382fa00ce03d803391f22f82017c01d005f008c017cbed005f2ff4017c5fb005f2fa4017c2ff127100b601f849a805300a4016c00917d500a600e802997fa00a601180a280432fdc010c57b004315f41b5401d97ee00765e48000801300245fb401997ea0066090801981c60e9a009cbf700132f24004c00100130034004c60d0013225c004cbc900130024009c00d00270004009c11d0027063c009c0e90027030c009c04b0027011c009c47300272fa4009c00300272324009c2ff02a500365f6800d90120036449840a80132f24004c009001b2fb4006c02500010026004800d802600365f0800d81620036004800d9792003600c800d806600360c7800d802600365f0800d83620036000800d803a003607b800d801a00860a7804a801b1bcc006c25d001b00a4006401d8362007600a801d816200763f0801d8de6007612e801d8592231a00ccbc90033052400cc60d000100265e48009840e00260fe800993da0026004801982920066302801997fa2712004cbc90013002400ccbed003300940004009979200260008009803200265e480098066002600e8009896e00260c7800993da0026010800985fe00265f48009964a00260048b5480430814010c1fd0043081c010cbfd00432d740a9401d979200764f6801d8892007623e801d89d622fa00ccbf70033006400ecbed003b2f2400ec02d003b0074010c013004307f4010c207004300bc010c0330043063c010c0dd00432714010c949004311b4010cbfd004308c4010c2ff00432fa4010c81d004304543a0401d97ee00765e4801d94a2007600e802197ee00865e4802197e6008624d802180422fd2017cbf7005f0074017cb71005f27b4017c125005f2fcc017c013005f03ac3bb402d97ee00b65e4802d800200b600c802d8c1a2fb2010c06f008500765fb801d97920076000801d803200765f6801d8c1a007644b801d803a00862398be8803b1da400ec897003b2a6400ec033003b000c00ec2ff003b2ff400ec399003b1e6400ec097003b2dcc2b2401997ee00665e480198002006601880ee8027014c0b1400d8ed2003644b88528007000c006c019001b008c006c02117d9000e00680038006004e00c8013803a004e0108013805e004e602801397da004e01280139126004e5fa801389f6004e1e48013805a004e5f58013806e004e237801397fa004e0098035889e00d61078035807a00d65f08035807e030a016cbed005b224c016c4fb005b0804016c205005b007c016c959005b068c016c0dd005b2ff4016cbe1005b00b401ac04100d500be5fb802f97e600be010802f97da00be449802f803a00be00c802f940600be009802f923200be5fe802f889a00be2fe802f8d362d2a010c021005f2fac017c019005f18340454021803200860018021801a00865fa802189f600860178021807e00865f0802180f200863648021847600860388021836e008601a802197fa0086010805597e6015201ac019006b17fc01ac2ff0239008601f802197c200860208021801a00865fa8021867a008603c8021803a008600c8021840a00860d5802180aa00860108035841e00d6220805c805f0804017c20502b100765e48bf68033000400ccbc917ed000e001806080270804009c20900271f745fb400396f2000e00980038002000e001801997fa006601881d280272de4009c001002717fc009cbfd0007) (q (ReplayFast.packedGroup 5 0x2fa400ac003012d0036018800d801a005605b801584760056226801580f60442007cbf7001f0004007c025001f224c007c031001f008c007c051001f2b7c007cc05001f2f84007cbf3001f1cec435400b8002002e018800b85362fda002c015000b2fa4002c003000b2fdc002c00500172ef4005c00f001704ec005c89700171dc4005c00b0033006c429400b803a002e002800b8046002e5f6800b801e002e00a800b97d2002e305800b801600660458bea80170074005cbf700172ef4005c02300172fb4005c9190017301c005cbf5001713ec005c44d00172524005ca270017002c00cc7710033029c00cc89700332fa400cc003003304ec00cc60b0033053c00cc1590033042400cc0e30033080c00cc2d30033050c00cc8cf00330e3400cc257003304fc00ccbf3003318bc00cc01900432a64010cab3004300e4010caf9004310ec010cb5700432a9c010c8db1315003e00a800f97d2003e001800f97ee003e002800f977a003e0078021812e008602380218096297a007cbf7001f2f84007c00f00432fd4010c021004f280c46640218042009e5f08027801e009e00e802797ee009e0028027977a009e011802797da009e00a802797d2009e3058027804e00a60458bea804f2464013c44d004f2f84013cbf5004f01e4013c4fb004f225c013c009004f099c013c84d004f2944013c49b17e500865f08021801e00865fa802180f2008600e802189f600865fb8021800a00865de8021804600865f68021802a00863058021803600864a48021923200865138021889a0086010802797d6009e0048027829e009e0d2802784ce009e0ac8027834e009e0ca802794a2009e46780278cfe009e5f980278d02009e24d802788be009e12f82548043022c5f4401b97d2006e001801b97ee006e5b9801b83920232007c015001f2fa4007c003001f0074007cbf7001f0014007c023001f2fb4007cc07001f176c007cb73001f003c00dc1c90119003e44b800f801e006e03d801b80de006e275801b800e009a00ac01d002b2fdc00ac005002b2ef400ac023002b2fb400ac60b002b222c00acb1d002b00a400ac9ed002b27e400ac01b002b2fd400acc07002b07bc00ac94d002b2bcc00ac46b002b0ccc00ac18f002b008400ac103002b022c00ac791002b1e3400ac057002b061c00a40278732009e0dc884a80372fdc00dc0290037280c00dc01b004f23345f0401b807e006e00e801b97ee006e002801b977a006e011801b97da006e305801b8052006e501801b97e6006e23c801b89f6006e4fc801b93da006e5a2801b963a006e005801b9116006e01a801b8036009e0468027827e) (ReplayFast.packedGroup 4 0x360068004800f0024003c017000f13ac003400997ee00265e4800080070044001c02100072ff4001c4eb00072fdc001cbbd0007001c001c01900072fa4001c0030013002400dc03100372fac00dc00d0037001444b400797ee001e01080078036001e4ef800797ea001e0c08007800e05c2008c01117f90036047800c8017002c37d404180b2003201dc03b001900fe00585f4807b002c49c4039823a003201bc1c3001900d600581d28067063c0064031801606d2017c2f9001900b62e7800c80530bdc006402788ba0032012c2ff0019008e2ff800c804318340064005800a2d2a00ec005169d00561028015840200560018015802a2fa200dc00d0037183400dca9f0099002600680098c1a0026004801b81162faa00cc005155500565f5801591c6064a007cbc9000100365f6800b801600365ed8bf680170004005c00b001b0034007cbfd001f2364007cbe9001f000c007c893001f008c007c00f002b012c00ac047002b021404b400f8002003e012800f9126003e423800f8eea003e018800f838e003e074800f80a2003e154823a801b0004006c5fd001b003c006cbf7001b0004006c893001b00c4006c00b001b008c006cadf001b3014006cbf3001b03a4006c0e5001b27e4006c9ed001b003400acbeb002b232c00ac0df002b))) (q (ReplayFast.packedGroup 3 0x365fe800d96d60052005cbfd0017225c005cbbd00172a7c005ca030009000e00680038016000e001803c801b104c006c0230075002e012800b97ee002e01c800e800700a4001c03300072fa4001c81d000721fc001c0030017002c006c00d002306b4008c1bf0023007c008c0f7002306ec008cb2500230104008c79f0039000e001802a801b000c594400b8006213a000cbb700010026209800980420002003c003000f011c14c40038012000e00180078046001e08a8007800e002e001800b8012002e011800b806a002e5f4800b97ee002e01f800b97d6002e00b800b8026002e005800d89d6003640e800d806e) (q (ReplayFast.packedGroup 2 0x2d74000c009000300f4000c0330003000c000c00700032ff4000c001000b2fdc002c46b000b2ef4002c02f000b00340a9400197ee0006001800197fa00060008005801600165f98005800600165fe8005912e00164fc8005977a0016002800f896e003e54c800f89e600b2005c0030017002c5fb400d8006) (ReplayFast.packedGroup 0 0x2000e0048003804e00f2000cbeb0003000c000cbfd0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2210000010000000102002010000000000020001000000001101200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2210000010000000102002010000000000020001000000001101200002000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2210000010000000102002010000000000020001000000001101200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 48, 56, 60, 96, 113, 160, 169, 181, 188, 220, 244, 249, 253] 0x2210000010000000102002010000000000020001000000001101200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
