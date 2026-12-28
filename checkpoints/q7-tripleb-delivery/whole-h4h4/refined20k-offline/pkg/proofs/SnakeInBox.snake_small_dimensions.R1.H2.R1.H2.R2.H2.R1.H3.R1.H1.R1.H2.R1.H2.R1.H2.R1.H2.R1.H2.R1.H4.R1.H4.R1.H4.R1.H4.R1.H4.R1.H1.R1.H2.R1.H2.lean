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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118e08b81190589116e6098c050afd11662d8857688a327b44f882c0888b15dc21fc397072a0afa21ec21719a6084a14fcc8714420a7c512438b871a0e2c15f443988d211dc21ac9eb152d10be1aa835b058910b68b6917c86470c8c7c9442786463e42212c3231f1d108e1918f8c88430c8c7c542fd85fa3ab220fc2fd1d550fb617e8ea887d70bf475343e985fa3a92187c30f1d3d0f9e1878e9c87cb0c3c74d43dd861e3a621edc30f1d2d0c4e1898e8287af0c4c74043d5862639fa1e8c3131cf90f361898e7a878b002c73943b3864238721d8c3211c350ebe1908e18875b0c8470b43ab830e37ea18dc31b1bd50e9e18d8de8863b0c746ee4327863a376a188cdcd064e0c446df43a5864e36ea1d0cc7b12ad0e7e63b8940873731dc3d1438f98f6196202dcc7900b50e266af8a96870b301434c887e86eb30944a98b3686e331f4050836d88da04221b2c6f918ba23321b0c7af10690d4e41d879910110d1600388dd116e245a1a1c2e70d2227dc342433b821a31f2197cfa91f560bb64aa82ed19090c8e7c380011f110c7e63e81090062043a020cc830662010419c431998fe202468c8806862f37cc6fa808f8d36023c64343139cee0bbc73c430f9d261eec74a430b9d5e3ac417fc7d918fd0bf675082f31d45040e7318e61199638da080ce4b02023932005c00b1cba392c726818900160c541908e5d0206383470e8e2f00160c840c38e5d0206397c7218e451c6e38ac70d832f1c1506267108cc71c45040e7268e4b1c0632ec702400b8676040c1908e1f062a384418f8e01063637c40c482ff06160c3c18982fd001645ec8bc8d808017002c6c742fd85fa3672189c3171b4d0c3e1898db486170c3c6e242ff85fe37520c4c3191bc5040e1908315030e0c6c18e8e331c6a38847118e1d1c1a383c7018e051bfa37ac6ee810306220c2c6de8dbf1b7236b40c48daa820737346e38dc902060c8a19dc321062a061c7238e491c6e0cac7178e1d1c1e0cbe6fd8df3196637d2195ce371c42330c7114327864e36a41728daa864f0c2c6d643238e8631f2190ce1305e2385218ac187063e37fa0c3c32106460c54188830b1b9e37446e48dbd1b7e36e46d681871b550c8e18e8dde86430c6c6f6431f863e0c7418c8de0863f0c6c6f7431d9bae000c6ec431b9bca0b9c6f3431985fe0c546e942ff861e0bfc6e1430f86260c3c6d94313862e0c4c6d24317862e0c648bc91771afd0c660058d8c862f0bf46cd431585fe0c446e042ff861e0bfc6d8430f86260c3c6d1431386260c548bb91751af90c560058d8a86270bf46cc431185fe0c2c6d742ff861e0bfc6d0430f861e0c448ba91731af50c460058d88861f0bf46cb430b85fe367c185830f22e245bc6bb430f80163612185c2fd1b250bfe17f830b22e645c46bc430b8016361a17fcd9505fb31e46c8400b98ea360a004c0091a2e002a17dc0091a2a002a17cc0091a26002a17bc0091a22002a17ac0091a12002a003c00919d6002a002c0051946001a179c0051942001a178c005193e001a001c005193a001a000c0011936000a177c0011932000a173c001192e000a172c001192a000a166cc7b18ee323a162cc7918ea3232160cc7718f6322a15fcc7518f2322215ec00b18e6002215ccc6d00150ade635800a856b30f400542b39872002a158cbcd00150abe571800a855725c400342a992da001a153c96b000d0a7e4b48006853b259c003428d92ca001a145c963000d095e4af800684a3246c00142479232000a122c913001508f63e68006846f1f2c00342338f92001a106c7c3000d082e3df800684131e2c00142058f0e000a0f9c6d5000d07c6368800683df1b3400341eb8d96001a0efc6c7000d0776362800683b71a0c00141d58d02000a0dac679000506c633b8002835f19c400341ad8cde001a0d1c66d000d06863358006833719a400341998cca001a0c9c663000d063e33080068317188400141898c36000a0c3c619000506060038617000905fe0038615000905e60038613000905ce0038611000905c6003860f000905be003860d000905b60018609000105ae0018607000105a600186050001059e00186010001059600185ff0001058e2f6800882af17ac00441478bce00220a1c5c3001105062e08008827f1544004413d8a9e002209dc47f001104e623e8008826f11ec004413185fe0012083c2fd0009041617d800481eb0be400240f185ea0012077c2f3000903a6178800481ab0b0400040d1856e0022066c2b10011030e0b98004817305c400240b782de001205ac16d000902ce0b58004816305a400240af82860002056c13f000102ae09e8000815304e400040a7826e0002051c0b90009022605b800480ef02d4002407581660012039c0b1000901c6057800480db02b4002406b81560012034c0a90009019e053800480cb01dc000406380e60002030c06d0009017e0358004808301a4002403b80ce001201bc065000900ce031800480630184002402f80be0012016c033000100ae0188000805300bc0004027805a0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xeb43408317074e0c9c35d83a51b6e329c6dc41899c6e38ec0c4831c818b38840628e228e5706dc14982768c1b414430690528e532a9c37683888e373b7c4218ee0891f123c15f410f821e31f238cc83b06c10dbe233836f107e0b3238bc06105891c4e5da8b811ab91aee35d8dca875f0ebc72a47118b2644ea387c59322711c361d78e56862f0c5c6fb46818d02381a385cba717011c2605082a1041d1c1e0fc8ccf03f91c0e2a0852f19211bd68878bb722210ca60a686f4864b0ca42178325029a12dc37ac0c303f51b767ff835d20011b6e79788a31e611b5e8288a4d20a51b5600282c48da73db414b8f6a8da33cf479f8f2f1e623c8c6738f1a8d9f3ffc4ee90008d9b297c6494335866a320a365cc8306721b2665283348d8f0b541dc46c581ae176c13b46bf97fe2fe464946bd88f62a5a32ac2d50b3a12e21e2ca49148a324a1d8c2d109ce12f21d5c2d50b1e12e21b4c21b04290d363ee87e30581075e0ec81d7057d0cae3dc882c80ab015432a8c8486430d3464243158fe21fcc16043138916147c25c430f8fda1f9c16042fd93ee27cc160418798fa0cec65c81128203101c2018c9081ff3ffc1b4900080171af435f82fd061e0c6c748831307620eac0058187062a0c847398e611cea388419580ff1c46398c3818df481ff37ec70781011c4638847318e611c06381407f872b18f9040670e8e0b1c3638c472181011cb10eae1d58e2b078a040c71f43b1878a040c1d88e431cb6002c73a46bf86163aea35ecebd1d990f5e1858eb886370f5c35e83af1cb60c6c1d88e448d7b39c41d78e551c9639347378e63199a39821d7c31b1c8238fc195831d8622389a18dc311075638b2188c3af0d7a1afc18d831d0d760c4235fc3171bf11af63408e088d771aec63e8dc90ca6371a35dcdc700b2372235bcf79000e3dea356cfb7000a3ee2350cfc513291a7e34f8c7d211a11cc845469fa11611bc846469da206149c8824593a26a164c899469ba2ba0bec8af43b3a2ca00248b343b1875638c41d98681062a38321d5c3b10d360c5c1d5469b8d02382a341c08b154e321a340ce03014a381233fce611cc61dec3ba82cc8cfb021403c467b9eb20a047ad467985e20b1233bc633101519ce3d788328ce3437c27790e08cdf27f434786848cdb1cc4391466b8f760294445820e86ef0ddc4ee8c828cd313141604667990e0de46b38a2686f3287c643436f905a082c418422986f20dbc1624225842a083c04c82c50452089464846658b720564331c6250c4f0264162415982b2189a330d05120a617bc5338c868cbb019c03581f68cb3028c03a81f68caf321421782c5009613fa327c3f501de0fea326c80518fd192663e87590c62191e3b282cc820f320c19c8041098212e408380b90589190e0af820e8c8306ec03c463f89ce13a4162463d818e032415f4637893e127415f4635990a0d341a88cab08de31f20a1c9e713d20b320a0c00502860504180463198fa1d640ef87548c5f09b413b8ce9119918ae5108c868c53163c24585828c4f087410a4625841e084c0598623843e0b12310cb93172e0b54198461fa1be2d34870461d94c629a4166461b885e0d3a30cc1f7195e07ea293c527172a320a30bcc83190e0a7c51082d7073d156e2ad855704d516161bf858480b3016432b8c848a7716c429d46158efa1dfc64946138d1e1c7a280ca0d0a0100e601c8c831301184689e85bb227d183e41a8d1f1065183652c8a530599182e5a78b551925182657e8afb05810d2e1a58c848c0f3b9477c46059e5e088c79846038ece1da42df4111822231f2300ca29190d08160da8205058117fe34385028bfb13d464845fb8ece213448b45f99676355459f45f7a2360bdc88e45f599be09b22f9c2910a3517be828840b20a517b686f90e116b62d7416645eb822631f22f3c37f0af517861bf857c821b31f465b810c8bbb408c81c45d5a1320bd484d45c3a286170a2e8c5910af5173663e82990219172e680857e8b8b14dc8a745c38a6e4532237cad908de32122e0c7d10f6a13322dfcc211832324a2a8c4850aa116ce2d9875a8b7b09bc66d826a8b6b236436f87208b67347c3ae459b98a230844808c6e8b33166459b8b571842324a2cccb391ae62cf22cbc7e118b22e022c4c6db0d0916162c7857a8ad316542b1c1bd0af915462d785048a9f1bb462e8a968a9b20f441a4545907a2104649453fa1be13ac870453b837a160a29bd14705f24522299c87510e60b02296c87110de0b02294c8d90dbe1c7a28ec6e70e3d146e0e8826a8a2b20b46a1882e8a2707cc166451198fe200c6a188008a0b06f428244e191b2138223cc479190d14162c8857e86eb126c1ba4503941a21c437386848a03282c16044ff990a0d3c67a834a869f0d3c64244fb85f21712276c29904e9137e63f88d90fc2137a270caad0dda1c7a26fcc7f0c722e4c40144dd86120c0c15f44d38972130405c84e70589133617788650f261e3a264c84d10a211da263c27d038a09c2262c7b51059130e17787930fba1e3a254c1b704e9128613a8ce304dd10162048405058911c63e8847089372c0458182c0892f17640eb818304d51256242858288ff12542d7857688fb2afc5648c9288ef291c23b447b954a2a7c6494479853e289423bca4b059911c63da8b030f1d119e41b8d3f1061) (ReplayFast.packedGroup 6 0x572378c6f10e19204e4098aa9089e321a409caaf19050b5e16b893f1905204682f90610bde41148139030901f0d74641480da1c61902405d0bb21a9202685d90ce884742b48408422900f415c83547bf8842411a3d2d02d208d1e8681690408f3b401480d47979fb23fba350cfd91fe90e9e1d386a08d6f1adc350478f9e6a3d223c6cf351e9d1e2e3618f1e8f133c2478f47879e123c921f4c3e91df11e167618ed886170c2c76947839d863b4a3c0c77921ca1e8486647798d3e1e84868469f8d3e1de43ce90ae8d3f1a7c85e47798ee6108c3cb90828ee71b4c3c7906c8da71ab43c690588d5b10843c59042884310843c4902e88430f743c3901c87bb0cbc3699006865f0cbc3568ff0865f0cbc1d383dd08423e72197c32f1fb50e9e3b883a70f0a3d823b8c7110f063d2a388c6cd0f023cda366c6c30ef23c82361c6c30ee63c2a361c3e90ee23bea1f4c3db07d23b9a1edc30b07b63b52185c3cd06163b1201ac00f001a0b9402884dd006917ee46f80070bf51b062378ada80f30b9c0638083039e01e22c4ca090d1a0b9c43386b10b1117fe17386a50bfd1a6e48887a48cbf2444361465b9222197a2f2cc670d810ab6633865a80bb0ab402e41358bca04d2188c3110f7d0c9e1888e51064e1b3473443cd86220f3434d8e528d771aec38847bd8d761ef23d4c7a90f79201686e90f09007436c8784801a1ba43ba3fed0db21dd1fce85a90c88fdf42d486347eda0ee109a3f4d04f20c91f9682690648fc7413c83147dfa09a418a3eed02320751f667fd90108fab3ff480847d19ffa404a3e7c3ed1fc90c8e7aa83228f9b3d5c19147cb9e5a3d023e4cf2b1e811f1e7968f428f8b3c0478a47c39e063c5a005c00b1de11efe72883cc86231efc1888e288f7f389471e441fa2a61efa1f3d1510f7d0f5e8a99158874b45448ac40c5818a3b6a005c0c500163b7218dc3a51d8d03163e183d7083e0f9c062831b1d1d1f0e1d28eca8f830e9476447bfa2aa0eca2e2d1450b891c4689887108f7b44bc388470fa25a1c3a3d8d12b0e1d1aee88086ba8f5343fc35d4681a1fa1a023d3d0fb0d01190687c86408f4743dc32047a1a1721a7e3ce90aa884f42242134425a10e10922ead0850baa1a7c84945d58baa42823cec7970f3a41fc34f908e8f3b175484e4797a0d21e3e82a878da07e1e2e8158789a0321e1e80186d39fda1ab61978fd687db3e941f643eb9f460faa1f2cf9f07c91a867cd83dc865f108435086ad1f320cbc7d646ad8d5a3eea350c6a11f910c8e7b4832287a33d9c1e843ad9ec60eb235bcf5f074d10863c284210d6e3d743698f6e8d6f1adc7be47859e8e1e0e79987819e3a1de678387739dee1dc677183e99da20f6e1858ec0879b399c193430b8d9a0c2c1f483db1d1239941e6430b86163aca366ce4f0d37389471c43179b720c5a216cdb7062d0ece21683b30d36458a1d9c3b322d510b621686cd0d364582366c3b322d11aee35d91190d3a443235dc5f722491a0634091170d3a442a340c5f72245190632091150d3a4422320c5f72241109e213869f212d109e2ea90a4884b109434f9094884b1754851442388461a7c84844238baa427a1f6c3ed08460cbc7da44238d5a3f0a1f6c6a11fa10fae1f583ed065e3eca1f6c6ad1f810fae3508fce87cb0f941f5832f1f610fae3568fbe87cb1a847e643dd87ba0f941978fae87cb1ab47de43dd8d423f2a191c32307ba1b4c7bb43dd8d6e3e121e8c42707a21b4c7ba43d18d6e3e0a1d6c425075a1b4c7b943ad8d6e3e021d3c423074e1b4c7b843a78d6e3dfa1d2c3a507da031474683e4874b0c2c75b4327864e0fac1ee83d11d150c9e1858eb4862f0eb43408317074e0c9c1d286ba88e72bdc3cb88650e8511be237847318f911162d6844481370b9c04d86408d17414482986610d991a16173868b0d0919ce41d86728edf0b9c04080788cef31fc41f86768edb0b9c05e809b00f11d8663f8b8f0f422022337c2e70cdd16061bf858f0b0a338c2c0467d85ce027c03c415d85ce19020a2c2ef02ee05740a246138dca184a2cdc2e70b11140e1738502801300242cd435386a631fa26cc4d909b6083a1ccc39908b112a613e84a888e30bbc2384113819e0b9c04e8381038619f202fc6ff10be0d0a019cc7d00be00cc089475f8e42349c393475d84da3354138475b8afe341c2bd47598b02338c2bd410d821a04422e0cb030b8102ee17880ba8eaf001c48b4755901631fa1dcc3b9190d17a617b8bd085f70bec2f446d985e21b623a5ca27190d0b0e5118c868003000416146b9814a31ec35c4749944a321a33ac0030ce912061778144876f0edc64343bb8776321a1dec3bd190d0f061e08c8685eb0bd424043bf877e321a3a3c2e700f10cc61988c828e8b0b9401a4301800a0c020bac2f302e9154e17b855280df000c037474385de1e3a15dc00705750d261a48c8486730ce46414337866e320a199c33319051cfe4048c7e8e77200c63f473785f631a21a8c35119091cd61a38c848e630024637410b821631f2084c10918f91cb63ad8c7c8e1b0b9c34245f18ebe31f21eac75518f90ebe3ac8c7c863b00242f840c587aa031473581031cc2398c736876b18fa39347288e3b063a388406c8e228313388437e8e22818b1c341d78e4d1c9606241d78e4b0e1a031418e8e3d1c4a))) (q (ReplayFast.packedGroup 6 0x84a4f0c2bf0c7a1d124efc2691e8917f686f90e10ce217f24eecf2f11723cc24edcc83066a33b419949d98a3e320a363c813155a2a9c64186c7190d275e04e8746935713dc1628b5b135527562248c9093a7204c54b49d18dd2430a4e7c0a107f1273616782c481f703ec07c81f493970ce419a863b10261c7a4e4cced0779271e34a82cc8e031c0437f82c0938b042465f810a938730a45fa46c99906147c183842f0d92041a1fcc3fb19e60fe24e0cc87078232c41dd49bf85a60b124decb411a7e2cea4ddc0a107f526e664381dd0d0926de46b86990e3d26d654b83890c6926ce4308c0517e926c60018415058926be2178338935b052c0fa49ab80060b324d4cc8305aa041a4d3c05718f926960a584b8850f0a1c0fa49a38a022fd2270c63909c126865748c2517e9267e643865901160ef24cdc33b00d204224cbc989063e193c162498f9fd23214804900b0d9e3f543cb498998fa045c04b810e91f723d447d45198a3222124c3c46d01420fd248fc7c1018a3bbc776891f0f09191e3b18646816f07d405b81f8930b320c1678338875f19441d7498382360474648497f91fa21324bec6e30e45241e2c8890692f7321c04689470b3a33fc1dc4979a0e61ff421287a90dd21714861892321ae170c4bbd0eb0f4e1ec24bac2f30599166e643859b058524862168920912b1bd444a4779924a22c418b88af085a1de234fc925116210b418b88af0d3e433a3f6c9250fd9108e45889250845203637a880c8f471bd43d14973885a22c44928317115e1a7c86a45d5924a17523e0c42d0f811ade45786b687cb22bc1f243eb915e0faa3e7c8af0f9d0c6e216831a818b10b40624421862e22bc216842120810cbe21688af062e0cba1d3c317115e10b41d3478b885a0c5c3c546cd885a0c5c36646ad862e22bc21686ac87bb0c5c21688af07ba406a185c317085a0c2a3b8c42d062e1dc2388c317085a1c447a443e9885a0c5c1f443db885a0c5c1ed43cd885a0c5c1e64103885a0c5c08146c3885a0c5c3618f248f8b002c3e247c380161f0a3dfc42d115e0c5c3df47a98dea1ea235dc6f50d751ef637a87bc8d031bd434047a78dea1e9a3f9c8b10fe51fbe45887ee884b24942124427924a41e42134971916242c2374c8b121650b6637286e905810b5e16b82d9190d25be0af848092db0a4c254496b85d20fd24b4c8d712b1259e162863f05a612ea4b2c17702f60afa4b1c2c50c7e0b4425d49618306061415f48bb8c0a3cf2324cc7d02e6191432448b9917622e4166495f931632124adcc7d08da043c19d809d00a20afa4acc8fd0fd623324abc2c31aa21d224aacc7f0eaa34ec326490f954e243a4a9cc83007a20a24a7c2971206084a11dcf2f04763cc220bc40f082e32424a6cc8306b600fc19b4947990e02342ce83b68ac716c42b149439cc61dac7304327990e40a42f7832692830a4c0608270927f0c5c21683db0e36181a49ec35706b2324249cc42f05be0d421dac2d7076a023c31549379fd63214806900f126b1b747f989339fa63f72498d00920161b747e98796925f1bd486c88eb100a1ef43d3892d8b8a24ae3d885c3124524a62c881c50c31249e2378acf0e69002e2168ebd1242002a458d0a715fe42a2216ce85029e3a1a18bcc7f062e18ec21648af915e22c46434925a0fa068c83d4923a2b6107a490c31b01891abe37986af0e1914d629a8516923f1c6c75f491d808e00e43a2491b984e2be45fa491988de2b2c1ff490b92162cfa027c04f00a631f45678c848def1bcc37b82c09127314c4494917858218243db84c28e5b1cb40c983d4922b349439049138ece1da46494911990e0b5c487c6990c55166e693860085530aa414e82c2889f31f43b186a90e59011601c80450e8906be357859a8347068c55e844f1905068e55d8c86812706bc0d1871c80f7024c03d490b851a2cda1afc35f0589241e2d785828107020c3b6490190760b3247dc83d106123ae87590ed0a7e432c86948e58e363ba2193d0310623411482d41038622040c19348dda012236e7ee8ff2870b23841c2441ba0a2106c82948cf8f5e2cfc11b8834919742fc86948c598fa028408448bd874a0f9a455c32b0f7222aa45bcf051e1922ce2c885828cbf197c56f461d823231f20f5d0510c3a414a0eec1eb03ba1d220f8c60103e218aa0e6c1cd039e0afa0e1c1c103860afa458cf9505b23e5a457cf9505ae3e5a448c4e5112109ee141827b19211e463c88742915b1ee45da832b1157066441a48a98ca231f2453cc7d05320422451d04920bd01ee03d87468a370a4c28d41a18e76068439f48a197122e44649489f976a0caa44dd0c3112f435c87548958f521e9c2e287b1074a170c1f3489397721cc2448c4e31921223e44f82cc911b3c34791488b8d221c32443c68d0e192216295851691072adc31c88818d32238438f487b8b463242431c8d9106d214e38488530f762cda429c5b902c21c22428c7630d261c8a427c21119a2084a426c8d5106f1f4c46642b38566324a336c68f0cda166a417c21d02aa085a415c467108220f42df4829866633bc19b4827843e026410848258d2a1d8c391482391aa20863f088cc891f2d245a582cc842f085465e8216891b123424742cb8596000240fc15b0901207604683b89037124c40cc58f0b05205e04f88158102) (q (ReplayFast.packedGroup 6 0x2396376889f91ee21b44314819a0e61092402c0530e891fb613f827919211d8606b80d906e51cde27184c08cf7037415f45eb8c7218ec19845cd92160b322b6c5db0af910f6149843c8abf303c39b4557838a09f40fc44af882e0b0222bc49109260afa22ac8191036124415f443588d210ca20bc16902ce215c48b4373954e10d21b3c0cf01a60afa1b1c63b0e750cfe3f687ee809f013c63f428186c60d9c648424186fe409a0a3caa7152d04d663e810f195617aa033c06700d607e2099d05b00c725c483785d4809f341c2ef899d009e018c0a3837303c207b42af85570ada174c140827d04f2092c12082490fae285c4c08a9708de0e2464289950296008400c899900d218941e387210c7618cc09984fb09ea12b427284af066a04d456583f7087e0cfc3a2413585e231f44cd8057067e01645da83f70ce61ee46188417059904ce1e38c851906006449e88290272324429189db08aa115c09a8133006a10fa20bc94b16710f1e092876b18f908ee31d833483cf31f402b85cc80ab0f8c81e404f80c6051c1b981e11a0e285c2ef899d152e11bc1c48c85132a052c01080190abe15b4044806d1302320c2e9827904960904312810f078e10fc20b8359069e013c02a87d7129e227a031c5570ada12cc2b685570962341c4cc8a170bbe26742b683730abe2a5c237806702961d842ec90f3133a2664047808704b2177c2b6855f1a0e285c54b846f1326264403389df1c461bbc71b83cd0116409c1b981e7071232144c08c830dba3f548288feb1d7a08ec178867b1e0a405c833856f224e2b2c39e8765207a0fdc03185ed05d6432c4bb476198fa0bfc031829718fa043c069843e896701d405181f8896301c403b81f885ff008400c82930c4909663918d190e4906ce41f890080c7176487985d30b92177c2b6855f1a0e285c4ce8a9708de264c4c8899900ce021c4ef83730dde022c81381e700c6023c1c48981132a08ec17890670ade449c2ab8a1b03661f5c2ec90f31a0e419c8288a17202e177c4ce83891fd632144c08c830dba3f5433d823b0ada3bcc78287c51d7a24845088eff1e221f2c18d8e230dde38dc1e6878511ca3bf47868f290da21f343e787d90bba157c54b846f132626444ef8f5107a20fac7f08ff7201a408481a87e30fda44f42b7912704b22b2c81e83f720920bac82f90cb20e6109437487f31256201212cc2590bbe341c50b899d152e11bc63e81110532016444f41b39fd63214779846f029624bc8288a17202e320c36e8fd50cf63c143e28ebd1242284477f8f110f960c6c7118e37079a1e144728efd1e1a3ca436887cd0f9e1f642ee8f5107a20fac7f08ff7201a408481a87e30fda11bc0a5814f227a2b2c81e83f7072a10fc82482eb20be432c83984250dd21fcc0d982ff0942034c40241b388de320c3b08d190e4a1ce43b2889f0bda25944bc84a1216e009425a84b109662e3c27d833503660c623b0c46f19061c8c38f87390eca18ec44f85ed12f242dc25a84b109661d8427d81b3066924be63e810f01a610fa495c7510532227a402ce4b127e1e1c79c8f4d075a0f947ee8ff32012407c818904520b641bc2ea8971218a24bc86b90bf100a42dc3d4861f125506ce49e81b30575286e3f088d91435277e01080191e8a277c3f0825d11b2043c31288f91437248c4664979a0a244f481e83f720920bac82f90cb12f1284638d8eec933b155c3418aa7133a1024643499d90262a9c5568c87076e0b5464149998042006431180990175248e43588690581247e11b82cc8ddf398c7308125128631f232cc07114210dce1b98e231d7a31fc2ab856d0cba196411d82f1004200647828d07142e177c377862303f618640fb8e37011e022c341807111d21c8c38f902707123d6c0cd899d190a3fac4cc824f1a0e285c80b856d1de61f1473083cd123e3bfc78887cb06361e144728efd1e1a3ca436887cd0f9e1f642ee846f20a2157c89e90670ade449c2ef8f450bb2092c7a890f313d20f44565874107d640f41fb8e4b1fc21f7c175893f1fee1fb48658787201a17b479c89228ddf0dcc6838a170bbe2a5c553837f190d0dce2ab856d0cba1bbc2ab856d0cba01dc03981f504960904370837318f91bbe0fd81f700e21bbc3708c7d04820dce2f5810f195632144c543679ffe0d9c8004363a0023ffc1b18373143332143678c8286ef3ffc67e900086cf0ddc1b38c84900f201c2114a1793f20dfc6434999a0021b744cc8c82933b3f544ce8fd292ef3bcc3e2891f1dfe3c443e583230f9e1f642ee87df0fda1f043c2913d1e36213c7938ecf1e7a1e0c7a88eeb07a23bf41f58f0d1fc23c8c7fb8f39201a248e7a69021075a40d41f290491fba417c7f990732012109480f86e920621fcc82287fd20b61ea483785c50baa248c4b885c3218a25da495d0eb0b8a1e9c4954a1580ae042a508c07703ed15e62bc8d050afd0f5663e8acf07a9283e160899093d331f4149810e91171b9c346885913d11146228888a941704141624a0983ea01cc0fd4a079e463ce244dc7a70dd2226a4bbd0d712ed281687587a6921f30144874623843a188a4ffc5950b0527ee41d87ad106927b62d781bd0eb527a650186b30e19279e01e83308c530dfc2d8862893cb09cc660826a93c732141908cf3069516ce2d98c7c8b4b0a4c11085a50142) (ReplayFast.packedGroup 6 0x276c413814d085d2bd602083c1029a10124f3c44d13cd2b6601e862095ab10141dd4aa38fd61c4a146c28b04ae2fcc1468aa315aa2b62576c29306ce09c256ac25705162fcc1468aa3037e2b52146cc83051a147c2938c7f176a2bb2146cc5705192bb63eb8abc94572a9c51549498f1e1ada146cae3051a26f44a482ed17e62bb414581bf04ae06d40ea887106f22b545da890b0f76085c4ca4af3800a188c513814d03f5085e2d88827176a320c16a8c850b220014579801b029a087410b892903f60a2414a86fb04fe31fc64187d717022e3c25b84f3127a272a579cc8305aa3214162842f0bea01040178813069e11bc54b428d8b22320c0df817f000a05cc247828d16b62bd416a8aeb096e15940a68bb51422242c3dd899515c6262c1738c8508ae209c162842f15e52bd65f9828b04ae166a579c03913b52bae16a8aea95e318ec63f4079813e0e0403c4aed90ce2b8a575c58f09812ba615f863d087e19f2572c52b02012b8e5da89770412242a1e1c40506fe0f0a155cbb516b605fc0b9848f157a149c56b82d5096d0a2e14582ab137925ee226897a95c32b444494a778b621c221e6c0d918fa392c4a183da83130f3406cce211c46062406c8c7c854f3c3c7918a7684af095c15389bc8bc316c42f04adf8b620dfc3744a5b8142296a56ec8491fed2b6e04781f495b316c41bf8ad917d6177c2b44ad98e261f5c63f4ad79906260256ac5d90c512b4e2d8837f0b2a15ec68785688baf122c2eb839111652b36685857c958b217442f82c09583122c3e54231885e08c449e4379990e0de46b282c2879b0f3408189431c992a8e6438aa30c012af65c08d62933f321c1bf85950116267c2048ced07752aee59e8d57167d2ae616b82d5121d00de01d8061066900be01b802f066925ee64382d512f50ec616883b1199e13024bac41514c625d2559c2c505a6134a4dfc9bf080a2acc1624ab585d616e44c34ab38c7e0c02114cfff04524002558c0a115392abe1d68f391e9915d62ba856f04d92ab6056820e9557018c85f4a9d87ea33fc1fb4a9b864e018a549caa715252a663dc8b42921f243c6434a95877201d41e04a938d3228aa548cc870d322a222eac7f30baa10b445783170da641c21d6c7f307590fb63f983ec8d6f1fcc35b43d18fe60f423e6c7f30f990c8e3f98322865f1fcc19743dd8fe60f72547c58f090a1302545cc2714212a266438c050c550efe64382c5080a0b3c1df497592ea0b12418c7eb11fa20c208fcc7d0182047c087448d891a147c28b4a8788be04a408a4a85852209aa541c43f0af527a663e80a113d10e0e1c189f9190d270e50089c280db0ffc03683f486f710ec1bd8432914f31f402b88a69503072c1cb809d0edd29fe0a684e9097d22de79e86d10db622da53ec5910b5a0e440e2858294f316740fa450f8afa143c2bd4a778c0a3ce248fc1a1123e1cfa2c6c58d05f529d648187b9113129c687390e90c3e42dc404435fa1be43845ae8a3281ff3ffc80080ff06bd271e4e38c86907b20f4420847c94df3174430897e94cf0a4c10980b3041d299610e81fa94bb02e426049c7938e11e2325c64b0655296e149820e80ef01dc1094a59812a0bfa52ac22104363242529c0950269293e4338342949b1a9c3424321990a0d4465583209497219443382c0949332142a180570e69275622989d48f6f1edc3a1485b90b6246a4d5cbb509fa2e02364cc83062605343644217842e08743314825935634644124a47814211941fa47f39eb61bec7ac40c58fe603145228ed6818b03147764a459dbe3b8466c8ece946b405c80a838313f2321a519d0df12ae4382396c6b50e5928c66b18a96945b321402b84690e6928a6347870c944f0b14311808b144b12c42598067017517d6641843b05aa01020ebc1d708ae1202137c5f504dd288e6438aa90e91288661687308ca31944195482198b223e436f8820943f1b7c4664a1da0b6417436b903d0f41285613e863d04d91e6e5da81b30fae20e2329cc7f10761e6c39f40598ca6016463e4a118f722ed459b49df811a07d20f9c1f30e390cae481832a93571a543b1872483fb07ec65a81fc92e3321c1df8cb5078125a64c889930a591fbe1368cc504e51b1e04286c68f9716442bc47c78f961f1c7978f311e4e3c6c67346e988ae163c3ac41ef8e4207bc38f427784fa071413b42b783a22502159c2b7056505160a58144884f109c37443e5884e1fba1d6c3ad07c91fce0628eee8dd31ba43f948e98dd243123b9c5d520ae41c21f6c423115e0c5c216877287d70fac45783ed1fcd212e1f58fe290930fac7f045d58baa25c2212d075084919ee06d867a903b17bc64381eb1096212434546e381b21b8c63e46fd81b21bf463e46fb91d231fa2fcc0d90df631f21a3c5f9190a2cfc59d8bc705da0d1a228c16908a11bc636f89688c931184237846d133231f2243cc870b3a207220bc1710c910ba642f86910de105761c0809f010a0572165c48705d20b2a0b6c16d082d255e27c89aa8727255c64341cf839e036c1c9867c933b21743c987db0e8520a64148c82873f0b5c1cf47858f821e12281c68f0d66140a4cccaa70dc22a5a4bccc7d012a043a39bc5270e6d25de4c98991058124be63e8111198a042a495cc7d05322852490c5250a46324209ec13d1921240629585390fd9)))) (q (q (ReplayFast.packedGroup 6 0x142601e8744850b0a14229858c8a0f0bfc3d04471818209f439544238f6a26721d3c59113490d8e6078c0919250ba635882e8865f1b747e9431995f2316461289b285ff1e5c3ce427b90ae2164160426d92762c7211dc7b50985081647f873081c7071407186ed0a12143407186e118fa1b8c135829281c72a9c07141a188461ab481e86d7100d039e417866281c7071458981a106323fac63f80e711b23d1475e831b018a1b4456988e11e0a3c443e3832313023f543e78c8519061b743ec853d1d9e3b5c38d8ee9159a3c342eb8f5107a221247fb900d15561f7428685090a0e142c27e85352196315c5bb8b7320ce1bec5da82730fde038c14b8c7d1c9638dc412871912862b64410836f0d9a1b0c81e8f1b02e63cec30281eb0bda3d341d3832f08421f7c1d6880712622b5c81b90332092411482f905b1032018c21388e921821ff486b8a7121d61a0435d86290b8a409c45e869f0b86203438741a1838a085a09bc14b0901040668f867281cf039c58983190a12141c2c8874a81cf071464280e7190a14e40808c7f0fae2c4c27e850b0a1a14245b58981132626444b48c830a661fbc07185a504f209fc09b893d0c7606844e540e79626143428485070a1613f429c8885020231fc3eb8b751302039c1788695040a246c600823a840b320c2d280a10b6209ec533842f1395039e589898116d6143428485070a1613f429a8af9020231fc3eb8bb501ce246c61387b90da6242c1368b3e81cf27d428485070a1613f45b58c7f0fae164464180a10b62039c17f8a67097210bc0a7820484db053c48f420586c60cd2080c10113150686102873a82032c4c4fa8bb518fe2c4c3eb8c7d190a143428485070a1613f429a81b7042e260462b8b6b1326264454b8b0b01c620941368c7f0fae193457c8c7d104a068457c8c010ca60b345f2810083432f6c5f28591020212e40a781a084db164407384b9029e11c439d89770c761a3c33787330b35039e5b58c7f0fae193457c8c010ca6123c166862912760a7c58e868f0f2a25da071c27d04da039c0714b0b8a66256241dc6330eca1d7a410cc2712061ee4485836e863327d462b8388841721b441041a18632068448f82cd04162cfa071c0e306611ece43787438f661d0a329cc7f0fae2e3c329436f8e320b34322836e88b30e4422c475598fe20ec3cc87548d9321ac585423b9906164425c814d0d9210bc11d871e96331ebc5ae8aba962707145894b1798c223dc4664b1591e224144504b138a0e14243e5464d98fe20fc319864c8c5f1a3c177897684f7320c36580c106ae09ec317491b98ae27d44b4891a96231bb4370851b18f9066e0cd8722961f193c31248dd9fd632146418fd50dba2372586caa70e3d2c2e3598a289613295410a4ae38d761c3c5714b0588360b1420ad051082a414a498cfeb190a3f7c7f9893093634144829841b136207aa0d7c68f035d29e6240820103f5166e2cd8a790e45010e01c80428327064c38e4b0396a62d646494b0190b206ba57bc80708462bd62f7902695e73984377803705892b8e2e285c3117929c686590d314e11ec63d885c2827b2b646b1413786620cd409b813c95b327ac56589988da7167c60084b88bab28d40e380d90ba90fb651a80d9038e0fb2211ca3501b2071c3f98423115e0c5c21686d320d524fe0e380d9127d225630888948ef3071c06c8a350fe61de234fca3501b2071c3f9869e8c8328d40e380d90fe61bd421688b1124a22bc18b87810c8125ce51a81c701b21fcc4b9479d946a1e723eeca350fb9177651a85dc884328d406c81c70fe610821d3c1c701b20e9a3c5c0d9038e1e2a366c0d9038e1b32356ca35038e03643f986ac86170364185477181b2071c3b8471181b2071c38843e981b2071c1f443db81b20f6a081c0d90205181e0e386068d87071c06c86c28f8b071c3e2400b838e002c7808f168f7f28d40e380d90fe61efa2e2c6110b89170e30885c295af28d480f4ad3838e3bfa566c1c71df92aae51a90208e970e4429d429d812611dc166829d0e95010e021874490f716ac43d4a938f5e08f455d488f913a223a53cc1a30661054e0a9848087bb318437688cc865f071c51a80d9065e1e743e183dc925b18443de892c800f001c648471395f21c4a3c6c78d075928ae3dd882c9417052c53c491991f2215441140618112018450548bb885e20a2413c46b0639186e5c08d5d1316186c64147c39fd20ddc7f546d1838e3bfc3e145d79e521b422cdc7231a361c9a2c2c1c50f9515b664389eb154e1d220e3cef3038e3bd2287cf1b1e4e22ea1bcc3910b620aae5668576851b130466784bc851704ac08542578c461c1a112d05b1555085e2d885d6837f274486b4101851a040412b828b037d07562d88584837f06fc2c88ad30b62166c50b850e82030a2c12b810106f206d4571410182021f5c63f4101851a0a2c571837f0b62262c64281d5036a076c1738d63132a26045da890b0f721eec12b8ad7037e05fc0b98b810a4e0aac0ed81d5036a0b9c0df8c7f0b62149c2c284570202113456c41018b1e178416a85b112960dfc64282ed130e31f400282170ada17242e98a9311c2272c1ad835706b2089414481011232274c1e042ab937a123c5ad8aeb05aa163c22b82ab1456279c57a8813104e2bc401c871f18fe1bec4708af2904f) (q (ReplayFast.packedGroup 6 0x209a5dec5dd0fbd2c960de884e8b8f1a3c12c42858b8e0a12117c35506b608ba11acc2b122508be11a822e904f0b741a84529811e14a22dbc5b7104d28963118a250589287e46c8a1e948711bc234854e82a305240a881d692ab2c9416244f38a7e439a270c69909c10a1e46a8286847313cc27d4235847208d4162415582aa0862452cc7d00ae0a842c642f5823a0bd20d6c6330ebe06b44aa45fb914a17ea23bc6b508ee252c6188a42944b021c51245a98b5232425ddc05913c52ee60de85b10af52ede2d48826976716bc0b0820e940f053416245219e1a281c1d642858a420a125d5c7850e362cea541c5b11505294e63e811714a51eae10e8baa8f231eac3c8458d98fa11b42c64baf8cc62eb6026835b13c52eae0a686188867118421943d19e720f425cfc189173d2ea680687dc974b252436d823095ef108457b4ba1890a16b42bd46cf8d9e3f525cfc78516750e8648583a0973b07ac82d4b47990a3fac36e8b46915323dc3f58b9a8e632b2461789050e610f5645483d487af0f5c20f4b9b91ae0f72088c09702210aee2d8843f0b05049e09382ba93770e444dd4b4d969a398a4ddc4651375109682d8424973319ec2f94b97864e1092469c8d30e452e564258ff6971b016423349d7887e275a5c5ce630c2a39825c3c59506fe14ea4ddc5b113752e162cf8c010af11c262d881d30e110e8e1d183a907f5211e3dc890a874b0e941f3462b8d1e18aa422c845108e324a5c1c059106510d6182843496ff040c3c14b7da01a2b4a5bac39116e92d465a8903096f7040c5bcc13d1c992dde2ca808d03f10da6144836896eb16b42bb4b45a182434c87687a70d760f5c20f89cb0f4614fc87349ed9fa627b2588c13105ba0fda585c04b00dd2c067828f0d0f0e2d12574d04b20bd27b63508b3115ae1b3c7f587968b87439c2e149c7890a16444f642319e0a1b344a48604845f08c4117893c8dcb008404a862482f305e40b789c68d931b9436447cd98ae25a44e1461b98ae186a0ebc0170026075a105c8d90415051624481c102890fae3e683ea86470c8c1f547cf8f9a1f3a555c3230f9d0f5e2e283d6874b17141d247dd95561f72570caab206d2b4e5559034818b031456943d19ea60f42566ceeb15990a7614e8c8690b706f442d4ac798b22c2a540c1cd15d11d2e482874a94fb1bf458849e793ce320a10bc1bd042d29be2428a7c934f2b1c642846f1596269c1a549ab8df229ba228c16508a11abe4fb86ae8d2b1a3458040bf817e1a52368c90d15c102f605e8a8086fb149c4d542cb86fa0b2a1c7c059071d0e6e0a7839a87430bb41d043278da20c9a3c7c59507161d6235bc78f0d6d2dce0e5808103e91db6040876c96072c0c870433b809604ac19d469b8d362e9204dc08501352c7e4ee90ea8e231c4435b49dd963e437a45ed0eb224e22f210ac20f00d60852102cc2b04090a9e79c878c821b27741534037805e00dc0864b71959628c25b4c66b1485039e2d880e68dd71b9c37582c096cf321421782c505b60d3a239c7b508e52d8e303878696c31b9c4bb478f8f1618143c74b5f95961bdc5184ae38f4e1e8c5714b5993a242fc86b90d321d6439c5abc7a70b8528be642898a9423020422b456d88b628bc2b649519862254457d8a1086230c442124ad7a0162b5a31dc5db0c752d4e37f897696a33f745a34b178fd62c5a4eec9dd1e71224e17588928e1f398c0958e608b871aec3d185c50e1e0f5c2e1841e964311b45904b4d9cc2225e0968896969328a41604b2f965e31f24eec6db1e351b065a486b68cf3437c87085ed09f213dc33c458d8b1a31f20efc1df0d71152e0e885db0555017602e854a85730abc15c873d0d8108b627b84c084573cbc79889dd045a08ac36a4b4b91d2435a31dc461060a18ea38fcaf10e3d2d26515878e931f07442f044bd897a342c25b42ff9faa320c6428feb0dba0bfa0cdc19b0e3d255e5ae895686ef2b5c1bb898e94fb176c53e4b479fe62cc25a2c6051e712d0e2428584883341448298411882210646484b419ea20f424b5c5ad057e10fc4b54b3b9dd22b3259cc3c904212cce1aa898496430e5c59045e78b2a179a357c6910d5d2cc68048ad6965f0a841b84b2d810e10ba352c1bd0b621742342c6a50d092ca63c18606839307240e582be964b01ac05183f88edf027c3b746af90b21aba4b6c0c112d90d0e42c834296470d541804b21813a0fd2384c15b0e112c7e3a290e0963b181c7874b1b85da2cda589ca8714a92bd646e82c49457181c3c443ff880a0ffa4bad05120a6106c4ba4a1d8f46272e38785c290b716c442d497594d225d2334c30f0cd1271651582109367402456b9030926324c456b45f18b7e2fd20eecc7d0ec607742f848dd990a0b741aa834e8c4f274489388dc87ff0ffc1fd82dd0c4d0eb67a683ac934b0b1421783009277181c7878f22925b01641958c7c923f0b8c1fa491b8142299a46ed0d721d622f63d3892c9167149c55e4897825e32422e8caff15f2174202dc05900b522561718000912701b4217488591ba2b5a42dc45711651dc63b886b68b9b233c2e64821922602942d9479d8ffa274444b88948e9730b4449474589ee13e416246d388ae1f2a368d033208a287457a905a8d3f301442d4695807a00d231dc3910886032c219458d81422712285c059030d) (ReplayFast.packedGroup 6 0x122c4c58c8510c2115c012802705ca0354685874d117e09a412f825b132225dc49181db036a17842d88563190e2a9c32489990c2625f446e876b0e72198c1ad834b069e01bc5da83df157a31fc10787fb031a20c245dc2e712ed2186439887512ed1d3612f80b30cbe0934685899113262b14362c14d14c91a3e64283051309197e059865f18fa034c06784568cbf31842fc89bd12b116a63f08a1e81ab035401582be8517321c20289c8816702cc4ca404998fa0124145459b8b1e125229ac51f0a6902ce0598c8704d2097c13244e19142165a1b2c5270a3e2e02132c58f06fe099215cc51f0a7a145a132c5b10b0508ee19c81a302a507ee2d4859a82a70cd457886cb0e41038e30487b6816709a412f80b30f95037e28f80e30a2d02ce12f826504b6093411d8c7d0d8a02cc2fc826901a6033c63f8aa718ba27d454b8729190a037c46c81fb136e13843168c83112a1f844c883dd05de0b0444f815283f72a9c62e89f5152e037c394859105760bbc09b814b03f6081c431815312ed08ee134825f18fe23f411d42878722216a11dc7e111b20f743e580de83bf217457e823a83930b8c523415394521a3c51e82590572197c0ef40df90ea21cc4bb40cb97ee1802059c26904be164406f85910196030463e826904ca262c642824d04be03240a98c610bf227e44c08c7f0fc210fc2bc82ef029602cc55480e1152e07d4143897710c2017c3a6836481bf160c2d840b3890226ac0e481fb03ea02cc06f88ba82a7320c4c041498292054a4b7c14b12dd0f5663e88fd0df20f52169c2ed05d62a2a116c2d3045907260a5801703921644504497b92f6321a300c1f10c022984166440186fe10142004bc191fa0a5c1b8489588ae0afc21f88838592225224ac5ad092914460a785108c73220c47086991a5e18e236cc645107e119a34bc6970db12016064803d10092efe4c88993069a182455e4baf931626047f58fd515b92eb62e98bb695ab1f5c4e6caf9176a2e0217dc7d7176a2af2141c28305f51d1e05b8ad4812302344e6407f80fe02443a34bab8b1e121438e493992720b125d1cbb50e312d5e4b285f293a710ec4e94b4584fa070c13a40898fae0222393c48b0bb21612073c1bd01cd1a8e07a8131096d16a657887268b4316842d446898d121a8c3864665804200640db866494a306245284b018b3a2f6249fc93f18fd288e53f8cef09d10cc651182d706612ab663e86e1159616ca53cc0c51d7a0c6a4f6c5271745241e5d78c8485b70b6c642423f99be08fa0d6c1ad18fd0fa60de8906820b0414641410d87d20432402c0111009126e0b3849a875b0fa41d6480b901631fa0e5c1cb160126f646c8c7e904f209c64248d38dbe2efa0a8c00f02a122a65d68c848b9721544544205978208120bfcb4516ad05e60bf8178863327bc18c41d7801e075a2a4cbb50a9107662e5857680f70e5c0ec80c700f51d3e14b874e8edb06ec3b646c993e21b22174c9f105d1224e5d58c7e910f022c4e446bf941a221a004cad117620022353c76711a517c635f85f08d0f252c4de44318d0e1a9a215c9ed1905088e1118c86815f02bc55640db81b610ac21885910a7508fe11f825314f10376642889305d60d4206dc0db01ba115a5edcbb5170126162178487990a0d3c656835087731bec46c8270820b321c1678985020a25c2163cc8705aa121a111c2c7077107de11181f697b3022c0fb4bcf92ca1282524cc850a86015c1a48a488e5331743944b2998fa11b408543bf990e113401f83be901f0e442a54171802e004421f85b107e9050e0b781710286203a523cc8508de18d4656834e903f06dc0bb814b103d26ee63e80d708ca0e441498a471376028418f80ef14ce0b1252bcb3b0e3631fa528cecf18fe3af438d8b2893bf09f42ca81c513bd27360e28595016d20365288a57192502265738088901723843aa411d98fa047422f810e89a70b1416884d29013202440643ad821a0eb2279c9cb16ae202c27987a28627053c164831285b70c841a5804b00a20b1416d82be82ab08740aa45138336144a16fc2c5085e0b7c190490f93ea2662341c813190e10144e483c10d062732394c9f50e5101ce0398bce822f321c4fa890e822331f408b81108e3f0ee4198808f0e3d041e54a810697af300c50089a097ab0a5c5e64bd391da23fc1e24b57a19643048698a7121da2d5a1e1c2cf0785261e2d88986869333dc1a44bd1858e137444a4089976a2af2034c08900d20fea42bc2bf09ba20123a1c8570e8520164b288049393321c4e483ba979f321c05189c916e122de786850f1e5222da5e6c7bb0f72083a5e5c699154e1c8a5b8c0a300e60eea361c6e116e1181e175806c821b06243e08ed716763c3c361810d0c0d2f2642f870c88d331f423480d7114d2f1e4d882248e233c6c3884b039606437a353c6a70e192c06006838b010b02143a34ab78e3631fa3a7c0a50e9e04224e0c4051381250613e81b71281181e0c487c11dae2cec3c1860716023c1436686050f1927664ec89948e3b16bc2bd4639956e18e438e44e9829a13a425d4baf905e209c5d74bc58f5628925dfc8fd10c512f64fc89f5177102d60a58618816302d405884bc94bb297425c449b89361eda4ecc5d9091614f44ec40e9869603a439a4b2d829a2cb24ecc17d0a2e26044ec482786aa))) (q (ReplayFast.packedGroup 6 0x1f02081c1030f0910163a38c86836b1014643410d821a06d2439c93919091f6e3ed8872919b00545e846018c02321a44ac4dd1129220e62e88e48fa71f4c47688d111990ae64fa82b8887b028421e46898de61a22437c1b912dd1e2e5998c8286070c0c441459b86fe166a221c4430f15197e1c8865e8b2f2bbc2cb4805861220121f4c48507d1126e437849a923327c452641af93fa06ba167c2dd059d05460bb8150922f3b5c55b8b3a91271f1c449432396820c8a449c91f0645202623688088ee33c6c30287c88447088c4c544c582061f02186cf1b0c0a1dc2111c30d1d7a0c6c0628917061a3af418d80c5001613147828f110f8e1f3c45b889312be088c63f49179e36294430287cf1e7a3c9c7888f131e0a224c0818e4d18c21bc442f885d12ed088e0818e4d11f2088c434886b12ed1db635a8c3114e913162e5830c88530b44365430d9d7a0c6c062800b190a0c347a28aab123229443e388931e22040c7828e4b098a265463f897d033e05dc0818e4b1282321448b8429145a1db417182be922f040c725817714a626444c9827b020631fc72689170206392c50b817116f6076c643844d1906260248bc695122d294e4b2843f0ed9294678d800b0c0a1f2248cc00b1e261f1a388c85d10be25da366c86910d625da262c0c1052612a2186c309061a131418687c1018a002c184800d1e8a20147678ed714ae3c4c3e387cf116e143c2e58f04898b2aac3e080c5001600343e38f1318fe20144be430d820639341868309001a31fc75e831b018a1314062800b061200343e38f13100a25f2262caab0f9e3d14630880512fa3c4c45b850f12323c120e5cc7d012e01a4085419588c210dc4838531032a2c220c9c6cd0e21004e00981ca80ff01fc162418f831e064a0ccc4c50f6a20d40cc85cc88eb0bc44ee42a5837a1eaa05dc2a508ea02ea4f3c493074d1c465d2871092e7320c16a89e68e172e2438546d58dde1c3c36a867e8187030c30c44f3a16e42fc47587a70d7613cc1eb477992e61de48744401804610024cbcc7d00ae2cba07ac2dd01ea0fda404cc7d01420a4c48d89968e0f20244e5445995fe2be422c40878042006413e8623010e06dc3834a2998fa03041498a528eaf237c3ab49c1990e0dfc4e04a1f872212521bbcb4706ee2cc2314c5d90c51282637e86ed04d51e5e5988ad70f861e5a464c35506b6039a151c2a3119101860308952858f321c22682c6936f1aec1d248718b222e820d7c871035d107655f841c8573315c34f417d860e05f415c49158dda26da439c87311fa287a392c9150e4907260e48c848137033c04d49ff811e020439149f9a0a2297c829431d86fe0c7226bc4d7041d0cbe7f58c850fa21f641978848882b106c20a86568803007416e8400939316445dc49c58ea21d4c41646438b5e190a4dec119009604524afc893031238dc0818e4b017a257c18d89bd16763b5c7678893031238dc0818e4b0df6271446c8c7e938b030414c8bce92bf2714171895e938b31fc18d89bd16763b5c7678893031238dc0818e4b0df6236406081c509da067c0ce898b190a11b439a8994937b1c6c63f4985990a262a1e1c01d078525f6767871b117d24de47088d91e0a3d1448fc8b7168108de3768b0c841b08dc1068832921b3214230890691eb25945424689941a1a22443c53311a5101620288870589233e52887889193151c5db406b813201ac10944999842233a015c0170022126422240278056009a3eac6af12ed1f463e887d50f863fda1d7c3af18f9231e15f843f123d19465e1865082e311b405082e302e11e0e0c4878291672ed43f588b2917f3b5c59d44a5894a437a2e3caa70dce171a186c1030dc23932000c30d0001153647a854c906f23dc41b4577990a00840118576859f008c00e82ce9177213c4e2486198b22be4551480d984a27bc5fa47e985120a5464843b18762188a2c0c5ad090a16023cdcc83130114d618385348f1b20fc33a47719e4e3cf2347ca97140625da1fdc8f5121a324a035c06b01460fea013c0270e6915de230868e87073c14302877083b32dd40ec85ad190e15dc553838314611e2e2268c87102627d454b474d93ea051a364c5b114b51a9e5da8a988cbf0e0c1bf8999190d165e5c78596859f10141678b22896727d4259463188d63242309c2f10c6210bc5dd45f98a4e2732259caa7146110765508a30863b16b44ff41d98b5a0762159cbb50a7a165a0c6cfeb10963fdc3e889370bba2b4c82487e9067e1ff482f881913a2435c87587a70d760e944e587a321ce434c85f806320b606348224007a0a2414c20e80071019097e46c8222849b265452342238fc20f72104c6c912ed02ee2a3831c80e7321c259808b00e602ea0edcc87011a1654111418d9fba06320dac78b0c0a1e320c6cb47206103561aa835b144d02ce3d7879a80cb437c1af84a71411009632f826904be009403280b310e622ea059c2ab0b6100964c080b30cbe232424884930cf618f41b38c7d15fe231c245898b190a218422b8025004e03542428d0b0e9a09a412f825b0bf20934641818d10d2082442e85e10b62158c6438a17154e19244cc88dd1586198c1ad834b069e2ed41be82ed157a2cdc63f8335167a2e245c884ab056607d404786a6831b320c059865f11921244249867b0c7a0d9c63e8aff118e) (q (ReplayFast.packedGroup 6 0x1f065008a171755089611287788f7b05dc44a455f954a238c2af47b1980a2be4525880c8d7f2e547ee893f1fe60cfc59887fd10221afa3d4cb8f1726149c083470d900622f234ed0b70d3912c685b84b08c4f2214313464198fe1c32258c4b111d61e9c0e3864107ad1e060e3835f14091dce0e383d68c4f40c420f9045067e10b4313470d8e1a1be4630899313222b144bf470d914a32144c546f59d7a040a313c7fd1032189a34ed0bf0d39168e3ef88a3067e168a35fc31710320e9444d81c68d3b42dc25888eb0f4e071c1d286418d76184640185370a7e432a2fbd0bf09611756356905d0ba9178e82d87728b8b23a4400459391d2436229bc9d1100112c64e890d8885b412c830441fa0921f921f3c7c10f910ece3e087c68017002c3e34317a24e1ea218ad1270f79071e89387b081b3023c38640638c8223b418d8ed70f062b3478685d716822b745be904920be20644e890d71e462abc7ee8ff3166240c4822905b00c642fc86990ed0d02272c00587c70f9e21242ee87df067e200c35d80d90b8a456a06cc41f07ce03642f190f281b30c5451a80d9038e1fcc49288b1062e22bc21686f50f0243d41d991130d3a441a1d9c5f7223d0c5618a91290b2644da18ac61122820ecc8ab8537229506562208305032901ce3048314801b00344eb406780ce12c40394349959e0d222dbcad3190d14e629c85b6875f0ebc63e45778dce1afa29ac16502ce25da241c4830a6906ee2bb8c84810b06ec04247878f0a1e1a344c8670d111226244886e8f470034402449b82d2126a367c9350d9d1e160c487848b5717743f1436d954e245205dc5ab0175027604e836c864f432c81e83270f42018c85f90d311d61e9c35d83a513961e8c8738a7121be438442288068ee3002c3b842f588be0bd253fc36d18f9173e53f802518c2265c47e86f10b9e217c4bb4ae1900a2252408d03d10210dee230830506f520464088471209124fe81e87e50fbe41242f79027091911c64258471127d207633089f910392a5e731877b1cc129fe642898a93fb2e74031484596ba13e44d8481d908a2072493c591119a134a367cfe9190a2e5436743f9813210241fc457785ba15da165c2cb057d23362c88a7e8f3b27d423d8a968f2f0b9c4bb401b8032006c07f447b980a286460c847a8d9f2df4367848c8c0f181c03145a39032449c3ce4349990a11bc1a489268b07168c2c144a58f2e40c2251d0df094a27742518a9485f30be430a47f19e3627f236dc7f10db60f4200bc37f002e124446647f1963a29322e7c85d0fe22e6a2dbc5cf0b6d2b5e598893e89a313445474ad385aa163c54a4935972a24d2246cfdd091927f658e89fc957f2c745b14ab3969e17a2558cc7d012e0f1c085448d92721232551c15111292a8605085b116490f0664382d50b1e0f02524cc8505d611b45244a57804a3d12510c1d114cd1b9600c86e4875f23f41d741dd853e07741664a1993ea2fd221ac387087610d2360cf1b0c0a1b024afc591178924d65be893512bd1486302852093fb3c8c215c605155d01de63e809500ed0dde1bb842a937729fc55941e7804a079a48fcfdd123d1ede02c8a5687fb0fdc68283fc862b0b0418a87b680ef01dc09a446583a231f44dd829308ca01aa4b7cfdf0d41253e21f849492031eec36447dd837619f23e1cc5317622882395c27519ae09c2303d03d064d08a62d6860681ff03fc1148a188e432ea423887dc8d0706244be8ebe8b730bac2dc846d156114ae38d8b7f14551436767896e891b2df44af84718f863fca214c805057d0c7e63e80a1063d04e62ec8138868331f402883708667320c1aa8428827331fc4a78c5d02721f6c469887512ed04e610b894f148a321c3948c5d13ea19244ca8981190604e44a7802518fa31fc441829301420c7c0db850d104e16c4312413998fa06dc4a7802518fe220c2d288d91906147c4fa8c5d0c920a4c050810900a204d455386ed132a11c43958683091a09fc29c852b0682240444b813906661c82246c48d05ce25da199caf106651a0e0128c7d052602840848051036e0bbc2c8848b057514a614583818d0614a2042c09f07020212315cc8713fa18aa54cc0590ce52a16641835505a20cd253cc0510229203e2d8880e948b074431440e39326038c4bb494f837a2b021d8c21f0c7e0ec211cc93d045e08e2091c9dd024617f20c4c18916762b3452287829177253c45d448f8b4616ac49e426d859a123c1364a5f9082297c2f44a7596c62abc3024a6598fa392c4a1830a94c33af4081453d976a14f45c04a5f964e2cac41a4a5780ae20b2321c5ad05d62c820e9c1d30c85179e2d685e6851f23442874227851e089c04a821290e31e0c51546b1887e21c21b6c05706d9083e05286b10d6631f414981d1041d294e1688b2294a312fc67784ba949b3c6c3028f2307a112f62c884bc8207040c59d8acd148a2dfa516cebd16fd25be2628ed7159a25f475f8b7e912731fc75e871b173d1f163e2889286471f0446887c70a1e0c8a309c6131909257e8078ad2927f403c57047dda01e1f72425d00d15c11f4642587d09273212c7fc484990921f4248fc8491ff123b653c8f1091cb29e4789400b94f2002a062c0c51e2123460628f128f8303140054787927e1e1a3c4c93f0f111e1649f8f0e831306243c247478312) (ReplayFast.packedGroup 6 0x9c4331874503c21a8a032c5ed00ca1bec41d420d841a0b321b0ce371d7a1e0a0c9cc590fb6234c43a8976805f3c1471b858b1e1a3b3c0178c7f0e360d840c98f4514ea3af43c1436198fe1c6c7828e370b163c347678f1b0c0a3c8c1538a2b1d7a1e0a193ce3714c9040638d8f051c6e162c7868ecf1e36181479182a714563af43c1402f805e2d0c017859102020dfc2b14199954e1b84481882506dd064e37688d9162e1b32080cbb5219600bc4c58feb207a43cc7828e370b163c343a380c5116e0ecc8138c7f0fae040401785910722158a080d067032604041f5832f0bba1a7444289808327409c7f590f3149a16c41f5832f0a0a177457f869d157a2e4c4424101968224dc7a286ed162e1b32017c02f0202321c2ce837f092904060178101038a166a080d027207a229471b87471e0a03142c58c7f0202220c7a287c5131622dc5a0832f1fd62e5439086cf083e27d462b8649005e14fc3eb871b21e642dc7678af9184e1c4c56a8fd5110a149c4ca89691fba20448188a1914de0f948228bf720ce206429b81930f722ed43eb87c30a9a266456188a083273af424288cd190642dc7828c7d1c9a105409990bf0b2613cc40387a105fe21140c9402f914a38dc3a38f05018a162c63f810111063d143e2898b116e2d041978feb172a1c843eb871b18ae40f487990b71d9e432c57c8bb50f72309c3898ad505a62cfc6418fd5110a149c4ca8fdd127e20442c883e5064e17bc3c082d506fe419c40c81bf005e2be41bf88a505a6049c63e8986805f40a4818818d208a437c09984f909ee1a0c0da8af3100e006401787a11d7a186c17f846d03310c9e4c58af9176a1ee461387d718ae26441d0895d0cb6211c38989932196220c87990b7190e409c1938c2715f21f5c62b896914322fdc4fa88a50c922b545c8870b05a60e445468a7b0e9616c44c383f5104231f2193d067103206fc401832705fe049c7a2871b1e0a3b3c71b8e4d1d7a064c54b867f071e19ca0ccce4b0325049e5538c27176a2be43eb86e1120606bc4bb8825033104060808127036e166a093c8a5131631fc7828e370b163c343a380c5116e29341d983eb0202049c7a2903d065e3fac5ca8721204e1b3c20f8c8713ea315c324853f05d61f5c38d90f3216e3b3c57c8bb50e262b547ea88850a4e26547ee881107ca29bc83388190a6e12144668ebd0f061b0417f86070f4242fc2c984f3100e106c4d88a990c35049e64389f518ae192446c86ed0fae315c57c89930e2622cc64189910a662b1c431802518fa06dc14b80a1087a0c7c1d84101914a38dc3a38f05018a162c45b83b31e1a29341f5898b065e3fac5ca87211e3631fc3eb871b18ae40f487990b71d9e432c3898ad519063f544428527132a3f7449f847110220f9408085ef024e1f5c4c889930dda236429983dd158e009414b8bc118fa06dc655804b014216c424c41279e8a1e048338819037e049c85b90cb103206fc64182d50bde0f9436e8fd50c0a3c6c7f5903d1e0a3af43c186c105fe40cc30390450d06170c403837f0b62437c87083f909f213dc3a28af300820ea42104127a05240c482281330d06201c75e87a10f062072080d0b7114a38dc3a38f05018a162c45b83b31e1a29341f5898b065e3fac5ca872118fe1f5c62b87131faa24fc7ee888510220f94865871b21e63b3c643902713ea1924080903d0fae315c3898fd515f2264456a8b9119061c2c4c990f3216e1bb446c853307ba2b1c3e985b1004a0a5c47f8c7d036e1b9418f868b014227740c68b0f0722419a080cf4511623d1481e9031208a2a9c45287d718ae1c4c64186dd15aa2e447ea8af9176a432c38d898b1fd643cc85b8f051d9e38dc5468a7b01b63af43c186c10b220e442d882ff08ca14ec3d08b97128620942498491037e200c09386fb107617b48758ae321ce434c85f85e302020d82093c1b71e8a181478d8f051d9e38dc1388aed052e392c20b85d506c20fb409348b1a0ce20640df8803064e0bfc3608ebd0f0520763b782fe87530ea44e78e4a8f03036c1bd4499953a0b743124101820207aa1b0c1eb093207ac40e8360892b071424a43a187422a2a351c6a314a51dbe7828ab70edd1a7685b8c87204e1b3c818841f208a0cfc21688190d3a06fc099880320a2414c20d831714d21e041d2472197521c8436e8932915f31f41498563068210fa452cc851315226e17e868490e30f44302486f98fe3af438d8870824704b4091436997ee286210ec1b706d105d610e8174876313541d84375931a140c1ba48458dde1c3c49344a794aa22ea10fd0df06be129c10f8b008edf28ac302894888bf2e3c3eb8b80824f43042c988eb15c629bc538403398fa19c44ee831f0066117c6488a55024d1a0e401817e8b171d1c34142e185c20b1226bc8e50a1d0c061b5830089ab135426b42e185c226fa141c58b05051906320898119051906320898b0ede32122e2c6f3149d170e0df90eb0f4e1f8c099833f217e171486985c28edf1e8c3b780c7100a22523b7c7a303a20a443b7480588ae207a3b7c4a902ee10fc3b788948abf31242af472d95961cb223bcacb13d611da3bcc77900c502265c78088900311b405089bc8f87242456887c28fe7392c3c38aae8e0f1c1c4db47e5a1e61e9a313cfd5091a189a3e4c917051d1f1e47989091925))))) (q (q (q (ReplayFast.packedGroup 6 0x2be46128e4d18fa22944a887b9108e14b459f8bf5056a001c2818bfd061e038c4e6823305620bb44f6869b0735001e6128bb515f21ee459f802f18ae28044c989510a5a2fd415a856b0b92174c2c887311302229464186dd1c6e1d1c78280c50b1622dc1d98fd50f9e3d145a0884913163fac56e8ba9038a419c86590f3216e3b3c643902918fe0b545be871b0fae0bec3858ebd06ca2e445c5823115d60eac1168a5d075a24c417f816f09de13d40a787a5000e038c19d842d084a170c2ff85ec877317640174375a16e1b3c7ee88a31fe6206425881bf217e200c0998317208a0f5c81881c716621e9c00d8b1e81b31acc06c416fa06240cc814837505fd018e64182d521be438410f84f916b62d740b782f0805f018c522802e84770d6c1af876304750bc664182cd0c8e0bc4217823a87631c3c118433b800619dc37d8a26824b049419d82c486ef1aac2d9431398fa012c0958b28844b11d410f4063805e018c393420991b21bb458b88690411061611882fe80c700bc4528063030a320c4c04185838a16442418183030a253a0f0c6fb15b5018e0f08063190e04f4017821683c32be44c0837718fe00bc63e8c8700c6164464187d703c2140c112831312ed089663e81c50b22089428d41e1805e22946418307176a147c1bb806318fa309464389ef18ae262c0f0431385de1ecc189836686ef00bc09c88a4824b31f409289788577398c73086ef0e1e1dd415d828d14a20b4450342bb8dde2c644ab86870cfd018e0318c27190e22940178c7f027207143eb8af9176a260442382d31906066463e848b0b220c1c64389f518ae19245538293014208940b8853904e60ff428d80df0a3209e413f841106ce0b5c3178666844b122c0c281830575018e8138e370e8e3c14062858b116e22940178c8718fe04e47a28b410f8a3c3478d8f230c0a2abc3e885dd154e27d481e90cb0e3642dc7678c571302320c7ea86dd1fba24fc49c80631286262c3708feb110a209440883e5044a00bc10b4225a0ce243c40c8993132206fc40181051c960c9c36082ff0c0e42fc4758ebd15ee1de4538841b0d020d7c3834105976a1d4c3a887410b8e19a2031cf451e0a38dc2c58f0d1e363c8c3028aaf1fba409c01788a5060e1b7464381b7154e40f486590b71d9e31f472685a50526028475e827112921a841bb9031208a085c8338591091605c42d8853b0a72084c1cb821b12c2282428c87ef071209fc7f58b4d08320894031402f820a06f42c885e1076231f408281bd005e321c1bc813c876304140de85910762178464343b1805e229408281bd0b220ec409e85630f960e542498367115d0ec608281bd06f1035e06b84348743126c4bb43618e06154a18ec2970f6d064e62c86ed113d04160178c57020a0fa41b08981020a12140db8193063a321a1b0cc7d1596197a0c9c193005e140c1b08b0712ed0d860c9810518fe00bc24285911906229428187d718ae30a456a870b12d21f340718bf7029e0bb4528894b09d61a9a106c4d306fa21ca082c02f032630a457c8bb51326211c1068193005e315c57c899312a214b44e18c29176a1ee459f82b50e62211c50088a518fe1f5c4c08ad50e16320c2938b9105da321c08282d513ce0d84370854d083a324a1b0cc83052606dc2d8837f0226005c1b08454841b31f456586e112060834396844f15260b321b0c36706810bb65c887d70526315c5da87b90a06066407187f7106a20cc478805908fa1d841b8420d92a214b43b641939e0a38dc2c58f0d1e363c8c3028193041a0a9a138cecf10dd083671b88ce832726040de8193190e0834242831c841b00bc7828e370b163c343a380c5116e29341d983eb18fe320c7ea8193190e40a424682d5114a1f447ee89390e42280462b81bd0fae1c6c87990b71d9e432c57c8bb513160d9444289952062083457c8bb51322315c4c98c251402236401286ed0a662b1c12f87d317ea31f447f8435083a138415a8901167d08367a2810520ce083456586e113a6010475e87830d820bfc3d2842d103217bc132837f0946170a106cc8305aa279c0fecc7d052606f42d8846d0142005c200862506ce0c7a082c9951906321c16a81bd0b220e1c21d85f514e62a3408285b70e3e188c16286fb029a07f20c9c8a5037a16440178193090a0fa41ca820d027a31f414980a103a60d9c1a082ba841b064c0de8591143d064e4528f051c6e162c7868747018a22dc52683b307d61f447ea8fdd12721c8401786d718fe262c44284710fc6320c5008c570fae2be46128bb5132627343858365132a083462b899117222be45538a0111b2009437681930a661f4c4318c7d101a0a5c47f8a4317ee11f4450854f072227a41a082870efe27fc3ee420d85da3d145da90cb1fd62a9c01786d7114a320c36e8fd50fae1c6c3028f1b21e642dc7828ecf1c6e2a3406d83610d823af417f903315d20f941d081bd114a0a4c1dc82710762209441d85b101422f342e6890b167e347c10643b1837a16c41c880a106820a1c10981e30fb90e8663e8e4b12861efc21281bf10062a3455388251286320c36e8fd5037a16443028f1b216e3c1471b83910f0214ec81386ad0bc642fc47590d315c6019487342ed827a31f40f0c293037a16442d886490142246c52c8bcd042610bc59b8b3f05da28e41a787610096) (q (ReplayFast.packedGroup 6 0x43ac12e80a114b219c44ee821314aa012c5434063914a260464186dd1faa38dc3a38f05045a03142c588b70f9e3fac3ec8c7f0e363b3c75e87831e1a2d8c4388add175200bc00385d90bb600cc37090f320ce338c86585df216e2b645658c8720522df430280630bbe17642ed8ad91906321c16a8acb0fae1b845da89030f7230c436c8ba3106a210c32f86a503262e044238abb132a1fe4178814d01620402031cf1b04e20a9c44290310cbe17bc0ea86a50fc62ba40c9833f103226540df84b1100642fc18b813307ae1e940e382ff0f4e1b048758f4511b2018a080c4f902e900ce4c08fd51c6e1d1c782822d018a162c45b87cf114a320c36e8feb0fb200bc00385d921e6176c8338ce30bbe3c3476790b718fe3af438d878316c621c456e8ba9020a00cc0ac8c7d114a00cc236903d020a260464186dd1faa38dc3a38f05045a03142c588b70f9e3fac3ec8c7f0e363b3c75e87831e1a2d8c4388add175200bc00385d90fae2ed487985db20ce338c2ef90b70f720a4c080902716fa107c19f812314ea3d1452b88f70f6e23120accf1b0c0a04041389027054e049e49f833f024740f47f58fd515ba432c85b8fdd110a189c408903121be438440c904516ba13e45e384b080670414452898119061b747ea8e370e8e3c1411680c50b1622dc3e78feb0fb231fc38d8ecf1d7a1e0c7868b6310e22b745d4802f000e176c83390cb216e1b5c01981050dae22944c08c830dba3f5471b87471e0a08b4062858b116e1f3c7f587d918fe1c6c7678ebd0f063c345b1887115ba2ea401780070bb243cc2ed90670b92174c67190cb0bbe42dc1048f4514ea221442587e3067e048c080902680673c6c3028271054e221442587e3067e31f414985d921e6176c83385c90ba6338c2ef90b7020202842d885a5204e2964818812315d23d1452b8819049e06fc019870c8247393463e90b720622ba440c81bf0962200c85f831702660f5c3d281c705fe1e9c11890eb1cc639843878122820b2294017800719c6321c080cc7d052607540898457003b034c1a040079316001c2ed802e800f31fc452802f1302320c003801d18be04147a281010fae17644ca890f15862b442378aa713ea2b642b0856b0ade15641148a23085e037427f8bb500b223ec5da85590ad61f5c57c867315aa132c0c9820d11422bac260800317ee0b5c30041058fb6234c43a89768203001c370801d005e317c4878ad115862a9c412806d21961c6c56c906713023f5471b87471e0a08b4062858b116e1f3c4528c830dba3fac3ec8ecf216e2d0456e8ba9020217640174101a1e6264c4c88127020a04041938fdd110a24fc3608811067e0bfc40c87fd0c0e2d62036c5ed1076237c4738b02803b31fc0368c87005e001c4a189811906229471b816f003a3d1452b825d04c2099c44185ad02ba19940ac842f09120b8426e81fc803b42dc8338c870bde3f543a38f05045a03142c588b70f9e320c36e8feb0fb240a42ee903d0fbe0cfc29f871b1d9e3af43c18f0d16c621c456e8b7d1146206429b859d05aa317c53a88852062411409990bf0b26176487984f30ac215ac2b8856f100e1744274801d0f42392c0c2416f805e317c0038993132205bc4438f4482df42dc8338c8700da17bc4c08fd51c6e1d1c782822d018a162c45b87cf114a320c36e8feb0fb240a42ee903d0fbe0cfc8658b4115ba2df44518819037e200c0b7802f18be265456a85270fae43cc38d859d05aa3c34767856b0ae215bc2e985c915d619543d48ebd029e111c3c18a75110a40c482281330b8605fc87085fd100e2d7413c87a100ce0bfc51986c10bfe0e820fec91d059505be2ec802e80db31fc003802f18be1b844ca8acb190e26046418a0113a61f5c2ce82d5176a2be41b2806d0ade2a52036c56b1351001e63f8006803b0bac236806d0fae00744ca837d01b90076493801d02dd001e4528981190600bc1dc800715f2064c11982b1190e0b542b583a703f90ac60db8c7d0526028423685610ade05c4587831f06260d9c2e382ef12ed08ce0178af918fa229400382d30ade261a0d0c5270a21001e57c800682df195c4ca400798fe0ee4017899505f626046418193038a05bc452898b000e31f42b0856b0ab223340d08bb5132a1f5c3dc85030742053c3fb84bf1066132c267805908da1cd20d0ca59124e10bc025846d09fd064e29382fb18fd05be57c89810772262c0038c8318fe1f5c452802f18ae31f45da81c505f60d944ca8c870b3a320c16a856b0ade174c5478737020e132c27284cf088e1fb419080670649001e1dc8007114a260401785db15f2177c5da8c2514021bb44c98991083a15ac2998bf502de2fdc1b98ac918fe1f4c270416f95f22ed464187eb06ca321c16a83a718fe064c0fe4007805e176c017856b18fe31f400383b90b22419c452898119061b7471b87471e0a03142c588b707663f543e78f45168221244c58feb15ba2ea43028f0d1e363c8c5578885109605bc62b8bb515f230948798e4d1d9e1c6c3eb836505760c2c36082ff2066068481382d5074e07f2116c0c50765068685b90cb0dae2ba440c81bf0fc60cfc3028c830dba3f547828e370f4a04cc3418ebd034105be017800718ae2be42b589811906321c16a8bb5114a31fc3eb8365074e07f2003c9810772315c4c98a01176a) (ReplayFast.packedGroup 6 0x53c0a58bbf0e760b9c09b416f990a31f402b8591190a0fc41ec83e3069e0c941e0415d800e32140178c7d00ae027414c80250b2207140788108826f2bc442b410b829a057419484b715fe0d92077cc8705aa321421782c501d2121c25d828d01de052c0f683b7065a215a078c3f307c615f2019c5d9006502b64c08c82813b32143cd81c5000e31f414c859100ae02744cd810b019e034c0a58894813b2654642879b015a0d6c003802f026e121c04e802f0b2231f406780d308ae0f841f78758815b26543cd800718fa03c4056809d98fa0a6464280570212174c2e48591013a05640b78279094102b60e28591190a015c06780d30496115c0ae8b6701d202b2078cc850f36001c01780f0826f03c46424121819e20141b340f1838a31f414c809d02b21b4c06985bc815b07142c880cf01a60d9c4b28457015a04da074cc85085e0b14078848680e3237441782c4805f31f4642846d132a321401781b702fa001c63e82a100ae05fc1a580e9105e32141ad81b7000e31f4217809514b224ac090807104ae09fc24741858a4e2b520bfc02f036e001c63e81a714ed05f64c08c8282eb321423688dd0369042e32e8659021505be1f98174815b052c0568a5081b3269c0748716805f31fc0038c8518fa015c2c8802f0ac215ac2b8856f0bb2177c0b780d9053209a4127817f0b22057463e8299190a11b46428c7d00ae04244cd842f02f905fe23681cb02fe265206cc00718fe1644017856b0ade17642ef816f0ac2321463e80570532061463e8c8508da03620c2c46d039626540bfcaf9184e05fc0a68a5109f21ee41a3417f95f2321421782d3069d03660178c85000e31fc2c8856b0ae217642ef816f18fa0a6402b80d90212266c0bf824902ba10bc0be417f800e31f406c802f18fe15c4276827918fa0a6464280570212266c2e485d30b2217642ef816f0ac226540ba417d932a0fc41a74175990a0fc41ec8487047210ba06cc59118fe00bc2b885d90bbe05bc1258a010dfa31f406980cf190a25a444a82ef029625dc06c81f482df320c5c98ad4805f315c63f802f10da1bb446c883682bb05341948a5082a3027444a402f800e32140178c7d18fe0a6457c8c27013a05642de815d18fa32142368995000e0a640e280570b7a033c069889505de05440a5813712ee1eec093842f133e2ac42e3415d81a6115a0acc17b0f79027663e8299019e0272093cbb51636121a091c5310fd904063a68a310d8e321a058cc910a62269a019c48b02f900be6418980800f262c452898119061b747ea8e370e8e3c1411680c50b1622dc3e78f0d020229344248feb15ba2ea40038033138e419c78d8f230b5e164424281bd0e3a1814511802f0bbe42dc13882a71fba221405886e10bb2013c12090f30ba6172421789952062048c81e893f10220bac32f9045067e206431a84b10a5e136c85f821d083204ca058c8a51302320c080803318fa049c45289811906001c0198591090a06f438e802f01621bb40278591090a288c2178c7f18fa236437681bd0e3a16bc2ef802504ce12240ac8591090a288c1c6878f09ba00d448e8af112ce06844dd4159990e2a9c21c899509fe014435840b1837a00bc05885d921e5049e321846d014216bc0de8591090a288c1498a5903a610bc26e84d905b5048e2ef8acb0cbd0416567865f174104064c5802f000e177c4528981006617647ea8e370e8e3c1411680c50b1622dc3e78c830dba3fac3ec8f0d1d9e31fc75e871b0f062d8c4388add175204042ed810514ea3d14469886910d625da082d06712063fac7ea8add0fae07148798485216e3f744428105038a121456c85e7190d041681e893f1022179c19f8819190e409c2589031217e2e8c456904513f9040608088f718fe1b3412f41019c9a31f4452898119061b747ea8e370e8e3c1411680c50b1622dc3e78feb0fb231fc38d8ecf1d7a1e0c7868b6310e22b745d4802f000e177c01985d9038a43cc2c88485144642dc7a285db14ea419c7ee8885016240f449f88110b720cfc40c9027096240c485f90450c0e04cc17f83b1160902c601980070b22121438e88a51302320c36e8feb1faa3c1471b8747018a162c45b8c7f0e363b3c75e87831e1a2d8c4388add1e8a29d4442884b005e176c8338e4d18fa08b43e787d91752288c2ef90b7016200cc003848503a902c664390270dae40c43f18ae9067e206417583cb096242fc09987a505fe08c4377870f108a18fc67789a4806700cc4c540639faa42dc09340338066250c4c08fd51c6e1d1c782822d018a162c45b87cf114a320c36e8feb0fb200bc00385d921e6176c83385c90ba6338c86585df1e1a3b3c85b8c7f1d7a1c6c3c18b6310e22b745d480630c0a16c40588063207a22944c08c830dba3f5471b87471e0a08b4062858b116e1f3c7f587d918fe1c6c7678ebd0f063c345b1887115ba2ea401780070bb21f5c2ed80330dc22ed487990672196177c85b89030c961b645d18101154e06640f588250fbe17b419f87fd062e0f5c0e387a721d606fc40c88a316fa212c12088850d4a29d44238f451112234a080c5b1207a43cc85b8f05190e40a41bf85ef07f21f7c19f899106ea286c7a28a7481633c6c13882a71fba221449f8811067e20640df84b1100642fc18b860707ae0bfc0e386c107061e9c7a28a571c96))) (q (ReplayFast.packedGroup 6 0x13c03440438f861b84553882521e642dc1af87fd062e0f5c0e38bb512061e9c5df90eb17222e240df881911461a2c2fd89b08077358c013802f0036176c56c85b1000e0a443028c8501b21b747f58e370e8e3c140628ebd03123d143e287d9116e2d0463f80330dc226047ea8add17522a9c412906721e6174c2e481c51e1a164486590b70ad615bc4878995060611bc5688ac3015a01b478d806b120e3c8c55b8cad0a622abc0388885127e3f7419f88110ffa20640df90eb0f4e1aec1eb8a1d21ce434c85f860705fe1b041e680a1013a2c4c550402781b23214643801706fe009c16a801b18fe16440178007038a00941278267010a1b1401c803b057e215c0228af10702101201dc493103d00e6184880509b9009e8148c8501b21b747f58e370e8e3c140628ebd03123d143e287d90bba006c2ed9067000e00cc87988b7168200bc64382d51ac616444a190cb216e0dfc2f7808b0c0a00e4643837f000e321406c86a50b62181416a8591011617bc81486dd1fd638dc3a38f05018a3af40c48f450f8a1f642ee801b0bb6419c01990f3116e2d042e981c5005e1b846b18943219642dc2b589811faa2b745be87e3067e009c81e88a3103206fc01d881f052216c464382d50b22022c6428017038a11b40508113013a0554463896509ba09d402180ee8077392c3c38aaf110a2a6c8188683208a201c2e187a106be277417f8ab706b626541e686c112060b4c523844e80732ee42498039052216c46428c87002e0dfc0e2859100ae0284089809d02aa259426e82bf008605d201cce4b0f0e2abc01c86cf207a1f8c19f803b13023f5201cce371286392c3c38aaf1fd61d1c06281890f8a1f642ee9067116e2d0485b89811faa2b745be87e3067e22148188ae9103206fc401831707ae071c3d390eb06be1d8c3558aac804f0a4464382d5190a280456589d3132a25c4083840708060f4c1e783d90a461fb4243815501a9006e01786e10036001c64280d91c6e1d1c78280c51d7a062445b8f0d18fe358c2c886dd21963fac85b822d004e23640e885791582124c87989811faa1f3c3ec803900ca20ec30283790ac6419c56c807d087e090481e8f1b149a2ebc4ca85dd1e46189c5be8aaf0b46295c4ba817b008901f647c85a910d221ac4bb403983a2164464385e0804f00bc00d8007190a036471b87471e0a031475e8189116e31fc6b185910dba250c8658feb216e3d1401981c50b0a1f145a090f30922124c3ec802700ca18141bc856320ce2b644c0839704823f5447a85dd0d7e0d9c3f94027803607142c88c870bc1006e00d800718fe00bc06c820b052207440138c85060a0e440dd810b0b620a8c073853101b610cc21b8441032a2954022884f013e0a1a013c02f000e321406c801b001231fc3f0820b0522358c0e88af9004e2764487870b132a264c4c8846f158614cc2d8890704be2ed415988ef09c22e4401c4027990a03640178c7f000e006c1058c870522074441785b106fe099440d8026807316fc1b44027990e0dfc00b8591004a021442b845715e200e4294401b800e0a440e28c8501b22be42c885b10546006c18280e908c214ec2488493173219ec4b2875d0866073c04f81e3032a01f40aa8219184e10bc3dd81268037001c1488605005e1b8464280d90dba3fac71b87471e0a031475e8189116e08b44c08fd50f9e1f647a28b4115ba2ea401990f3038a3c3463f8d630b22432c85b9067004e006c5538825132a243c5688ac300da02b478d88c91e46072455788851fba24fc408833f156e20643fe81bf21d62b8c87390d3217e181c17f86c1079a027428d819714ed006e003802f01b2358c013903d20ce16c43708c851c6e1d1c78280c51d7a062445b822d13023f543e78f45168200cc87981c515f23c3486590b7190e40a400d801706fe17bc1328f1b103604241e680f1031a089410f835b0ec61aa4169824d0b6502b64c88aa70dc22be461381af12d20d3450c80e30e162ff45fb814f12261f1c64980ad04b21fd404781f70ead009e64282a305221b840e2859114022b2c09e86c30cbe321c0d1853b02020b5400b897108ae2d5c4b283cf07a6101c2018027024609ca00dcc8501b21b747f58e370e8e3c140628ebd031222dc11689811faa1f3c3ec8f4516822b745d48007006643cc7868c7f1ac61644643902905aa005c5be808b00360f34084818513cd006e7ea8feb003603c4442410b990a0c142d8890c80cb1b84553882500c9042614c811306ce05642de40f19e0a2adc53a40e98ae6207c1ca839d0cf62d5a06ccc831301006e85b90cb190e17bc81e88a3205240c48228425037e1f7c1f285c315362774341801b100e1dbc28340ad8ebe078412c408b990e0dfc0458409077500be0178c7d190a001c0b88997013b034c090403b990e40a42f78374805f321401d802f0b22001c23481c50bb603c201dcc7d190a11b44ca8c85015a001c04e898118fe236463e8057038a079c376859102ba093c2e485d301b20d6c095803b02520d2c414853103461c8c04781f914a903666428c7d00ae0a64012899b176a31fc3f088d9006631844c08109038a079c376859102de27ac553814701b20b4416286c481b3042c5648c7f190a015c21780e916ce0364298813715fe1c2c1be853d02a62e4417c8896826f31fc1468a510a4e) (q (ReplayFast.packedGroup 6 0x144c2e3419383ca1b4c0078aec822f02246438aa70d3230142e089f513020ae408b8993053e26444bb839f14961bac33789451372179435c41918b6207a410941818bb6177c5b0814682df411409980b38bee184409080b307ad04de1af813681b342dc06c4127957a264c304410d8e8625da06cc5f70c2204841d280b3838e048c093853f2196232a026c943176a321c34c90271e8a38dc3a3803303a203642ef85db1302419c09e8fd50dc22a9c81e898b0b6232147f586dd18fe1c6c3eb808902de220412c8825015a42dc578876b0bda02cc4fa8a1713ee27cc2578ebd11262654147832316821f6456e8b7d022a0cfc08681eb12ea06341ad88a9009a0644037410da07a228c40c853702420f5c0e38123037e17dc8658133156a4114725810c8167321c55386e1104a1a6412c80a31316051c568873d0e7226540c981810165064e643869904b21d0439c873d0ece1da40b787d7190a2ed4019864703ba182c2cf8c0518120d8c2a288a10e16119c41c85e915fe0a445e6835d0af60f7c523410d9366043446d418d8ce6347c38c40d981b2321c0c9880f027903660c690cb03a2250c8138c871e8a38dc3a38033207a16c463f87d711c218e47ea8ebd112623441d98aab01b231fc0c686e1032d036683386e1154e02245e5816f104a42dc3b487670bda06541558a171462262c5688741190a3fac72586dd02021f645a08add16fa045419f87fd02420e940e38123037e2064451866101b207aa0cacc8715f206520cbc1d108b20e442d88c87154e152c0cac9f5190e301447087d7176a1a6412c80ad15120a7c3b487670c8e1e643d7835317222e243018599167e091c11e8a4b070906360c68195190e203c09e4195831a321c0c9cc0515f2162462b880d10ca25da0c6c6e10b5e07446438699031a31fc470816f154e2f2c412848508b60e640ec829f0e7a1ce405982cc831b315c64389f518fe1704470898b190a19240c68c8505d616bc1c883f5014a025c4bb418d896625dc5e58733012d0616578833482fb15040be410d87b63c6c37a87f1021a3d142e78ece82ff23f4562882282fb0a545d64175990a14bc1ac835082e707441488bb282df238441d41619d9e1ada092cad71366056401d812482bb223c16687ad113105662f785aa82ab247c56b88db13163faa092c33f103204920a9cb4b100604841eb81c70c3e048a0a1c7fd1146048440c814307ad04960df8537024a048c3b94143837e04de09181c6813b18cc04e412982e6060423b4127a1da1f92092d0eb0629048e87587e4824343cc18b41158bba107a085cba90fbd04265d487e282031e142eb40f1963a175a077cb31206503a60928c7c81ab0e4c06a4073924601ca06bc5db01ad028e5c8855e812f219c2bb407594463214175846d14a2139c27284e30cae025c1fb840f00ea028c3f681fe81cf1ddc33a40e385b22d2206ecc870d320d4c326847881b722d41c240d991420d4a06ac33105850276322809c815b18b4440401d803a31f204fd03d0bde228a04ec76502861e32047c6991619022e34987750e4502163c28f2280fb1f9c239407188da246c1ff4053990e0f14029406d85362eda035c29912ca09aa034cc870d3216c42b64065a07a17bc18840638dc61b844cb405386c61d22022c5870b05010e346851c807717bc5744039947228dc51840339302320a003c0071315009e26483c48037052c0e08480801b40f44514007800e0034013801b006632140e281450b22150c5a182eb0d622e842ef80530692197a019c00d000e009c5248c7c8037006c537800c805f058414885af0429006e64280270036001c006854318ae27d40a2802f05d629243248c7d121e0d244ca80530b2212142d6843f14460372017c027001a001c00d8c5715b2292463e40279906260200dc00d000e32140138543003622a44ca40279906260200dcc8700360b542ce808b001a006c643859d090a288c642863f059e0b1200dcc831301005e16f8c84801b00cc01786df18fe23646b18c85000e009c4ec81d121e6006c71b87471e0a031475e8189116e3c3406c86dd12863fac11685db004a099c12e906715b201f44c08aa71e3629347ea86051e460fac1978add175200ec00685b1004a32141bf801707f2075404284930072115c42b8053008a2bc4038823714261922006d02700c60a9c3c48e4b00ae11b40b880a10e1204543b585b504b22bc4047800d10ad00ee64289d900fa16c44648aa70dbe260446c87e103a220ec57c890f132a00244fa8993132211bc5618533120e097c3368bb506fa23bc39e897702a613843c882d705aa032a019c027003638dc3a38f05018a3af40c488b71e1a31fc6b18c8501b21b74017894321963fac00390b71e8a00cc2ed81c50f8a2d04879906715b21f64370903d13023f5456e8ba90c0a0a442d8803b008600ec6b18027005e006c2ed8ad90b62001c1488c8501b21b747f58e370e8e3c140628ebd03123d143e287d9116e2d0463f80330dc226047ea8add17522a9c412903d20ce43cc0e28f0d219642dc16a837f0bde0fe435287df06be2adc19f87fd062e0f5c0e387a721d606fc40c88a31096221453a83cd08da02840898155074600e40c989ae8087409c5be8063083e2abc19f8f230f0e3c6c725805708da05c4050809d02aa04543b585c70086) (ReplayFast.packedGroup 6 0x2d047ea8849005e31fc04482d50b1e074485b88e10fae1c6c5da8ecf157a1c2c1b2898b132a3fac56e809717221b8456588e10fae2ed4019843b1026274c34788510f821ed43078abb0ff606cc5aa8725046a242a04bc3390bd601041ab809d011e19e4814809720ce17842e985c9015e432c09288db0fe23af43c140db8876036a057c1d10b5e1344547863f11220a2410a4097932a29cc1c3871e80cb00bc0198c7f05aa00dc2c781d111c21f5c5da8af90b82262c62b8c251402264c55e870b06ca25dc642899513222e442c4868d0dce219c04b87b118fa07ec5fa80a505262fe4032846f107a2b2423e8615048a2e34497406593a60ce4020878b00ca159c31240658f5216dc2b28a21085d00de63f87d7176a00bc01b8b93021a2af201bc02f006e315c63181d106fe16c41554037976a31fc3eb802f0112043455e852700660b544c58995190a00dc63f8089216e3d1471b87470b160c8c1478b411faa212401785ef207a1c6c7678ebd0f061fc448f8033021a1f5c4c58c850dba042c7f588db15ae027c1f28bb5132a264c55e8b891722149c16a88e11e36250c37080e7101e0dfc2d8906700ca26cc077902905fe023c35b83a90bd500de63e829308da0074057837f0b6201c437480cf006d02be23680a1052617044bb858f0b620b9c54e82e3039a0afc52d80a7015e12e2032d0b70bde40f4032816e81cf1b844c8899511c217042808a4b12ee1a340fd87690ece039a08bc1d108ae0992038c1d106fe16c4038410d95fe2be40e881d481cf180c36885f081bb2ed4573845e81b7204c34740ad990a262a03fc1d106fe16c4050846d12361ba420080cf00fd01ae0a9806a812731f43b1837680eb25bc252406ba16e02ca026c491072a0c0a024c0631316321201ac819016500be63f8035005e05b44458976805f00d4643804918fe27ac0518aa711c21f5c0178afd15f6060437580ad0c122d9406e8c09107a1cfc43b8a3d08a100be0268c7d052600d46438049131632142ed8c7f1302338c2ef8089216e27ac0518aa711c21f5c38d8e4d176a1a647a280331c6e264c3858365132a26443d88ebd112601d403586e30dd61ed426188791222185c23c894505e61d541568af1071e0cd4339842f005e01dc58c85550aba1302035d027190e1b5c55389eb00d6419c7f58033190a1b7471b874706461f647ea828f16822b745be85ab067e3c6c34c841d14622b2402982bd17160f6c3f888db13662ba440c80b302661e9417f85b10072214c0b0406ba0ce3fac0198c850dba38dc3a383230fb23f541478b4115ba2df42d5833f1e3630ac60e8b8b07b61fc446d89b315d2206405981330f4a0bfc51d86b71462018c767406998fa028453f8b8306e101260e2803518fe01240b6888b12ed01260358035190e27ac553804915fe2bf457d86eb00d228c2024c04d18fa0a4c0359067006a321c4f58c7f0146022455386d70fae1c6c5da8699204e3d140198e37157a2e4c5c4898b190a1b7475e88930092024c0358c87006a2a9c4f5804d18fa1b8c06780d31462115c03440938126398c730877f0efa014c5648a310e0a202c36a85b11235024e85b8feb0e8e0c8c3ec8fd5051e2d0456e8b7d0b560cfc6428f1b1c9a31f41ed87f111b626cc574881901b204cc3d282ff014229fc0b04075990e2a9c47087d70c6619dc021879312ed01ae63f8035190e2a9c4f5880f0093321c60288e10fae1a645488749053e05e406e81b317222e240358c4d17d60f140248c870d32301414f874908f2065c06d406b980a2be440682511496062c05640498c66063c04980e6806b31fc086816d12ee043403585db0bbe31fc0268c87154e23843eb8bb50d320b9c37389f70686171c0cd8147071202944ca846f190a050c01a81eb12ea27ec14b8312806b01ac2ef8c870bb6013463f8033021a0b9c42c85c7154e238402186990dce066c1a180a5032a30244fb814708de0abc1c48c8500921b747f586850bda26542cf8af113023f548338117011242dc81e871b1c9a409c7a28e370e8e3b3c4be88e507662aac3ec8bbd067e052457f8c8508de338c2e98c7d006616b45d08075072a052c1b3896b006a014412a83708293432c3fe812107ae071c09181bf1032228c5be8add168228b40784049932a2bc43dc8c7d0066260467185df0fae2ed455e83650ff62a1458a87b7106a24bc14c88a700920f1c06982c504c6225422b81488287321463e80330532015c453804911ba2ac40698aa3058904360358ce3009a050c0268c7d01420a4c78d803318fe01ac4c08fd50bb6419c2ef8117011242dc6438aa7207a238434c90271e8a38dc3a382e70dce27dc2e3819b071232147f586dd003a0c4c44a89750cf208ac38481d307ce3b3c8658aab0f921f645a08bbd15ba04320a1cc7d05260284019898b12ee32141778171003a0d9c21f8895032219f2086c33f16fa050a035c1c5190e0664604859f0326013463f8c7d022e028c3eb8bb50af22bfc2498491157a0d9c5c4887d021a1ee455388e118fa0b9c2e3804300d61fec41a8833052e241402c8615030d066663f819302da25dc0cacc87154e1a644fb8749053e06520cbc8e10f321ffc0f982cc832b238434c8859032a1e6444e887e8327013463f8c7d022e074414985b101420aac1098395072e064a0cacaa70dce)))) (q (q (ReplayFast.packedGroup 6 0xb5c55c8b6b000e2e1425a83b50c5607c40fa89770df61e5432981ad04d9015e017848b00ae321c5c34057838a00bc56089f5154e122c2c882170a760e5c1ca896114fa315c1c440559246226c160400b91da002a029ca6111c9012655389eb1461010e55f842a805f00bc003808918fd00de40c803680772b24102402f805e172c017803b10ba217c4bb403b805e015c63e8c7f00762bf40e8899d0f761b2201dc03b0086280c4bb4043805e009402b80ad132e00bc01d804318fe0124056803300a60b542c7805700c6204c3f088d707ba1bb463e8055052e00940e889770d1a2f2421880a5026a019438a877b02561d54166800506fe00cc2db82c50b62299a032c9950066014c16a802f0dda235c0fd810d1165018e5da8c7d0fc2235c1ee829718c2009437681d100661a3c4bb846f05ce1a345e484310e46066c052874f021e0164028812d025e19cc22b82cd000a03a452e8a670a46149443d4057805e235c63086ed12b1015601d8053005e009402480ad063204f40574053805e31fc3f088d707ba00ec6308025009202b43768c870d320db455389eb17960dcc09e80a30c6618b44c8841d048a11bc5648c7d00a62e9c3858b8915fa18240718431014a1d3c45380590ce6210414e8ab3059901260198049005e00942ed837b005e00ec6438319101d0126642898a808b1e5c22b4043811231fa01dc02f00762a9c01785cf0b9616c43768c6111ae07443f58bb51316264c4c88c85158a009437883dd18fa0a5c5e0846d0142246c18f810f179a01dc02c82c5011620cc00281b318fd00ee64385cb18c21fac46b898b132626446428ac5004a1bc41ee8c7d052e11b418f8070806f109c035402f806e00bc08640378076010c63f8037005e00cc5da80890fae2af416a85270226279c44a801d85260072021cc85131500de017803718fe2614021803b06fe11b40b686e112ee0b9c34a868d14da09643b58293014216c437480d314f1010e017803305aa315c04b403b807600bc01b80450b02010a022c02f00660b5463f8c7d18ae025a021cc7d0d6a2b2c4458c310dc22ed429a89030126105c4a8860904f6211c0ae403b9e8a00dc63e803b18c6176c63f8055205200cc02280490dba00bc2c090cb11c20b54833837f0bde40f471b87471c96250c37a88d107661b845da808913021f5c4c590b71faa3fac55587d9177a0cfc75e810116822b7408685b107f22df41b2809f132a206406b804280ab05b43ea4049990a262a022cc7f005e00cc16a803b18c6025c63e403b805e163c4c78c7d18fe00bc01982d518ae025a01bc981007600cc0328037009200bc1bf802f006e018c03280450bb600ec4c5813d0b1e00cc16a81d10b621b24050891b08da100403f81a7058a2654454404985221c2400e81508077023c85b8fd50066019436e8063008a176c63e8c631e8a38dc3a38e4b12861bd41478b411e363af40428c7f0856055448f802f006e0a440e880490646212409e90290dc22b2c16a90670fae024c4c58feb11b626cc0ac805700760cfc865881902e62eac3e080b3014a01543618aad208a1d9438a81331016183202bd0290b1e04941af809906fe16c402b408f811231fa024c13d0dc22b2c2c7803305aa318c57c8c25140215bc2b080490b12274c293899112ee0f045df834d099a102c59a8b6880ff025402bcb71109d012609e86e11596318c0198a010ade15ac4c989d3132a26445258bd7020d01063fe8819008101160e8802f008a16542f04045806e01240318c571322264c5258bd70f62265401b808f0be605ec01781770716019403f80bb00ae00cc16a8a01008a018c03f8af91322264c525803718fe07442c4897709861eec53b4045813617cc0bd8177071607443ae858f0522115c22a8045030e034404e83c1020e04ec490409d8896111c4e9848f0161023e017807f01a6033c08b407f805e31f463f803318ae0b5404b4065990a262a031c981005e0dfc2d8806318ae318c2b44063813a00bc2c090cb101e419c086803305aa3d1471b87471d7a06241918fd5051e2d044248c7f00fe1b7481e85ef13163fac56e810b06fe16c41fc803700ca018c4708bb501ba1c6c3eb8365216e265419f80d70ffa048401c81c7024606fc40c809f02aa2df43f89029079a023c23680a1074617aa06bc0330476277204ec03718fe01fc0328033005e0b5404bcad50a4e2be456a899317222e24073407f990a262a032cc7d132e05c43848366808714dc020c1bf0242048c0e38039874a318c1eb4037930200bc2c781d100ca00dc63185e0806f00bc086809700ca00bc0198c7f05aa1f5c5da8365131626546428041012e00bc4c58c8500ca00dc37180ae806f204c019809718fa00bc01b898b190a035c5da8065013a00e463f87d7131600bc0328097176a00cc1b28c8510262654470804315e2276c1ad807e807325dc3da8581007228ec59b4041808201fa057cc7d052611b418f807f98fa0a4c00e807e813b204c019809718fa00bc01b8c7f0fae262c64280d720ce3f547a28e370e8e162c1478b411fd62b7436e8bb5132a02241b280650646212416a81d1216e238438d8ecf06e6274c06d90290f821e4c8658ebd0cee1e0c3f888db024a19e42f6835b030a07ba04bc02f021a00cc01b8a2f0dba1b840328f451c6e1d1c2c58323051e) (q (ReplayFast.packedGroup 6 0x321c18c8035135631f404c8493013d01160158139006900ee63f802b002e2be401d899511662184031844d006a2ed44d585c10b2e28a44bb82e700ad00ee01a8139005500d6642898a805700ac3208bb5002e2be462b806318fe1f5c4c085c106ca00d401d8995132626440e289770a02292c1738045180a1a7c0518691143201fc2dd8c1918421a242e280a500be190400b8c7f0b8225dc0318bb500561f5c4c08c5715f20d9401d8995008a00d44c985010d3e01fc2e280a50d12264437b8a4b180a28646108c190b761a4405182e7038a01342ec8b6b12c229144f2829706de0a7c1548a6b153e297c025879c80bf1c2c02f8069053e2a7c23d83fb009501a60d9836f0c1e0a5c335405f889a0dfc1fc805680971514415854d0e5e1eec1a28210808b321c02589730089012e643844d05aa163c1bf81068077005c612803500562ed40318c5715f231fc3eb83650b8226044ca8993132225dc3d8807705ce321c2cf844d05aa015c4a6801f138100d6642898a805731fc0158641002e01f46018bb515f2315c3eb80890f3e2e3c2ec8977132626440e28a0d10ce01dc4d085bb00e206343448629190e171413680a5107e1b645ea860e805732144c540018a3e0c1c1648001067a1b2a000c3950592000200bc0350056005c63f803b05ca01e456f402b8056005c025402b990a262a013cc7f1d7a14aa00bc035190e00ac00b88d70135005e63f803503be25dc01a808318fa0a4c643802b131632145148025004e16bc0e8806305ce017c052820f02be04d451084d909ba046400b402b806a00ac4c98c7f00771be4630817f132100ae01381d1006a31f414980a118fe020c26a802b006a027c642898a8057009c0e885d908fe018c015839712c2262c2418c84804f31fc01a87eb18c2321c03180a3012e00940138aff0846122c04188b313261c2c4ca899116a625dc0bf82fd09260114562805f036231f404c803d00a221343e9803b0e9e2f4c23780d518121af2013c03511aa3184034809d006a025c013809e80d331f437c895910ba217c4bb4027806a19040e888d5012e00940418293190e026c51487eb0152230c4608c610076028c5da85b108da028448d858d063e2f34109811f058a016403480050ce620fc4208027059a22e434b8919148228fc0938b65166d02a65da87eb014f16c4050858d179a1eda04fc08901062354630809f0df22564388409f8526009423680a1137a16c40e8891b0d9228a404c82c5014e03d458885910975027604b80350271026e63086f912b20ba442e8993141d025e642898a811f1edc57a408b88a614942e482828107318447b885510461bfc0b6897680af163c4d4897308ad014e4a68994806b1c9c01a806300f2113456f810d007a014c1848c7f0c420bea029cc851315012e63e837f03a2020c00e8ade806b1c9c01a808918fd00e6060809c806b31fc6438035027a00e40478f450c82393402b4039806a00e409e8c868073023c2d88c7d0526074405082130d921eec48d80c11e8a3af418d864112fa0c8c76788e50a1e1c6c01a8727190e01ac78d893b0db61f443eb86d7216e409c03180390dba0074514858d026a2604217804b0236118c7ea89dd05ba0b44246814113163fac46d89b300822ed4865848502fa057c22285c9012d00e64c58c84806b31fc3208f45011e16c404d80350072177c4c58c850fae074402b8e4b01821b2414980a1123611b43dd8213137a022c32f8bb5138900e6047827d1e8a190415b8e4b00ad00d613e8c7f204e018c393808f1316321436e8feb0c8200e44c08fd511b626cc11187d90e36177c81e8f4520ce3b3c01a903d204e018c643808f0136262c64286dd1fd6190401c89811faa236c4d990450146419c0998bb500a500d601a848d1682135c45f8ebd063500d682290b7022a10b419f803480a7321c828905314c629a40d9866113f21f5c2e485d30b62183c3dd821d08320bdc1fd836e80730adc72590b720ce40f48138727190e023c4c58feb00c6321436e8f450c82143426283230fb2014c2878b410d9e045419f89811faa236c4d985510071027614988008137018c047807f190a262a02bcf1b00ae10aa03fc5b103a231f448d80a105261b24060846d00fe04d404c8463092602ac0538b110ab6294204ccc7d0b62074400e843f00fd02561cb8816811f023c63f4039a19642dc8339045085a206401c80d8811f023c6438c7d0129010683385ab15d2010204ac16d0129021608c8084812f28a449e8293018211b4050831f00d227a408e863f1086260c4908360811f023c0b6888b12ed023e3938089011e321c14980c108da02844de85b11282338c031816d012a0074022896d0b222a0c05580a9043229445888622812b1abc4bb4093a08a409c6439067022a10b419f8819006e00e60df813310064144829841b024229a409b8038811f32144c54041867e0102045c64f12a9021601f835b161501fe63e80c1101231f2032c06518f9010e5bf804280ef292c4d1407198fa00740608293056e05c424b895b01d62a02035cb7916fd0196088831d1311018e641898080af14347678c7f1d7a1c6c5bf893a806725841374007805e1764017848b000e321c5c34007838a015c642802f0916164429d83970c5200cc1838c7f0fae2b044fa8aa7009a258453e80df15f2) (ReplayFast.packedGroup 6 0x1342c884850b5a00a41cb802d0002177c50b8649004a018c175834f00a2012c07c80f71052260201dc01f005e016c0268591090a16b4014839700ba002463f802d0002177c50b8649004a018c04581c505d601843708995130213fc027817500b22ed401d803f008e20a407c804a807718fc0388903007501c65e28a5300e20f242534025838a174c2d3802480c7022c2c8822f01222cb4049405d828a10a202dcc8513150056072801480ab31f401c800501310116642898a80633c6c290402d805e26044bd8c8280470264002c00513150086767807d117d004647b89fb11560154166400598fe1f8464282dd000a26046418355132a007c0de8c610b220ccc2918525011a2bfc008803108da0c8405e834f02ae014444a8097013a088410d813100f100464ca8005002231f401089810fc2318457e808c804325dc17389811906321419985250a46007c2c887e105ba0d540108023037a2bfc5b6803100b616c400f81bd0b2200b401880450a4a148c64282dd06aa31844098449146226d42378a4702ae0d3c52a805911fa186441684ad0f761ee459c8a5280b7254c44a8ae70296025c4b18221043601dc0318351069e055c2a4805d00b5023664283330a4e2f6a008c7e1190a00144c08995011a321c6308333097a149c57f8bda800b31fc4c08c83132a02544138995012a32144ec8b6f1302320c0028021004611bc008846d00b231f441888fd0c2606ca04acc85130213f4199408d813602342ca8981012a320a04ecaff15ce052c528409b889a320c4c04099803e09f40de895e80233214183801080ef008c0108076812b008c1e1406d8ba6151c036404b800e012a02ac70100a9007600e8c7c800300042c24093800e155a048c0071251021e00380868103001c4ef4069800e3c14476402b9c9a010a00bc7fd00d2048c040802a800f005c00340818002071a020c001008101d60008092806f000401b406980020482030c0010209011600089c8806b0004393403380021b4a018c0010f9500b6000875a805300043ac4025800215fa00dc281044e03fa001c9b300ea236c36086511fd5000600f8001005e000c643808d003609f4048804513020004017827d038a321c0468c83058e113416a80990ade0e2c4a3863d142a00f4016806101f9006e0e2801b003e00040178003190e02342c8827d03ea053c26f401b800200bc001897b1905000e0018c831301000e001800118ae00bc004898b15f232144c0899500360ccc5da83648037000400f8c7d005e262c642846d0182006c2c88001005e0a9200dc46313d1003e13e81c50b2200d450880b680070254000801f005e000c13e8981190600240438591054a071462b842f001e2654000802f003e26042c881c50036052c07d8032803700044c0802f1906007c2c88c570012021c152842f004a18f400d803d0052254c0188527139900c600080031302320c4c5802f003e021c2c882a5085e022c19982c513c6112407c80f30aae01bc10d8221027e00c200dc001005e315c4c0801f190600240438591054a10bc0128067057d003e0078001005e02040348556801f026c6528995004a027413e8591001e124c04b801b0096080407084a8813b278415f8047178a0ccc29389cc813700cc4ca4095990a262a034c001005e09f406385750942080c40a40338002315c00f802f04fa320c00480870b220a9421781c5105200fc57c8bb5178a0d94199403193aa1fa42e984c6804b320c000802f059217e436540098fae31fa001c001005e009464180031316321402687a300ce10a44b2845702b6006a001c001004a262c64288fd003e00bc3f58c5704fa320c37c89f50b2206f41528087085e2be400488b3132627344ca899106661b2c2998a2505ae0b54001803f10522aa42218ac318fe2e8c3e980cb114100964308000802b03840fa401385921b2a000c001000d004621789e2800317640188001093a127c31e806712c200cc0098276800300040128c8700d2176400a8011072a216a034c0670bb2027401940258bb22e1a000c0250062000406380c90bb20e5442d400184fa07142ec800080cf031c04a40319906260200fc017000d000604d801f0bb20324063863704a607140098001142a005c2c8814b047d007e4c58c848003147c18380c9018e18dc12985d90a2e260400040138526001c0098c85060e027464385950486096c0e28017050a0244226808d16ee03341bf80690516019c1df835b01fa00c44f1816315c9004e04e824304b631f456786f9190e165400383d5075e005c226808d014a026400f8013007a012a04ec05f02721ca4642409b8e5627940c1863c81330e540ed403384fa00ca04bc1b90169020e04186ed1e89020e63f8ebd00861b84726401f8ed603f200cc019003e0084512407f852e23dc5a2407d8e3631fa03ccc9113aa0dac17a40778b220b444ca898b190a0b74217848708d611742d08c9109e2104c0a084fa80e31034168830080d3321c2ca837f0779018e22e863080bf001c02f89810c76320a02fcc85131500d601a814d14a1015e6418fd50dba088c3ec404b838626b415f404382063b3c38d8042808b0704505403b8f72145201ac0b90185009e767802680570e942ef83d6802f00ac00b863b19062602015cc851315005e01585cb18fe00ac00b80450076))) (q (q (ReplayFast.packedGroup 5 0x17242e9830d16820fac19785b101421694236803914b2246c00d8625160a1004813800b011231fa005d0b7004a2774865800f15ba2df40848041067e26cc00b88db037e00c440c800b0019003e7ea8980801700b45bc850c800701144c0802f19061e8c03384570005002606e8c7e8007207c57040018002320c4c04001805e09f40e280070006002c06380090b222dcc0a78011131632143d1800f00f610bc4c88001131625dc0b3807304ea26540d481ab13c50046001898b190a01b40178003033a067c4c58c8500c6278c4ca400b9316321401780030f4631fc0e28001006600bc5da85d313022efc031852712ee0bbc26e8013085100260448c7e8007265400381c5005e09f4000898b190a1ee45da8591009a002463f8003024e2e4c2938333002a00fc4148011029618f4005802f176a262c642800918fe000c01f8843010a31f4195805901e601ba005c60f0c3a002a00ac02f000e09f42c881c51789004601f87b903ea0054076800b10860214496806e8017183c41a8833052e142a001c007005e09f44c58c850b2207141aa835b178900064c58c85176a00bc173801f04fa07142c8801d18fe00240008995005e262c00e8c850ba6018c02682e700062b844b2814b03ae069c0d289e280071ee44c58c85003e0044005801d1d7a40f47f580031e8a295c1338011005e007c4c5801d190a00240268c7f05ce1ee45da80291086008419580590a1222540a581d70122081a010cc85009a31f423680bf010a0194007807f011d000e78285df005e09f40048c7f1302015c7ea85d300c6013436e8591216e017c03e82e7176a00ec18d80c5004222dc5a08add004a432c01689f7005e204c226902716fa01d44d9802b1d9e1bcc51889c51c962dfc0218002807720a44a980f700950006000803315fe00f41848abd1726149c199803b06b62f1201dc591038a00bc4148335095603ea015c02b11b500a6307883518fa02fc03f401d99062602008c08918fd002e005808918fd002e016800b18fa1bcc565805f0091002e0058c831301002e016898b190a007c0148ecf1e0a002c4768feb176a01f402f8c7f00123af418d806b117e2afc078887107d60cbc00e802d003e3c14767807d1d7a0c6c45f8abf02d605940b4802f010610ac7a280550252004200ec9811faa2b7402f802d005e021c01290cb0dba42dc36b88db15ae00740a58081204e26cc020803913b90076016801f037a00bc2c887ab010e10bc02f89f102d60b9c0b484dd112a254c4098b5f003900a601782e7131632144c08c830f46115c40f8894804b00946418980804b00bc13e8995131600ec63e802f00b6) (ReplayFast.packedGroup 3 0x143426b8f1b1e0a22341e88add1ac6002485b877107d6212464186dd00be0094865802f089a409c5be80751366236c01382a6801b014c16a9027004e2df41538b5100e9002e6b18009216e26046418001005e1644152842f0c0a000c0028e4b0a1a135c78d8f05111a0f443b883eb1faa212436e805f20ce00948658031123e042c19f899513163fac46d8ad7114600dc40c8133037e411400b89b313ba409c01f82d5089a0cda003c023005d00160008293038a001c3f5898b190a2ed401785b1014200e431280050df2230c053400793163fac642800100061dc40178f45000e09f40e2805f05263c1415b906700d2)) (q (ReplayFast.packedGroup 2 0x600087d718fd00064c08c83000200bc2c882a5037a001463e8d6304fa006430280031c96143426b8f1b1e0a22341e8877107d63f5442486dd00be00948658bb5005a002463f90b7031a001c0028c7d00be04f40164007a07a26c40058f4513161be47f5800715ba00344c08fd50002181400180051c96) (ReplayFast.packedGroup 0 0x6a007c0008c851315))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x880080008000000800020000000000800200080000008a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x880080008000000800020000000000800200080000008a0100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x880080008000000800020000000000800200080000008a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 59, 87, 101, 115, 157, 175, 203, 219, 231, 235] 0x880080008000000800020000000000800200080000008a0100000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
