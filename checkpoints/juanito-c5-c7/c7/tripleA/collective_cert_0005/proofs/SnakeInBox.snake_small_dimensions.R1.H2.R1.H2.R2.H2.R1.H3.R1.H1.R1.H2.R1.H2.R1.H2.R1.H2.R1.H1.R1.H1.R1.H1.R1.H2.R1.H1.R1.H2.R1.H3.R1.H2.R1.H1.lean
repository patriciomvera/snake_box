import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xbbd70238)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x115623444)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xeadce252)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x14785e)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd45a1340)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xda19431825) (leaf 0x12de54278)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1005f925e)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x13222442809) (leaf 0x188f0a2ac)) (leaf 0xf21d41c835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xc8589310)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x122e3e272)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf55e33c4)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14e8ec)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412823) (leaf 0xdedb636a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13ae6e280)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x133836)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13a2644a893) (leaf 0xb0559232))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 3 3 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 35 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [26, 28, 58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 19 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 82] (by decide)),(prev h 13 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 39 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x11e80c)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x138840)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf0dda256)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x14a8e4)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12589a)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13365f4bc)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x106605262)) (leaf 0x1c236464859)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x19231444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xcf597242)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128e4a492)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xfa5ed25c)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x17a6ed2a4)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe45c124e)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x146685286)) (leaf 0x1141fb))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x110619268)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xb6d662ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x11d88a)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13783e)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xeddd4254)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x156ea6290)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd75a7248)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1306594b0)) (leaf 0x10f1f5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x103e00260)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x2b3)) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xcbd90240)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x125e44274)) (leaf 0x3d83f0768ea1c83305606c))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf7de825a)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x150870)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xe0dba372)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x1428d4)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x10d613424)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2744a885) (leaf 0x11a884))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 47 5 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 11 2 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 36 5 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(start h 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 7 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 33 5 (by decide))⟩,(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xc458123c)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11f637270)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xf35df258)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x14c8e8)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13f8ce)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x108e0a264)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a626c4a893) (leaf 0x1822fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xd259d244)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13c8c8)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xfcdf225c)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x1816fb2a8)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe75c7250)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x14c69128a)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11361f43c)) (leaf 0x1181df)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 5 6 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 9 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 44 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 28 3 (by decide))⟩,(bitC h 46 1 5 (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xbcd722e2)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11762726c)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xec5d1254)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x153ea053e)) (leaf 0x1fe3ec7b8df)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xd5da4346)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12f65727a)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x101dfc260)) (leaf 0x1c23646b8c9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x18c7112ae)) (leaf 0x19a32c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xc9d8c240)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x124641274)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x14f8ee)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xdfdb836e)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13e6754e8)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x10c611420)) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744c895) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 17 2 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 46 6 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 36 3 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xc2d7e23c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11de34466)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf1ddc256)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x14b8e6)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xdbdb024a)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1d21e434849) (leaf 0x1346614c0)) (leaf 0x1141f7))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x107607262)) (leaf 0x1f236464899)) (.fork (leaf 0x1622444788d) (leaf 0x17a2ec4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xd0d9a244)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x129e4c496)) (leaf 0x1131ef))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xfbdf025c)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x17def42a6)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14968b288)) (leaf 0x1fa3ec5e87d))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x13583a)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1b22644b895) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 52 [60, 36, 116] (by decide)),(prev h 37 6 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 34 6 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 43 6 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xbfd7823a)) (leaf 0x11419b)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11ae2e26e)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12b8a6)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x157ea854e)) (leaf 0x1fe3dc6f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd8daa248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13165b4b4)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x105603262)) (leaf 0x1b235464899)) (.fork (.fork (leaf 0x13a24446885) (leaf 0x2bb)) (leaf 0x1d638c35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xcd593242)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13b8c6)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf8dea25a)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x176ee62a2)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x143856)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x10e615428)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e2644b887) (leaf 0xb4d622c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 4 4 (by decide))⟩,(bitC h 12 1 3 (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 47 7 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨⟨(up h 70 [72, 66, 78] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xc6585308)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x120e3a272)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xf45e13c0)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x14d8ea)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x12681c)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13866927e)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x109e0c416)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1a625c49883) (leaf 0x1e23b4688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x123816)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12ce52278)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xfe5f525e)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x15226444887) (leaf 0x184f022aa)) (leaf 0x720d414825)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xe8dca252)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x105177) (leaf 0x1468dc)) (leaf 0x1fa3b45e87d))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x114621440)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 6 3 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 19 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 38 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 35 5 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [18, 20, 26, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xbc571238)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x11662526c)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12a824)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x15369f28e)) (leaf 0x4007e8fa1e83b06e07c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd4da2342)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13d84a)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1308b0)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x15226448889) (leaf 0x15787e)) (leaf 0x19231c24847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x120890)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x13a844)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf5de43c6)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x16ced229c)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13be70280)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x10be10266)) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a25449885) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 3 4 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 46 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 19 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xc1d7c23c)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11d633270)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf15db256)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x15eeb6294)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0xdb5af24a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xd219424829) (leaf 0x133e604be)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x106e06262)) (leaf 0x1f23846c859)) (.fork (leaf 0x15e23c4580f) (leaf 0x19a31446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x122894)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x12964b494)) (leaf 0x1e23bc5786f))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xfadee3da)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x153876)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1288a0)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1448d8)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x11161b268)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x115197) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 5 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 49 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 37 5 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 21 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xbed7623a)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x119e2c26e)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xeedd63aa)) (leaf 0x1822f458841)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1576a754c)) (leaf 0x1fe3dc778bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd7da834e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x130e5a4b2)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1318b2)) (leaf 0x1f23846c8d5)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x2b7)) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x121892)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x126e46274)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf85e925a)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x173ee02a0)) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x12789e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14267d284)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x10de14426)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13225c49817) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 4 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 30 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 47 6 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 11 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xc4d82302)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11fe3846e)) (leaf 0x1e23a464869))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xf3de03be)) (leaf 0x3883906a0cc19031461044)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x165ec4298)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xdd5b324a)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13766727e)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x10960b264)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1c2364688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xd2d9e244)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12c651278)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12f8ae)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x15587a)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x129822)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14d69328a)) (leaf 0x1fa3b46e8bd))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x113e2043e)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x3605009912c25044018) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 19 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 38 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 35 4 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩,(up h 126 [118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xbdd742e6)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11862926c)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xecdd23a2)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1546a1540)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xd65a5348)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12fe584ae)) (leaf 0x3e83f07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x102dfe260)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x158900)) (leaf 0x1aa34c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xcad8e240)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x124e42482)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xf75e725a)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1706d929e)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xe05b9370)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13f6774ec)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x10ce12422)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1aa2644a885) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 17 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 46 7 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 36 4 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(inc h 54 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xc3d8023c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e635468)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xf25dd3b8)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1626bd296)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xdc5b124a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x134e624c2)) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x1328b4)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a224447889) (leaf 0x1e23a4588a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xd1d9c244)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12a64d498)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xfc5f125c)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x154878)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe65c5250)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14585a)) (leaf 0x1fa3d4768bd))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x112e1e26a)) (leaf 0x1141df)) (.fork (leaf 0x1b22644a889) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 31 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 37 7 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 21 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 28 2 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xc0d7a2f2)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11be3026e)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf05d9256)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x15b6af55c)) (leaf 0x1fe3bc6f87f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xd9dac248)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13e8cc)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x105e04262)) (leaf 0x1f23846c8c9)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x2bf)) (leaf 0x13225444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xce595242)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x128649490)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xf95eb3d4)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x12621441803) (leaf 0x152874)) (leaf 0x5a09406805)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x145683286)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x10f617268)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e2644b817) (leaf 0xb5d642c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 48 7 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(start h 7 (by decide))⟩,(cycle h [66, 68, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xc758730c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x121e3c272)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf4de23c2)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x1696cb29a)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xde5b524c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1408d0)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x10ae0e264)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a626c49883) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xd3da0246)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x12d653278)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xff5f725e)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x15226444885) (leaf 0x15687c)) (leaf 0xf21a41c829)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xe9dcc252)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x15069928c)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x114e22442)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 19 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(inc h 13 2 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 35 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 45 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 28 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xbbd702de)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x13683c)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x1478de)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd4da2246)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xea19431825) (leaf 0x12de544a6)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x130830)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x188f0a612)) (leaf 0xa213424845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x120810)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12363f272)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf5de4258)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x16c6d129c)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13b66f280)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1338b6)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x13225449885) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 35 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x11e88c)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1388c0)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf0dda3b2)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x15e6b5294)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0xdadae24a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x133e6027c)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x106605408)) (leaf 0x1f23846c899)) (.fork (leaf 0x11318d) (leaf 0x13a25446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x122814)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12964b276)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xfadee25c)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x18a29446885) (leaf 0x17aeee2a4)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x128820)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x144858)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x110e1a268)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x110197) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 49 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 24 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 66 [70, 82, 98] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0xbe57523a)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1378be)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xee5d5254)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1576a7290)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd7da8248)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x130e5a27a)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x131832)) (leaf 0x1c23646a8c9)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x2b5)) (leaf 0x1fe37c3f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x121812)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x126645274)) (leaf 0x10e1ed))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf7de83ce)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1736df2a0)) (leaf 0x1201c02803)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x141e7c284)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x10de14266)) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e2644b893) (leaf 0xb3d60234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 4 1 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 47 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 36 6 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(start h 2 (by decide))⟩,(cycle h [47, 63, 111, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 33 6 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xc4581300)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11fe38270)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf3de0258)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x1656c3298)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xdcdb2362)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x136e6627e)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x108e0a412)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1a625449883) (leaf 0x1fa3ec5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd259d338)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x12be50278)) (leaf 0x1e23bc748d1))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x12f82e)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x181efc2a8)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe7dc8250)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14ce9228a)) (leaf 0x1fa3d45e87d))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x113e2026a)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 38 4 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 25 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 9 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 35 3 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xbd5732e4)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x117e2826c)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xecdd2254)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1546a128e)) (leaf 0x1fe3ec7b87f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xd65a5246)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12fe5827a)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1025fd260)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0x19226444809) (leaf 0x158880)) (leaf 0xfa1b42e84d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xca58d240)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x124e42274)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xf6de625a)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x16fed829e)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xe05b924c)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13ee764ea)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10ce12266)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13a2644a815) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 46 7 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 10 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 36 4 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 20 2 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 54 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xc357f2fc)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e635270)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xf1ddc3b6)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x161ebc296)) (leaf 0x4c018)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xdbdb035e)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x134e6227c)) (leaf 0x1161f7))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x10760740c)) (leaf 0x1b23244c859)) (.fork (leaf 0x1a22444788d) (leaf 0x1fa3745e89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xd159b244)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12a64d276)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xfbdf03de)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x17e6f52a6)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xe5dc4386)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x149e8c288)) (leaf 0x1fa3d4768dd))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1358ba)) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x1b22644b889) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 37 7 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 34 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xc057923a)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11b62f26e)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xefdd8256)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x15aeae55a)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xd95ab248)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13e84c)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x105603404)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x2bd)) (leaf 0x1fa3ec3e87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xcdd94242)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x128649276)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf8dea3d2)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x1776e72a2)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1438d6)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x1348b8)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb55632c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 4 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 18 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 48 6 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(start h 6 (by decide))⟩,(cycle h [61, 62, 125, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 42 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xc6d8630a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12163b272)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x168eca29a)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x12689c)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x140850)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x10a60d264)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1c237c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x123896)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x12ce524a2)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xfedf625e)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x15224444885) (leaf 0x1857032aa)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe95cb252)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14fe9828c)) (leaf 0x1fa3745e87d))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x114e2226a)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 6 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 35 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 45 5 (by decide))⟩,(up h 126 [110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 28 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xbc5712e0)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xba1342580d) (leaf 0x116e2626c)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12a8a4)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x153ea028e)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xd55a3344)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13d8ca)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1015fb260)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x1578fe)) (leaf 0xf21a42c849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xc958b240)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13a8c4)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14f86e)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xdfdb824c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x13be704de)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x10c611266)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x13a2644a885) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 46 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 10 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 7 2 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xc257d23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xba15429815) (leaf 0x11de34270)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf15db3b4)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x14b866)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xdb5af35c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13466127c)) (leaf 0x10d1f7))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x106e0640a)) (leaf 0x1c23644c859)) (.fork (leaf 0x12223c46889) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xd0599244)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x129e4c276)) (leaf 0x3dc3f8778ea1cc3385706e))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xfb5ef25c)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x1538f6)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xe55c3250)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x148e8a288)) (leaf 0x1fa3ec768dd))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x111e1c268)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x13225c4a889) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 5 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 58 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 9 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 34 6 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xbf57723a)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11a62d26e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12b826)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x157ea8290)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd85a9248)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13165b27a)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x104e02262)) (leaf 0x1c23646a899)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x2b9)) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xccd92242)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13b846)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf85e93d0)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x151872)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xe1dbc24e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x142e7e284)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x10e615266)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0xb45612c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 4 3 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 30 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 47 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 8 2 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 14 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 41 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xc5d84306)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x139842)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xf45e1258)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x14d86a)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xdd5b3364)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x137e6827e)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x109e0c264)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a626c4b893) (leaf 0x1c2374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x12c6514a0)) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xfddf425e)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x15222443885) (leaf 0x1558fa)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1298a2)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x14685c)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x11462126a)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 6 2 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 38 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 35 4 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 22 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x11d80a)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x118e2a26c)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xed5d3254)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x148860)) (leaf 0x1fe3ec7787f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x124818)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13065927a)) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1035ff260)) (leaf 0x1b235c64899)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x18ff182b0)) (leaf 0x1ae34c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xcb58f240)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x125643274)) (leaf 0x1e23b46686d))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xf75e73cc)) (leaf 0x1be33c6388f)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1706d95b0)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xe0dba24c)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x142854)) (leaf 0x1fa3ec7587b))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x10d613266)) (leaf 0x1ba3546689d)) (.fork (leaf 0x13225442815) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 17 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 36 5 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [120, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 20 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 54 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [126, 117, 61] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xc3d802fe)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11ee36270)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x12c828)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x104a07) (leaf 0x14c868)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xdc5b1360)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13f84e)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x108609264)) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a625c4a893) (leaf 0x1fe3dc5f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xd1d9c336)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13c848)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xfc5f13e0)) (leaf 0x1b2354698c5)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x1548f8)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xe6dc6250)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1458da)) (leaf 0x1fa3d47687d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x11361f26a)) (leaf 0x116a2b)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 9 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 28 3 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xc157b2f4)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11c63126e)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf05d93b0)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14a864)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12581a)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13365f27c)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x105e04406)) (leaf 0x1c236464899)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x63e)) (leaf 0x15229444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xced96242)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x128e4a276)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12e8ac)) (leaf 0x1e238468891)) (.fork (.fork (leaf 0x14621441803) (leaf 0x1528f4)) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xe3dc024e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x145e84286)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x10fe18268)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1ae2644b817) (leaf 0xb65652c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(finish h)⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 42 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xc7d8830e)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12263d272)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf55e3258)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14e86c)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d280)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10ae0e41a)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a62cc4d893) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd45a1246)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12d6534a4)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xffdf825e)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x19226444885) (leaf 0x1568fc)) (leaf 0x720dc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x150e9a28c)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11562326a)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1b627c4e89b) (leaf 0xbb56f2dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 35 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 45 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 28 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34bc69988889a5734ec695886a9a5f34ac697886e9a77218c4328d399a721cb41e5872a9a73017439483cf0e5534de443888f113134ae6958ba510b534ae6958cfb109534ae6938d2b1075349e6988d27105134c641088231a5b0104396839f007a1ca269acd251a6a240a692c8f51a0a23da69acd3511ca23ca69accfd1a6a238267ec8d319fa235269acd351a5e34cc46788d1117222ec692886d11122e8c4588d29913e1dd44504ba3911e226a692c8bb1172218c3b988649a6734bc69988729a5f34bc5d2885c9a5f34bc67d884c9a5f34ac697883c9a6b349c69a4d2b9a4e34ac4154d279a4e33e440b4d279a4e33dc691880110061fdc3fc87e90faa1f3c3ad87d09a6b34d46958d2f1a662e9467d88b7111e226c45a88a1113e20ac41e884d10ba21cc444886d10de218c432885b109620ec41488211046021420d872c9a6734cc5d2885e9a6734cc67d884e9a6734bc699883e9a5f34ac697882e9a5734ac67c88189a57349c69588069a4f33dc69387ea99ef1f8c67b87e49a6b34d4447889c9a6b34d46978d33174a33ec67c8d271116223443c887b1a4a2064417883f109e217c438887310ca2174426883d1056205c5d187eb10021fe41f3872a97471f8c5d187e49a4b34ac6938805100e1fe43f58c450fc934d669a8ba519f634cc6978cf91a56349c691887510ee218c42f884f107e20b441788211032201440387f70fda00543e787d49a5f33e4697881a99f3203c67c88109a6b2e9469a8860974b214c68188549a6b33ec69a885099f7210c67d88449a6b34cc69a88409a6734cc69788311066208440d880f174a204269acd351a6620d269acd351a4a207a69acd351a52203269acd351a5a1fd269acd351a621f8269acb9d17361f32699cd251a5e2072692cd291a4a202a694cd2d1a521fca696cd311a5a1f7a698cb9b17321f2a697cd251a562022692cd291a4a1fc2694cd2d1a521f72696cb99172e1f22695cd251a4e1fba692cd291a4a1f6a694cb97172a1f1a693cd251a461f62692cb9517261f12691cb9317221f0a68fcd1f16b534865ac8d1f8e7a2d5a689cd13148534766898a409a37344c51f4d199a2628f268bcd131475345651c8d138e6a28da688c0090f32002a687c0090f2e002a686c0090f2a002a685c0050f22001a684c0050f1e001a683c0050f1a001a682c0090eee002a681c0050ee2001a680c0010ede000a67fc0010eda000a67ec0010ed6000a67dc0010ed2000a67cc0010ec6000a67bc0010ec2000a67ac73f0e6e1d42679c73d0e6a1d3a678c7370e7e1d32677c7350e7a1d2a676c641001533ae31f800a99d318f40054ce78c76002a672c6210015338e30f800a99c318740054cdf8c36002a66ec6190015336e30a800a99b3184c0054cd78c22002a66ac60f0015334e306800a99a3002c3058008999f002c3048008999b002c30380089997002c3028008999316d40034cc78b66001a662c5b1000d330e2d78006998316b40034cbf8b0e001a65ec585000d32ee2c18006997316040034cb78afe001a65ac57d000d32ce2bc8006996315dc0034caf8aea001a656c573000d32ae2b88006995315bc0034ca7800e15b40024ca5800e15ac0024ca3800e15a40024ca1800e159c0024c9f800e15940024c9d800e158c0024c9b8aa2000a64cc54f0005325e2a68002992b152c0014c938926000a648c4910005323e2478002991b12340014c8b8916000a644c4890005321e2438002990b11040054c83887e002a640c43d001531fe21d800a98fb10e40054c7b886e002a63cc435000531de219800298eb10c40014c73885e000a638c3bf000d31be1de800698db0eec0034c6b8772001a634c3b7000d319e1da800698cb0ecc0034c638762001a630c3af000d317e1d6800298bb0eac0014c5b8752000a62cc3a70005315e00183a5000131561c9800298a70e440014c51871e000a627c38d000531361ba800298970dcc0014c4986e2000a623c36f000531161b6800298870ae40044c41856e002261fc2b5001130f6159800898770ac40044c39855e002261bc2ad001130d6155800898670a640044c31852e0022617c295001130b6149800898570a440044c29851e0022613c28d00113096145800898470a240044c21850a002260fc283001130761408008983709fc0044c1984fa002260bc27b0011305600482790015304e00482770015304600482750015303e00482730015303600482710015302e004826f0015302612a8004980f094c0024c0584a20012601c24f00093006126800497ff092c0024bfd849200125fdc24700092fe611e800497ef08ec0024bf5847200125f9c23700092fc611a800497df08cc0024bed846200125f5c22f00092fa6115800497cf08a40024be5844e00125f1c22500092f86111800497bf0014110800697bb001410f800697b7001410e800697b3001410d800697af001410c800697ab001410b800697a704440004bd1821e00025e7c0b500112f360598008979702c40044bc9815e00225e3c0ad00112f160558008978702a40044bc1814e00225dfc09d00012ef604d8000977701440024bb9809e00125dbc04d00092ed60258004976701240024bb1808e00125d7c04500092eb60218004975700cc0004ba9806200025d3c02f00012e9601680009747008c0004ba18042) (q (ReplayFast.packedGroup 6 0x16473a4f038e4e1d12780c119093a1cca77fc7450e421ebc3934efd8dfe1d0a77dc7210e893be602c87289da70fc43954ed99db23b4a77bcd391d713bd616c82d31de71c043a14ef18ab617ea777c75d020d3bb627684f50e62046c3974eeb898a1cba774c5e50bfd3b9e1c3863908dd3b96039807719dd3b8e3a085a31baa1af2770c731031a2ee40c84edf81b603646794edd86821d0a76dc11b02853b660d384ef0e61330639d8cc11986152276bc5b70bbe17fa76ac1a303521ccc769c4f70e5d3b4601f808e9d9f163c2cc8cf09d9b16ac2d4830a9d9701fc70f8cee9d9317fc65a85fa9d8f030c0a24ec589da146a754cea90d461cba761c72d00720242760c5590ac23afe104873a9b77172c6dd4ebd81c233ca75dc42d0e593ae639583870b520fba75bc2cf03a637e275ac2c7058a3a2433d4eb39d660cac3a24eb38d921b5c3a183230e613ac63a086311baa1afa717c1d303ae1ce439d86331c5d3abe105873a9d5b36fc0c84eab8d7e1d02754cdd505de1d02753c0970e593a9639d8ea10ab61ce40e6820917fa083a751c3f70e553a862ae82150e713a7e5f28c01175f2ebc6774e9d847e090474dc6b90e813a6631986310e723a5e11f87409d2b055c3974e938c6e18c4748c30b0e813a3e3978bb3175a055a746c18f0e6137ae6f587429a6f031469b4e8b84d2098c2fd8e898ab21cea743c0cb019e1ca4742c37d08dd3a0e3a2869709ea1c92740c1cd041139fe3a2819d05ca36c273ec5930b1233c273dc72d08521e8c2134e798206042c5e38c3919e539de3a0862f0d7139d6047872c9ce706740ca819f0e8a1cc436387249ce31d1436384ed0e4939be0f887389cdb1cb421487a7085939ae32c865519e939a62fd85fd0b8a17846784e6782aa1cba71bc743058a38da732c7310e5a101c2138c5109a9398e1fe84070e9139860cb81c49bbf11246ef4e5f8e860b4c1a14e5d8e860b4c1a24e5b8e860c6472cc3450f160d0a72bc1970385395632d865719e938de3a182571c6d394e0a9872e9a9f353c3a04e499c922b72723ce47165539467248ade9c9f39245704e4d9c8e2cb2725c72d0b76102c2134e4995b2342456d4e47964e343c5944e458e5e06740a94e3f8e5e067471f4dff9bfe2bc2721cdff15e539066ff8af49c7f0b940a94e3d8e821ae471dc689027938e63968425084e32cc6318cf09c6f0c5c1a04e3589ea1462719cd0d050d38c66048cee9c5f155c3258e2d893619ea715c4d90e6138a60ad872e9c4f175c2ea874304ca1cea712c2d30279388e0fc87389c430bec0964e1f881a02043984e1d8e5a172c2134e1b8a2e1cca70cc33f0e85385e28b87329c2b07dc39c4e138aaa17ea708c1f50e712fae3a28beb17de0d4a707c3430e85357e398872f094e357a706c45501be1cba705c4e50a2d382607982bf0209381e68682c3050d3816085817f0289380e2dc85c319e138060b0811b028937fe5768d0b15dd37f61be844308f137ee27080f30e6136ce23f8db29bf30a841434c37986e31040844c3b869e30ec1a94df78d7a1d026fac67d0cf633746738cf49be7178c6784df18b7a173c6784c8d8e8a1c943918c8d19361d226f7ccbf07b632f4397819d1bdb1c8c3a24deb85a20cfa6f3cd0d0c92379a6f4cc2f19e5376e2c58dda9bcf14bc30b4ddb8e8a16546ed4de5997a31846784de3997a33c26f0c5db19e1377e2298cf49bbb1d1438285f30e45376e67885db1bb31b143914dd78bb616ec3004dd58d3e1a6439782f50e89374e18c83429ba309a413185fb0aaa1cea6e7c6350ab619ea6e6c2650b960cfa6e5c2d305b2372638187429b8f034c0814dc586361b5c3a24dc3821237060768dbf81e633ca6dec7310da2105426c4dbb8e5a17342e380931b7300fc39d4db78e86190c36787049b6b0d543a24db3890a03bc67a8d0f19e536c61a987449b5f156c6a3823f0e7136b6397816301b605626d5c5170e6536a628b87329b4f1af43a04da583f61ce26d1cb8f173d34066808ab89b43340455b4d9f9a022ad26cecd0115652e8e5d189809b372e8c4bf4d99974625f26cbcba312f536565d189789b272e8c4bb4d359a6a2452692cd251201364669288fe9b1f349447e4d8d9a4a23ea6c5cd2511f133f667e88de9b1333f446e4d8799fa236a6c2ccfd11b1360e67e88d69a6734cc4664d819a66232a697cd2f115d35fe69788ac9a5734ac4424d7d9a56220a69dcd3b10d135ee69d8866974b2e9442c4d79974a215a67dccfb109135de67d88469a4f349c41c4d319a62209a6bacd31104933e667c88149ae733e44094cf799ee1fa26b8ccf70fcd348e69187d69adf348c3ea4d6d97221f026b5c73f0db135a639f86a49acf1cfc3474d658e7e1a326b1c7370a69358639e82f69abf1cf40954d5d8e6a0042657c5fb0bfa32bc3dd8cf09ab71ca400b87530031356628e87329aab007c3944c8782b21cba648cc91190e1a0432386431aa9355e0ca81589aab111c2278cf49aa734e402c83ef06fe1ca26a8c7411a9f1a5c35d4d4d83861cca6a5c73108161b4426a4d498896115c67a4d478e7215642b0873b039a07c26a2c16b0e561d042d186310d71350e34481409a83138c36386fe9a7f193469ec0c31a6f04540814d01955e34045584ba392e633fc4ba4d339a5e22cc6998ba29a5f34ac6978d369a67) (ReplayFast.packedGroup 6 0xb241658cf29b7319343258db902093f8e326864b1b72040a7f0c03f058a040a7efcee5031d3f7616f82d30d713f6e09e8e2505be1ae27ecc4a10cf53f5e02f81409fab0c343a04fd38b3e1caa7e8c47118f611ba7d5cfab0b461caa716c6311c593f3e78086310cf53f363188fcb893611ba7e4cf010c6211ba7e3c6971d553f1669c83c71f2604f27e1c37d0e513f061c283790e913efe3958471095e0fda7dec6970e893eee696803f08493ee66708cf49f6f3bb40a14d579aae1cba62ac2e9062532a66388cf09bcf05740ca81c49f4b06540cc87450e5e1a5c3914cab990233d27d5c74102d63eaa7cbc40b1c553e7e2ed85fe9d5319ec7d4c62b1cd53e563a283190e613eb62c68e029f570ccc3a082450f360c2418682a91f561bdc2fc85f31f5a19ea7d5c741048a0ccc18482a9061a3e143cd8fab1f2a1be47d48fa71f2219f42fb8ea90e8a0c643988f9f0e553aa6754834b0e4d3e9e1a487451f0e3c827d4c741048a0ccc184879b061a0aa47ca864b0e760a8414d833706723ea401f8c3f19e63e9c7cb867c9f4f1d04122833306120a6c1508339066e1e6c7c2830d05523e543258fa9187e33cc39d803f0cf23ecc394833706663e9a7cac6831e5217dc7d6cfad1f213eae3a0824506660c2415482a105360c3419b8fab0df23e543968cab0e8a0d2418a8f9119e619ec2ac873b017200fc7d24cab8e820914199830905360a847d58f950e5a1bcc37c82a91f0a0cdc3cd833919561cc42708741048a0c34754830905520a8414d8f851bce33cc6208c3f1f52156433d84a11f22041c0df8fad1f0e34b401f8087196a176c2a3872b028232a40a48f9919e13ea639d803f1f51379e68280b91cd638940a1805917961ca43958109088a12847424cab863e33cc6828e6b195612847c88dc302f202ec06081070e5200fc6f3873a995719ec7d98729088a1cac1be846e9f571d04122833306120a8414d8fab0e620c7c67981230172050a7d5c741048a0ccc18482a105363eac18f818519e602e40a14fab8e820914199830d0f363eac338849f1f221c1c1a48fad19561d1465a85db0e36179c6788c550e5a3e742148fb598ce38aa62ac3490e8a3aa43958f990292315277ccc4119e531563958fb118aa319c1fb814106fa3be262ac72b1f62136c7158c55191a318c1bc83f69f6331a46368e2a9f331cbc25283d309853eae3a0824506660c2415482a105363e147d58f990cf617dc7d84f9985520a8414d833706660ce4325873b007e3ea461f8cf31f4e1ca40e680bb041204140f78f989f4f3e9c7da4fa99f521cea7dace850e553ec67d885fe978b38945e281409f67156439d80391f453ec62ac873b0ac20cdc1998339007e083461f8cf3017204145e581429f5f01546774fad86921d147548f870e453eae3a08333048a3e1418482a91f3e1caa7d4c20d03da082a7d3c0bd1f4b050c5e581049f4715647608fa1839a1cea7cfc72d0b1a165c7ce84291cf634e41f687291c4a035c2374f9d8806102c6784f9b817604147cccbcd00353e5e25081031786041a7cac33309c61cc418f8cf31f1b048c7c64f9381961ca27c8c4a1093607127c7c72b0e5a10a42128c4f18e631743a4837907ee31342384f8d8172050a7c5cf7f1c4a01846774f8986ce1ca27c3c19f0a0a1cba7c2c74102de0a9c1844f838e5a01cc02a80909f031ca400b875500353dfe06580571c493df61f8872a9b031cac1f78ed31a670f247844d6f80f633ba691c11b024e1cbc34b8ddf098933f644788969a6b34d4692cd2519fa23944784cf799ee348c6b687bf0f7a35bc3e787570fa133f667e8d331afe228444f8d8111721dd445d4f7b93063c044c24f799ef21cc47bd8733142606645084f799ef21d14509850314213dee5098ed914213de65098ed514213dd65678d0715a13dde7bb873b1eea1d0c2e38af89eeb3dd43968af704d22be27bbcf750e5a2be41338af69eeb2be47138af69ee72c7c6868b209ee32cc431b8b2e9edf2cdc6888b389ed73dac3988f6f0e862ddc6e28b749edf2dd45bb8f6b1edb1b4c3984f6b96ee3acc5ba4f4d96ba3d343a082d916bd3d365ae8b5f1e9a1a243a14f4f96ca2d9c7a78f559d521d127a7cf4f1eaa1d027b4c15f1ecf046c0a04f65824604fa625c3c319e1314e6298c4b0e913d1e01f8f469eb70b7c7ad4f639baa1a5c6d84f61948a14945234f5f819604127aec4c30e5d3d6e378833e9eb307043994f579a1633c27aacb6505ce2d9a7a9cb8717113d460b382e5061d3d3e5b28dd516cd3d365ae82df16bd3d2e3a185d31df93d260c887309e8f0b140834f4583ca1d1a7a1c67f1e831eb43414f3f858233ca79ec13d028a0b7408f8cee9e7718c43404f39819600dc0854f3790f20f7443d4f35920a033c4834f33989a1d22798c16f0e813cbe085876702113cb648b845512313cae22887489ddf3bbc0844f298c6e1a02793c16b0e813c961b287289e47065c0ca81990e8a1cbc34b8f1a9e431d147548f1a9e3f1c143a14d3182d618c43a04da583e61d646d24cf999f234c278ec125027d3c1639680371e093c6e39287449e330df41b24f178236057c7634f158186057c0a14f13948a14c45234f1194ae29640ef81e90e8d3c3e08d815f02893c365f88e949e171cc4092807303253c261e983db19e13c1e1948cee9e0b))) (q (q (ReplayFast.packedGroup 6 0x35ea85fcffb161542f68118b0a9a032a6468050119532404285dca97202142e65368a80a16f29ac54050b594da2a0a801ca6b1505344e6898a54a02b405452a5009a012400a727ce4f20053ffe8048ffe9adb393c7ff4d73935626f26bac9a913793fc64d489be974725745d14d359a6a25126c4cd35128535fe6bf8d889a5f34bc7f84cfb9afe3fc267cccf91125349e69388929fd3349c7f44d79970a2e226b8c7cf1ae12e963e88d709fcf1f3c7f34d938fa23f9a7b9cf7316853ff67fe8d929af73ff45864d3b9ffa2c1a7bacf751609364e7ba8b089a4f349c43f4d2b9a4e34aa67ccd2719f13fae5b98fea9ed72dc47b54d1f96aa347a690cb531a413fd658c8ff4a04b2c5c7fa4ffb958e3fea811cac51ff534065568d00a0232aac6804da195523682807caa71b41367e5528d9e9fdf2a8c6cf4d9d9542367280bca9f1b393de67bc8a5c9aef35dc5264f799aee2922689ca351a2540565198d129a3b28c468e4d1b945e346a68cca2d1a31345e5158d18a003400468b4d15944e345a6bbcd771a2940066bb8a28a00728048014fff93fe400a802c9fd20093fb64fd9004a00f27e48034e4993ee401a80cc9f52031406e4f990189ca3394480d501393de406a6bbcd77202539466bb89f0a01327648044e4f93ae4022805c9d5201537fe4e9900aa01b27448064e43939e403280fc9cd203d40864e5901e9c833904810501d938e40826bbcd77203939064e48d779aee26ba7bbc9b31aef35dc4cb4ff99aee266a5d1c9711745366e4b78d9a9fef25b46cd4d9992d636626cac9691b31365e4b38d969c8f391c6ca4f7b92c636526bbcd771ef5391e4b28d779aee252a726c94f1aef35dc4984f71926a35de6bb891a9fe7247c6bbcd77121136366bb890c9b2323bc6c84d8f91da363a7b7cf6f1b19362e4748d8c9aef35dc6c54f6f9aee23aa6c4c8c91b113fc64638d889b0f23146c34d859186361a7a6cf4d1b09360e45f8d849aef35dc6c14f4d918235de6bb88a299fb35dc4534d2b9a5633f26becd7d19f935de6bb88909fd322546bbcd7710f933e66bb888099ef33dc67c5027a04e33e26d1cb8b1b453d3e5c68da29ae31ef46b84fe78f7e35c268fcd1f1fcd34866908f4e9a3f347c7f44d219a423d327facff51fe13dce7b98f6e9feb3fd47f94f739ee63dc27facff51c993dce7b98e469feb2c747fa4f7396363dca7fdcffb1fed3ff67fe8ff89eeb3dd47bb4ffb9ff639027fecffd1c853dd67ba8dfe9ff73fec5754ffd9ffa2ba27bacf7515cd3fee7fd8e4e9ffb3ff47284f759eea39227fdcacd1ff53ff65658ffc9eeb2b247ba4d15944a3452801d0031fd940168028ffea00f401c8005019a032405280dd01b1ef1404e80989ed202d40764e2901c97472e8c7f74d9b9b36403a6cccd992021365e6cb90229b2b36548124f7b9ef625846c94d8b91ce362a6c1c8bd1b05349e6938d3a9aef35dc6bd4d279a4e2e926bbcd771af1349e6938cfa9aef35dc41b8d750ff635ca6b8cd711ada1f4a7b6ceb31ed942ce2d08738a1631a2416f87429bbb37743a1502da05a1d0a734cdd71cd13e960cb8fa49d6f343475b4e8781863a1a6fccd0d1bf142be28b8732a15b34b41d04d419a821d0a6a3c55b1a8d314e69c80629913322462950ab8a321cca61dcc3b0e8942a668882baa14f064c39850a5831a1cc2851c34f0e89428628d873299ff33fc24a509f8a3e1cca84ec5190e65426e2698730a1331354398509789ae1cc284ac20f0e75424e0f98738a1230c243a0508f8e3e1d12846c4290e59422e00d8728a11300643945087897e1cba842c6bb0e81420e26d8730a103131c397507f898a1cba83ec4c10e5d41ee37e87429ac337546b050798a7a1ce283bc3510e8941d60c58730a0e714fc39c50719a1a185a6b4cdd51ad141be0e28732a0db0c443a0506b861e1d02834c1bf0e65419e0e18732a0cb0d143a15063884e1cb2830c4250e59417e215872ca0bb0dac394505b86d21ca282cc0930e59415e1f7872aa0ab0fd43955053812a1cb2828c20d0e75413e683822ca09b084439d504b81221cb2824c3f30e55411e00e8728a08b005c39450438a761ce2820c5390e7132ae6768caaa07f1cb42e584289b6703dc6d9503d8242129c397503b8e62320464184daa073032c0815037820e040c07980ed183633ca7e4c1151f9140d61c0872a9b8b3acc6e287309f5319ec7d4867ea067341c2bd5031832a0674817c7310d8e1d12816c195033a1cc46a08744a057197432f8748a053156c319867a9eab1d041728fd4995733846554dd59baa3d5267bccf70ffd409e67b87fc9ef73dec4c350259ef62622811cf7b131540864ed89dea03f276c4f0501d93b6277280dca03140d40665018a08a02f280c5024f799ef2285a80acf791431404e7bc8a149eeb3dd45694f779eee2bea7b9cf7316453dc67b88b329edf3dbc59d4f4d9e9a2d827a7cf4f16d13dae7b58b78a0233dec4c6500f9ef6263a806c9db13c5402e4ed89e4a013276c4f350079406282a802ca031419400e5018a0ea0033de450d4fff9ef228727fecf7515a93fee7ba8ad69ff33ddc57e4ff79eee2bfa7facf7316493fce7b88b349fe33dbc59e4fef9ef626427f6cf79143d3fae7b58b7a9a4b34944894fe99e9a2d8a7f3cf4f16d534d669a892c9bab0b9c6ea87409fcb) (ReplayFast.packedGroup 6 0x414e753876520a5479e8f191e58886111467a8e6b0c4a1a028f1c47908de18ac6ef51e188f21eb423951df8b9a171c2e58ed10e75477612c825f19dd476e36686c32329467e818819f233d476681d8fb8a3af34b483051d59986177c5438b0121e9474e54382031509461e6649186a3a3343c2218cf4a38b26d48e251cf9a0a3f928e6c0cd19e5470620791c0a3971d0c83d87b31e3d472601b9038a38f35246888ebca38b408480d8d16a387301c82651c19d9610148dfcd0919e146f658085e9160546ee6f08deca373469c3a24f879f0e1d128d3d1a70e8546de5438201150946d62959040a36718c48bc9182a1b3143486c8d68a36336cc08251af878a0f4467851ad8f063aba8d5ca6514f22a548078ac3217e40945898d3b15823fbc5478a91150e2a1453a820114be33bc52c81eb14ad378e6638de29c432f4c5e581ab1abe38840d651a99a5a040a8d3c4e30d8e3bca8cbd1970e8546962c585951f39468e202840f1d96341c678858b22894686090811b213132ae73584431955467e090811b1c5532ae655847d233d3c6e81585011e35467e23a919d86f60ddc815519b96923f945a35199857e33ca75dc72d19e23e741e28ebaa32f40c40ca8ef309c61cc28cac745032e1cc28c9c171021546462ce8ef0a31f15647e7518d8e82162c8428cbb0c01462e3848600a313065439851879f3a1cc4678811b080a3a328c2c40f080a33c28c1c4770f3e11c28c0cd2d20bd45fe398812322fb03b47a4517b8aa617fc64d8682a2f3190c3238ddea2ef1ca43968c6f072a0e643a44c6f8e521cb41e2905f18de41728b4c3fb22d145d68438c6d20fd45ce6bd90c0a2e303e47a44dbf8e62050c7a480b9019a36fa8b7c3ff08121d228b6ca45039e291a8b5c94901ea251a8b4c4010e91459e24f855f0cf545960e6803b2089458e39784a920fa3184634908ca2c317e477e515b98ce456a8afccc719e13cae2268f2aa2bb301c828515b98c23d728acc44d08a2398a8abcfef16262b0469d51558e5e3c2467884a52101454e2768eed0e62069c6435151839638ca8a7c48508fe33d28a6c1c9209d452e2d18e8a9b4b369439c511b88de3f4488d5149878e41828a3c5530bf545166f08600a2871cb41cb905f0802102467851418712415a5f6ce1517da39ba89fc7451daa428a89eccbd195d44ee1e183cd1bc12eb6397815f0642046c76d814505b60b7476f8e29190e2eb45fc8ceea27306f46d45137969239545a34f9589d613ec7ca51359232037448b51338e6203b409490a69e8b07747a2511981e244626f0c5e11bc144c6824912f80da01a4677510585be441275ece0d1d7944b622184451cd530ce0708c29186611c41c49092a2571cec01d8e80a25334e402c8fc320ad449e4508079113d449652c81e714ad448e74a8c311c51448630087b70bf93a06740873aa23f193c3258e18a23b04f43bf813ea237336c7354c7d98fa31ec83f5103a2061a026f1cc691bc5446601a8104a22f1ca47c487a520b9445634b8f5ca227377c238511182be3b6a5e4cbc91bd1443e6968102a21b1ce41bf85232081442e74d90850d0e1a746785109823a0512883c11d0285312e1e68c4aa20b1bcc70c50f385d63a42723c64519e939de3a085a91ced3fe65fc8e289ae70df47e64cfb854a0a7c6794f6f969219845a34cf79fe633dc6c28d8f121e3dbc6c589371c82365c67d8d911222249449e8d251b1224ac49f8ba312b23fdc6b98ff912aa36544d389a31c8e26ec4db89b51ffe402c806901f202a3fb4724901b216e347468d8d1714a629445278a6714c6297c53e8a7914ea404454a8a9121e5440e3dc867ca203155c39d50ff83a638ca87ecdf51d5543ee3988db321052f8e5f18ceea1f32a1c2a08a84a1eb29a453290bb21e943de31186950d8143d653e8a7915262a3c879d00f1fde2b0c56090bf1a762c4c81250f189ce13d47ca50ef9a5a0412876c315063e43ae3a284ed0e6143a627c84e91f29439e6168cf2a1cb0c643a28e6b1e3540d601490350e51438e029805b19dd438612285a50e81437e39583871da543761cd87489a4f111474250c394e62a326c6ca73151134565258a5a9aef35dc5304d1994962982809d0131a3139467288d149ee3404c68a501f9362407a80ec9b120393dee7bd89989c8f391c4cf4f7792662532720c93312a54006485891c9b17242c4914f4d9e9a362a6c1cd831b153de67bc8d779aee4004728ce511c823ddc7fccff91c8f391c726ce4d1ee23fce7f98d8d1edf3dbc7a6ccfd1e99379e6f3873299ef33dc8615027a04e349a6bed0271af934ae8138d2aa1b7409c8614f79a04e3de26bbd0271aed400681390009ca3409c7284e41a04e39027bbd0271eed3fe68138ff89c8f409c7234e4da04e39327b8d0271ee13fce8138ff29b1b409c6c64f6fa04e3dba7a6d0271e9933e68138cf89fd3409c7f44cfda04e33f286cc50f0d59435e28785f0a1ab17bc29b50d38bde0f92868c66b0cd1433e33583a2a19b1b7c36e50cb8dbe1a42864c2cd0025431e17d82f8a18b0cbc0324d2f8db61a9a695cd2b1a5d430e69588a89afb35f48614cf999f222927f4cfe91149349e69388a4a187349c4554cfd9a4e33f27f5cfeb170543067f58b809a3f2d3c68f4d7b969a347a7facff5168940968128b449ff73fec6bd5023a046)) (q (ReplayFast.packedGroup 6 0xb4c16a87430c96191c7b690310e76419c01f872b1f264a9c7438fd11b7233d46878ce319c2486439886c71ce20b946da929f187a04746794f35a56a1caa7a7c7431b8a098c76e52b7a56e05747a78f351e9e1cac8fc80590e5249fc08a837d1e024adc02a805f02ba46248c18fd108de3a1c66b91071db61cc48f5873b253600fc3218db92522352467a8d0f19c633946708e730cfa419c7508e7109c20b94722921304c647749518ef317e21adc7aa52138e76414475f8c4319e6484c60c81d90e723b3483c51eb8c8a3ee48814f4f8e5647e402c872924fe04541be8f01256e46243a086311f92460c7e88cd71e9e1cec94d864319ea338c2d190849e9f4adc8c4864b1e9e386295bd1f9027604dc02c872900aa017c69c872b02ba462493f81151e020df495d82d305b20b5477a8743256e192c32386431b721cec07d91eb0c6647dc39c8d05088637f48f1844b190232146418f89039e4a34749929f1aae3a647c38cef23ba416484d51eba3063f4467a8d0f19c6338490c8e730e62138483352bb8e8242c431885a31d3537ee3ce90489e6b18dc31886330cee424439c82450bf547e68fc8f3502ba37ec31b86310c6619dc8488739048a17ea6fdcf3524fe1cac780815d1d0e04f28fccf3524fe3c04395815d0e8218c4743813c9e9f1d04395864b22961d0a79ad27f16a2045449781171e023cd4089895f0e5605748c48b3f11c63d3c95a82d305b20b5c16a8ef50e862df432586470c861cec54e921f007e3e4c3fc92b7117639d47538259161e4acc8fc92b916de37ec336863323ee2d2439c8a7122da4aec7498e990b4e223c8f58cef1dca2b945119225023e01d403780710e6227a43a28d7911423c4490e89ad028a46f486080cb1af633dc39452bb85a61d0c0ae8dd505da39cc8f590669bf749fc08a872b256a0b4c3a1864b0e763e4c32186471dea0b54780815d1d0e4a9c7e88db919ea343c6718ce1221233cc7398dfb20cd4ae631885a3254e3f4490a86c0a56f1d0c8cb84e520cd4ad63a090b10c62168c74d51eb85a60b5c77a874309c21394325873123d61cea959c879225e21ea958c7431b8a4192957cddf1bf93ade06a8eb6a55b08fc67752ab948a075452352a983a60354719529f9bbe4a7a953c47708e2460c06792a49fbf3f7c39852a58e5200e494452a384b244bc76952a189764a7e8e38c86a53b019c0358ceea5371d0c1318e18a5333b948525297860e3a6a94ad12f1ca5454606482a522a14a4e02c813c9f2700fc1be8f9325114a46325873b007e45e42388e8725114a3e39d8cef23ba07fc8285289870e4a2439c528d8e760bb41758cef23ba33cc0ff8eaea5130df4944528b976a3a52944c72900b24a1e1c4837d0e520734822510981724422942cd4908ed4a0e7e88cf4a5033abc3c19050a0b7416c6328f24a4ff1cac8c4927923921d0c93f82d324f949fe395874123921d0c8c4927924fa3f7433b85faa4c318c43a0527d8e863a2c70c51c9a3123f8c93391c9019e1ca493e874102d641a493081c6a4fb0df43188d7308e641a48bc927b82ba1cba8c4c2c70c9a1d0a93cd27902d641a40e392610e860b4c70c90650b46169c2cf826321223f5439c873b0c6e0a8414d83491f4e19243a286711cd63a1c6828c37986e33ca930cfe30c8e190c93391c9019e1ca41be849b24c2478c2709188a4f3168c3a052778e5e3e1c840908709461a5c8ca5275a23a1cba939cf0924e31a1c360526f9142104444f526da12e31c4841510d8e721554886526b8e8a45d48dd5249a0ae49247695269a07a0512933c0c31fc5499605b9108a4c7030c7f04c2b9856321a7d3cdc51f4d49863218fe3019e478c23c925d0e5d497e067813ca4bb3e1c32191d8a4b702e40a24f879daa3e1a92cc383208137466e88738a4af098c768525585d6321a929c7410d3642128fec2a323f9494615f80f3020d493e2ff870d1e8549360b88144a4970a8c14e8dc299ef47b467b524998c232cc8a252278e5234e4913524781da02e408552458bfe1ed43005243824602fc0a2524185ae0c4a8c4d1890e5d48fe8308c6320c548f62218e6aa47700ec81c52399fca36d291bc67f0e1a17fa7cdcf9b0e5148d68bf8ead24670a6c87951078172441a85fc29b05c23a428bec731025245f2908ca6914fa40448de8b0f14ca484453c8a87150a2a54101900f19e62b0c89290bea4631abc83f51d9a06206548ec5211961e4842756c731245a046c756522f81e63d22916c2c3242548ae52c878514ad48a652281db148d489e065813ca44b1ccc911c19d20cd455e0ca9066a17f297c85f8a75204a2a448ab52219142103444f521f9232471c48b521d929236cc4a3521b85c633ba90cc1051c1203b46794e2182e2388290bcb01160640ee136826b19dd47c609e9091019e47c28ecd1d9207639cc90acce319e9484e15082d5019a4542908d1bd21e9483e5438789150948362f385fea4170a846794f4199a219547a08fa8a41337842ff52079fce0d746b85205818e04f2901ca450a56291a900d0930f0638428ffca87150a08140fe8746a3fb0a7467951fb818604f28fccabd0ac22aea8fbc6250c5633d28fac9191a92245a82cc07b20b147ce52c81e314ad47c631b846ea3df17d477f514d85ae45328f6cfe706be35c28f5cee520a547a66118c3d19e5) (ReplayFast.packedGroup 6 0x387c95953079142227c9108ecb0e61387e4508e1f113d4b1e5888f731695363e6c792c697f72ffc5fd8e7ea36b41048da81db0e514bee5618ffb1a764bea982c3c919e14c0e2c5859519e1462e8c58ef29ac71ce439d81cf1ac54c060639292a2db3b7c08e8c86a45348a48b68728a5ff015c67752fd9ff63ff497dcb1320494be66ea8f5ca5ef1d1436391baa5eb16842ce8e90a27b415c89e8ed2a5e7415c6308ed2a5e3172c2fd52ef98d2318c82a52ed8e5e42043d7907ca5d74214974c4b71da54b9e1628e18a5cb0b141a352e39626347c5888f72a5c33af448b52df82ca40c48375101858a44027abc3d51ead4b760b292db832a071a96cc05702893b3e201840b1d9d4b5e67b82d320f54b5669c80cf02794b4627384ed25a13d5e1ef8f57225d4b4e9028728a5a31d147aa872ea59f139c27692cd8e5e0b943a24f3f857a3cfa965cd39019e0512964c3c70e593646397811d028a2f04643513d98c244f25d1c4b721093de66af87289d7731842ad913da27a17f26f4cbc71bd1392e725872d235e3aec2e29234a2bf418c91f915ea40718dc1828e9aa4231b1c6f652c382164b0c08151c981964a4a93cd2792392484287ad1c924f243d28ead279239247528d5d279239246aa7fed2791ff9485690a92031ef1393690192151c993fce90a92031fe536266c48ba2a04f480c8134d7da40635f267cd20319f13fa69018fe899fb480c67e4d8ba42a362a7a6d2031e9934ae6958d90a1b7480c86d5023a4f2408a6bbd215240635da7fdd2791ff53fd68e48ff4a00348548005025a39240927b9d1c91ee542f693c90bc9a7749e469d4f75a4f23dd2728d203242a3942963d215121d4b1690a89109a4b349449552c398722f2c67951d99f0e377c8ec872ea58309148594e138b8e384a95fcf091eb94af68c4810299ef42c416c87409e2334e409e515f8bf63b242ff859522bd4166319838708e9320e6f08cf10daa37b292cc7390a46496287ece2d19ae43f283cc2c70d013b363968f9d21194a8e01d8d369b4f1d042c8869d1b4d484e7c390311bdd498693087429d4300e41318e7499cb12d47694c6b8d8e4ac282ec7290bb61784625905d1e4a0fe42968c6b1bc146d639c8383236937a661e8de89d5b3ae439c52b985a605ac0a152358e5a417c3d490609abf1cac1e3837d20ad43266968102a08f2a1c2a18a84976f2edc8234d5d8e8a428c83b8c2518ff0c546794ba9a112356c5d487469e9f32f463b8cf10bb21d2274cc4af1da54a3680b8d9d1b1b483c6c64c85978633ca93ec5bf256b1b4477e4d7f82ba3b6a694c72d0b9642346f186009a6b34e48fd503d824e40f43984d899a4a36244978d35122e1dec48c4d2ba40634ac45d88b91a5235fa907ca9b241e2a7293ccae324f21ce48708ae4a4f32b8c2d08ae4a3932d048c48b3e9a4b349490ac905019e241a901c72b0ff20e243fb4d35925234d26bfd0db1afd45b68b692030e714aee1c390569e6b3cd48c4872b257605ac6989215239249e43a18e9b04d23d6a95dd1891e6a4aec3188741256a49f408a92bb1e021cac79a864323ee341431887410c661ce4325873b245a3e4c01f85cd2312172c6dd91df1e0a34e402f80550e5237f42219179190a1cbc7c481cf1d5e4a346038e931d3233ba7d8cfb120a94aee93e91891e6a485495d92b58e8609a4930c2d31c314aee93e81151e021cac79a864b0c8e190c39d8f93254e3f4467a8ce10cfa477c2fc9128a42b0454780872b23123cd490a874304d24aec70c52158c96191c32186eb0e763e4c90a527d8e5646248e4927924fa1d0c169874124c23f7295bcfe322f2033c239521da2d64874398505380f610446778d091c0548567e88471242a3aaa93fc4ed0a413cd68c48f3524fe4ac4325873b20a618dc3188d310c6619dc84887410e7209142fd527f9e6a33a493f81151e024adc3979189256a1cec01f8f4f22f2414c3188d310c6647dc3a087391a0a0b543958f931bfa11e439480cf18fe01640e68db9028a356c8448ba917763574864812f1abe05fc90c809923ba3a641748e92a0a749fc08a92b70e5e462479a8f4f1e024a443954f359e6a414c31b86311a6218cc33b90910e821ce412285faa0a73cd493f81151e024adc397918920a605ac39592910e864a6c743873b0c8a19246ef91830e5201647125053a56e1cbc93f81150e823c048c4872b25221d0c8a58e189e6b3cd43a182d325761caa79ad2b50e7600fc93f81151e024adc397864322f23cd43188d310c6647dc3a087391a0a3bd43958f931bfa11e439480cf18fe01640e68db9028a356c8448ba917763574864812f1abe05c40bf906709ca414a79ad27f022a4adc3978f0125221caa95ac64b0e860b4c95a872aa56f4adc674815d23123cd4958864b1eda40c4371873b20ce48d495c86370cda18c431991f720d61ce46828dd505d60b947388eaca573057495b8ce924fe045478091891e6a4ac432386e30c961cec8189067246a00fc3958f93254e3a1c7e88cf51a1e338c670867d2572156c39c922d24321cc473882e51eaa47e63c3906aa46b1d043188e9b0b461caa79ad2b702ba3cd433686310c6619dc3a0873905a61d0c3258f6d20621cec8339235048a17ea91ac6330e7218c43a08e93246a37541728e709e6b49fc08a8f01256e33a40ae91891e6a)))) (q (q (ReplayFast.packedGroup 6 0x98c76152fba7a229a45328a7f1526403c68092fb21ea2b049c093b49b87030c6e1540785ca321a7d7cfaf0281501676c909c9ff33fe4643540397e2399aa00cee523ba412a9ffcb0f237a4c9a970d2e112314ff652f93fb94ea4c9e9e89326a7f300fc083528da1864a329fbc72b0b96375c9c783c1228933363978745242213fc7cc8de09e2734ac47293311ec24f44492893b12aa36544d089b71c8635f46c28d8f124224dc4a88d97133a26d481090071a36294439889eb224e406c8138d171b06293c8008a651eee29e47bd8a95203a34047b88d1914ea4c9e5489326a26b1cc4092873100e63a3293ec4e324f94b1679b92b30e5d48a63c98356a403480439c4d899a4a257c6c44d259a56349449292290e5e4b1489a892ea45334ac6928f2d12493d867b0873924523c4c39d4cd199a233346ef91e0a7eb3d5c7294caf8bc232ba762c73309c23b12708c0cf243134ae4728d2aa5571cac6788f090b1a3b4a789cf1325561ca28b2d1650e513d1639c81cd05363d146d28e11042600943a34cbb997633c29f9c6e525614fc63a186cd1df94fbe5808df316054fb620a8730a7d70b843a253e985c641b29f3cd9922d62542915ca6914fa29fc537922b14c54b1e69d8f7516264b1a95bd179256e3c0423852e7a5ce1d0a9f2c2c52535384e2cf8e129fa73f4c89e51958da21b148ca53e3854e1ce439593bd0b3e0e1c89e53e19a7204f29efc59f1aa54f760a1808725854f6e2ab93d98c9619ea9ebd0310d8e3db491cd2390e894cde7ab9336a7ab046c78a53d38e861744345907aa7a32af42b08aba97c73a3c5f1516d85461cbc8b691fca13f1ccc967909ea79f3e1c8188deca79b375434b8e90a7972fcc67753bd854e4ef29e4ccf705a6472a9d2cc87274a3a529e3c0bf19e54f16067813ca4b7048c92d52118e8a13fc9084ed19da21cb29e1c7410c62353a9e0c49b0a414efe1ce8d1ea63f1cbc34e8ca3193a4c7a9dec55b0e714eee6ea86370d6241aa9dcd07b19d23bca73ccc290206305c73c53b787161caa9daca5f1fde29ec54753b3863241929d8c6370d6a42428abd1570e652eae39d8ebf1d5e084c5d553af8ab217ea9d6c5a30e553ef60ca81971f7a1cba9d5c7412753168c74d53a78e62470483a50898e5e321c76f8ebd08ed35566aa875921114e967a48e8d1bd22ed41ab53a384ae1cea9d0c6311d554e7e91d873a976b300c5f98bb4a73b3aac9ccc4b108ed44e67809138a14314848508f01038d37de6fb8dd527314e6e780811521393b560d38ed50e5e14143a253998e5e44c474a503386fa1ca40159045250e075439d85c1206530ae6f48c2aa72f1cac2d19056a72b126c7e68631088a471c8c152c99a5a00fc9649060a727171c77e502f85ca046c81753919da6415c65e8c4aa6c3139429052818e820a9c74851738e8a35e47b791729f5f3f5c7d74c398e7630e46219280a18f431c0d650dd872e4372880d1892201389e71393610e594e3e3958f0920914e362e58ef0a7173d5c74a53899e0204546d45387a14e31047464d299a5241229c2cdc127073d2460490a6a70329c49158a6ea6ff471c8f0537d82d6126c399537b9f0e419a7cbc7310da23e5a9bcc73302d641a29bbc2e30e894bfe03092fea6eb11bc9b9cf01093641a29b8c2e31fa94dbe8c49364a6db1d1439791150d2e378c6f650eb862e0c84875522382ba488a9b5cc0520a14da62ac8fcea6cf4a1c39c53658ab238b29b1c62f0cf54406880867a9a3f0b1439d4c7fa14641dc1798c7e9ee73dcc68f4d259a4a2502962cd25127d34ae69592c4a6c3173413487429867036c6194c8399061d12950cdd5254147ae32491ea975b0c7c5d652dfa5be1cca829c07520a5454e27a9152a65f4cbc3a24e579cae1cca93ed27d0e853a86750872ca4070e1c395514d8486453285fd0bf0e8137be7c38deea16342c490150ef819e43ba887c0cf221d47b68f68728a6bf421425b8472a31f192c8c753518e520f1c9a84f198e761cac1e480cf01963c629aecbff20c94d6e18e8346a6b33104832535785da33ba9aac6310d2e1b0278cc729073a3c629a8c37d26a14d4e1758cf2a6a31ca41ce8f2497832f046148cf29c8f1924723534f8ab23ea432486451cd647dc8814f198a5a3c629a6c37d0e554d2e325907aa65729d453b932b14e14d2665b8eaaa65f06949974bab97561d1a9a3c32719e537ce2ef8df2a68b0e748305343818a1ca27b0d2291ec21cea9a0c73b267f17242fd533d99ee0ccc7b68dc8a6771ccc27390a0a6733db477953379a7241528e7d1cf1ca94cd61c38d80a6671d1476a8db0a663264c81e8994a65f0b946da532da162050a995ca6f24563452994c72f1e1241f27dad17f19e54a2e5dc928a98c7318c7da4d6f80ea35ba993cda125f62b04992cfef1b3e483c5455323818e035c23b53219fca1a0298fcf09210d445688a872ea63b1cc43639082a6373db47a453198e52031c01c8027039a016482252c18e8205b496090909a6b33dc69a4bb5976a33ba98bccdb18f633d298ac7430b963bf2618cc31185e36d27fdc72d09ca3fea989cd1119e52fbe8488bef20d54c466ea814f20f94c3e395859f22794c362e58600a617172c3964ffb8b96418285dd0bb1526403c5618a8f1fde2b047fd8a8b202e2afc7fe8ff5161e2c4a984d0db1afa) (q (ReplayFast.packedGroup 6 0x344c68e941d2172436c79b83c107a6319445d92ed1b2636142248fe91b1e4d3c6c189210e762a7480089371c82255c9f38d97284650ac4db89b51c864084724901b295532b62c68cad0e860f0c6258fad28e219dc90454c78cee44f29facf0927e9531674c91e0a98742e4a185115a07a4452a60c7411d363a1c71d54558e6227a4a21901b28a94a860ae811b254152fe7f68d1ca97b3b8c64354b5817252d2a1dc739007e38249008cf303c25002a5acd891a4a3fdca1089bb1ffe40547969417127a25546ca9423136e402c7f68d1d283a390c7248d1b283e29a485a80cf019a030c8f194b5125e50ea5eccbd9290150ee39c8a71126e344453e895119e6365c892942b14c626d453c9021152a406c6808d17287533966729084a9771564a07549f9c023c5c25980cf23c14bf60b691faa96327ac6c48d251fee50844dd8fff202a1cc489390db1b0a363c6958921127a25546ca9423136e402c7f68d1d283a42e47218e491a36507c5348a7d204e360c800893912a2365ca1589b52042406c68b942914ca29e454a8d0129623c4c97e949f291d4b2e69c872f02c2380408d8f172596321c74380cb019a18ac39491c70f3a11e2a5cccf7223952bea5790aea8ff409ca3f52e38d86190c78f532799c63c0aa42cff31c825214993528d819a0b6c09e4d15a64a3454a0d928d25c552de9a7873aa96b18cc1c1846ea9671a048c1846f1fa233ac670844519e9319e6e08cf3064e3d226bac0cb1ae931866308c6720f9393681e907ca1b3436428353279fe6408480d8d172852299453c9453152a3dc4680901d264e3dec53a8f771c9a297c4a391f5224a03dca2554b1a01e36849078a8ea5fb50649988d7714ee2a44992928d2836509c97e4fb98cf619f47e8847119ce191c7dc51a18b8e4eba8d8c135236246826d5c7331b5652be3d8909ca95b472c2fc867aa957345c68d9429283e49e28dfd26f237d3ecea4d86010bf61ce42ed8fb329531ca4a53c3c3079a312ca52c58d2289528e3848f5c9c0b34e4713841f0b8e1cec01f8e05209552862c68c4aa93f31946c9549d8b8e15642fd549b8b3e3bc28ffc73b153a47fc97d5237a46e3c7aa4cc16d23f6477c96b51ab953a40448cd8d7b0e76485c8d554979b0a363aa4acd7b292743047a95073a0e61e848215491a36e4beaa47d2171a0e4fbaa3ecd7d28f9521e15f9486a91b1d0c325943ea377171c9d74c638e8a318c8dd548b8f3a3b4a8d5d459235633ca8d6c1ff2359522666e8d68a90f30e40824cc1998217faa1cd43920015216a1e89b49cab341472a522f863e48baa41c2c3057e3b7a95ac7430b724ad2866c5071ad64334285508f8e8a37843a28efb211e1b143508cf0995f32bc2fe5481a42e340c9f7547f9b0651faa16d42d1ee151fe7b89001285b50b480e547d9b0a361c45d947ba442409a7f7cfef283551e66c19000a8ef48e479d4cbb9de632ec30054718e8616e4a385475847e3d12a39c9c309722702a38c6c51e3d51be0b7811520dd51b691c8f42a38715848e1546b8d8a3bca601cc03251633ba90ad3bd2429516654e873b182a474c8cd9458a8d3401ca22546790f23d5c43d54658b3e1ce25d2cd8921b636146c78d2b127650947fb942113763ffc80a8a69216a409c6c18d8b126e40047208d97285626d4810901b1a2e50a453292fb14fe2a1c542945303fa3dc45d2901d1c9a3deaa1dd43b264d51567bb8d171ef650a480e8a651ee251525dacbb51d29517ea2f872ea8c730b470a51c5a8564714a14546185da08fc748545f8b4e0fa49e68f5ca8bb15843014da58e7208fc6d28e90a8b7169c2d18e90a5c7509c69d8f7525c54b6e0b192daa5330b841718dc12531516697d8d7aa8af32fc678545594fe514a5d2c7291b262e94006800f0e8d514e68c8a7b1ec2514654a8d01264d513e6e0810ca37f227ca2093ed237d51369f68cf0a89734346795449a02e509aa23ce49288b346ca0f54439292453c4a35441914235bc44f543f8e86171c83d543d9b2e50aaa1dca752852297aa1cd0271b0550de43c83df10f550d668b9428a78f03549e35433a7da227aa18ce411b2e50ac4da9021200e346ca0f92fb2852345ca17d01b203227a480e916b285b3ddc7bd4d559aaa1ca26bac0370205485631b867a9ee7346453d8f61151e4c94545941b202e34eca138b131eea2c447b950bb9bbe11ea7b9cb511ee54cae3a0863127553d867b0932a9b1f23946c753d1a7a242ea93cd3d124f147569e891d4a3574f448d55331a66223947b092149c9b23947264ff391ca3fca7a6c8e51e99360e4728d829a273d846894d159ec23452811d3d1204535de99888e51aed34667b08d18a17b4f4485e4e51a662239472850159ec240527bdd3311ef536266c493311ae93fc69988d891fe150ae998899ca8533d845275427a7a22afa692cd2512b134ae6958926a84b34944ad5423a6622682a10d3311349507e7b08a50a83b3d84529541ba7a22b02a0cd3d11585505e6958924a82b2d448b953fb94f2297c54a93faa7d308fc9f451eb8cf63f448f58470a3f347e47ea53ed9142449c9f6541385c20a6c8364e33859e0a840e982c101a238ca65dccc5197550463a08fcd0c620fb474d540f8bfe3b24a06ccc519e136965fa8da4a8174b3c6e08730a813167c2d38f850e714ed69d693aea1eb) (ReplayFast.packedGroup 6 0x1cc45be8da3135a478c8f08cd120ae3b4c979846f199644dc75d83db097212dc701863122d629c44e08b6f0196257c3948d5f29de4e441e688bb291e525288ac745222a4d52a82c12523b9540e3a2874323c64dd432a92e323b63c846cd55019a1653cc6774f0d8e5e1d041768f0d1d2136760718d8d8e5e32146434ffd864e4292811c7310236321478752db82da071c96d81971db237647ae903d1d8d52c63a2874320ae3b4c1e68f091bb251c46ea869719ee41aa789d0df1da61ce41be931897b34d7c769548f93d6505c4aa9425137637fc7f693fd0e62449c86d8f37111e409c6c38921126e25446cc89b71c863924a228a69287a26d4810901b286a299453f8d891ffe405485a948f17b23c4aa77c37d29de3a6423c548f93d6505c4aa9425137637fc7f693fd1b2a26dc7218e49288a29a4398912721b63cdc44790271b0e248449b8951287a26d4810901b286a299453f8d891ffe405485a8f13291e534c1e194b0a4a71d0431392529b3f367c8118b131ffa51246c68d9ca9ff1d0431686851d354e4630085db2721493679c80cb2499321639882ed190953f66d28ee4a7231cac1be9390a22b1d1439786970d0e350c6ec9114990b0bac7729387190a429aa7dc731023651847ef54f98e5616e42e385c30e763c247c98ed2a9ef15842fd54f59d221e0483654f39baa0b8c3a284f51bb142ce1e191eca1c3438485954f1a076340c6f954ef8e560df482b8ed3079a3762974d2e90e55363e06682d50279508e395930f870e156c9875421a2521caa974c37d25d2460a975c7410c623e4c97592a69ecb02e47b2541b9db206bc84e541985e633ca7fbccef242e52426cdccf70c6e1ad48355427819a0b5488e5025a8b63b4a7fac0e1190d42f685e8ff4a047408c8124d9d9b3a509aa12d4251b3534966928ff6a85350947fb4d2b9a5624f26c5cd2b1275505ea0b893a9e9b3d346c54d839b06362a809d013285136866d094189b3f367ca0d4d9b9b3650827fbcff7284136666cc94229b2b3654a114d879b0e363aa1dd43b0e5940ce2cb9032a1fb43f43a051efa3de1d12850d0a120cd4a860ca92a098cf319c3984c7f98fe1d126d2cda50e8145b63be916ca4bb191c92e53eda7da1caa70bce170e655336a66872aa9db168c39552e3a5c61d0aa30d4610e8151bea378732a1eb43d439653cf833a4f3a914d2291b69504ea0987409857302c6155393a7261d0a8e2d1890ca1453612f914ca4fb49f43a151f9a3f21d029d8ccf72761495e92b872c9eb7389c7ad4d6599ee35926cbc74309ca4d2a9ffc6290c9219ea9a5c7430ba64d2a892c94901ee251a9fdc73914e247cc9fd4c1182da030c02f82d702794b1e4da8937258d51f62cf8a710b2e3cdc1e9888f28f9507e2c6859719e1346e7c9873aa83b3c047434d1d9b1234947fb942113763ffc80a8d2b127625546ca9423136e402c7f68d1d283a390c7248d1b283e29a485a8a7d2022304489292e114c6248453c8937152a4ffc4a88a751b2e471452f54eb9d46415c2cb8f56a9d34a4432191f6a9cf18ac222846ea6ff033c0658e870e5218ac1be937ea7b718cc9ed54e589da13846ac4d6f889237f291bc743287e171c2ac8515246d4d562d19354a9af47b439753ed8b46415a816c743205a40c42118dc8a2e345c439850018c56471a8f6c72b1d46415c2cb8f089a2f499c7f1864b22f2033c39d8f9323c145c608d91711c0150ae67e9027240e22849378de1099232fc6f64d85a82e24eca128ff7284226ec6c48dff201240544aa8d95284626dc721873113d236147248d8f1a362484a0f893714d2254485a8d97285626d4810901b1a2e50a497d91d3236e33cc6878cf528aa47b48008d8319f233f444f93ed29ae4b12915ca7d245629c2a1bd3630e7151f69f78f12a42b18dc90a8fcaa0570d6c815523d99b648f2815c5970cea40ac1ac8fad241136166c2947d21b621e443d94371142227c036926f1a0e35ba654cde3198e32a483e54e389be148270bc4e51c2d538606780c308e5537e0658059223937663a283d31e1237846ec54dd8c62446c79d54db8b4652728aad03d027d4c7e98f9154a01f403ca0c53fd9a3a50726b3d02728f250c286ac03f02060b0c9614d63a3123cd40438102a8a329d4a285207a40e1ca29b1c55b26c5336666c8cf71962358c86a8d66a9b3167c9c652558e5e3b7c92a8cf2a29b017c8a64dad8e5e1cc46bf8f69023602dc06480831b5a5362a2cca6914fa40448cd8d7b14ca516453c8cf3152a44949fe4f079e0e3f7aa6cd38719e5535e68394d590f221eca1b83d519e1534e5808b030bbe4e3aa26c4f50a4132363188e849917179c2f28749191632328cfd053233d49be44f926f2899534602c80c71e1d533ea3c8f7699f3223c67c54cd87ae4122907c5e70bf952fea5f941ca1ab43543494f0b9e1633ba8a8c2d522a1340605b8123028940468088d01241e2a4aa48c73b153a5242a65c74307b60f4c7848e031dfa532666286009d071c442ff52c792a250f280bcd470e514c9668c8f6114f62a445459325202e506ca1392c699d3339c6748e82a95716dc2e08cf0a7cf466c68291369dff1b1433a8efea69f52b47be4fe99bc21b0c32a8efea3df1d0c36186551e8247bc9714d138e5e3cb4a0b893b284a3fdca1089bb1b1227046ff90091fda))) (q (q (ReplayFast.packedGroup 6 0x2240438d390e560164394837d27da046c04193871d1a429c5e18edb05aa33dc759805f1e023c7c2e18dc12052448c17587391eae0a6ca2d90549787015402f87310e5e046c09d8bc3190a306c60e8c2117de424467790e1180a46847574c858e5e32146798d8d185241aa9e6c72b0e5e415ca7590e10b3e448c7148739178e33cca4fc2a105aa424295fc731291e1cbc08d814119ee4afc3a086310e564ea69d48740a9673acc78f52bfa57e1cc4a47872f0236050416b8145183e3c043958ba38e621cbc08d937f1b1a50160ca9404a57f1cc4a47872f0236050416b8145183e3c04399872b032a4dfc6c6500188de40048f0548f9e02523c69c80590e521cac1be8ea3257e1d0431885a31746460a95fc7431e02523c02c87290e5637f469c837d1d460f6c1e98e0300aa017c95f93df272e44a48f6873921c2165c68594f399de53cc8fc8e9319ee52cc78f52bf8e863c04a4780590e521cac6fe8a2313d626b44978f2d282e1cc489390db111e1cac79b90271b0e248449b8957284a26ec4af8d95136e402c7f693fd1b123ffc80a916b12a250f44da900d1c92511453490b50e661d0c69c80590e520df475183db07a6380c02a805f16fa368c814873914e229f495f80cf293e3c7c67b8d7f13824f34045912927da47b445d8b0f28fa2dbc8fc8d0b243650529e6ccf71cae35343a28ed529ba48f479091f8a93f1cac1be949f27994afe3a1872b1a720164394837d1d460f6c1e98e0308de478ca4f8f1f27624384a10549f8d9647b2a47c72b291e1d043188f010e86168ca60548fa91e1caa665c74525323a4c91c8680a91f3c043988743291e332c84e8ed509ea496c6c78745293e0df47c987290e7647242ac85c70c9633dc16b8f1f1eda19fc94c9238a93f332c51089eb135a24bc79694170e86257ca1489bb0e6245ac4aa8d95136e402c7f693fd1b123ffc80a912721b6523c7808da909ca22eca4b8921126e2544a1e89b5201a3924a228a69216a427427a87451b1e496c76a949f1382408480d9435257e033c0a2813d024a0b5ca3b8db925221bd40c08677253236c481d85fea8ef0b5c67b8731024a368c7a987451e0240a439c94e928ee43842d19355217e4d1aa3bd02914e21ce45a882d7242e33dca3b8c7ca9d31d1414d82fd1e5233cc1939238a8ef2df43a1830716de2c3ca4e9459218131f6398874326aa3acca7c8f1ea6ab4a649aa52bf89ea1d148f191e108de3f3468884af0c6633cc39c90bf21c23b4a94cd2990e61332ea4781bd1e6a332c95f86371fb215647c9873aa57f332c1be8729291e4afc67b91c8a57f0df43948743037a3cd439880cb1c02051481e91df257e41eca2d83eb0a224be295fc7431f26527439d4ccba91e06f479a8f010e62332c31b92151fb2033c8148559028a04f439c873b02460b5414d92bf19e5332ea4781bd1e6a06cc7808731199638040a2813d024633dc16a82d718fa1ce4a3b90e10b46516ca7491e7217e3ff61718cf31b823b947fe4c7d9e0240a2a3bc731199604f416b82d519ee05140918125291e06cc7809400a6ab3a449aa9476a79b110c8fb94b2a3cf1cc43a1874523ce13d49aa93cd0e524d8463e80371f523a9c2b094fca9d306f478091e326ea34447498cf305c247ba665d48f037a3c0439880cf23c64dd47e686330e72332c9d89311a1c2344a665c0cd1995344e319873919ee4ec40a08bef0486049467790571da6342c6598f08999734443a181bd1e6a06cc398925b01f2477c67991ef1b6e0b847a4813523f1523e78087310e86523c0a2813d02460b546658637252240a47ec87390ab20a6c39d8cf3254e34446ef8d270e5200e47044ccb99961cc4a47813d05ae0b5467b8145024640f47008a231e021d0c95290e10b3e516c39c8d1306fa0fac3949311005645e42308d470cf5344ea2d859f0e72168c87087311a2642fc1718cf31dca0c9c6e090a49a2737542d18b6f0b2e3c04398912713d62df43a18da3135a1d14a0a91e71a2645e494893290cee16e47cf4d138e8a167c53887390b1a165c497947123da33c44af8d12a3cf1d0c8f38dfda2f237f4a7451e78e8a47bc8f352a58e6204f416b82d519ee051409181250e86468439d940106fa4a92a00c74323421cec398913d20ae3b4c97985610ab60f6c701860128021d1481d8d1b1e3e3db46628db120ee312c17082e30e5233cc01c8c35251d346ea639290a8034d548a2939107921ca46d280392801332e398948f027a0b540a281230e663c040d88f35199618dc7ec90290ab21ce439d829b19e64afe01f8e0899971cc4a47813d19ee1ccc0d88f35032e1d14a388ed5028a40f47008ccb21c2165c9e692be99971d0c66591a11a35332e398948f027a33dc399874303623cd40cb874528e205140b98ed51e0236ec8f7950323ca1ca401b8d811d4d523e780948f0c6e3a1aa47c0cf1e02523c16a80d50e5232341be909121c22d44665548f819e1ccc7808731291e43842d1859f28b6424439c8dd519ee04d416b91db292a0df40658728a92b438406787310e86478c688864323de42fc1718cf31dca2f0c8534cada8e232b48f651db8b3e1ce42cb90e11e021d0c0ca81971daa06c46ec8f35210e377422491db23c647dc1be87290056351c33d548f8e862d448d0873b1f26332e3a18b0f019e288c7968f01125e) (ReplayFast.packedGroup 6 0x18c43a0816d08da344c3985023a91e18c43a0816d08c618dc3a185590b8e17ec87085972582516c9d882d505ae4b5c6ea90231e3e14448ba940e98c3523c318874102da11b431b87430e66332c6308d3900be0154a1091ed0e564384a2d8d0b276233bca389376999704549334c618e661cc4a4786310e82318439d86330e724c648a6816d0e56340423686371a26438496093b105aa32b43a28197217e33cc1938cca9a2718c43a086371a2653263a1905725e60f3495585b929923c7a630d48f0c621d040b6872b0e6611b423186370e8615642e391a10bfe43842cb92c128b64ec416a82d71baa3c7c662940f204631848f650238e620654811548fa91e2e8c397816102ba1d0439587330c62168c24d93a928423a1ca5c4ba38e562e8c24d948f0e621d0c9f492910e82168c7b292eb0e753d962d1949ca523126c0b58781213a4a4469c80591f863efa948c4f50e8a126c74392911eca3a6487085a30b3e1ce4a099127007e38249168cf2a24f1cec2ac867a9d33126ca4e873b1f263a6495353e99746126ca47941b0c6e34c43188633213a1d0439c84f50f021d149f491270e62017c02a81311e0d449e3a1948f1a621cc431887410f023d9451089eb02c227044d6892f1e5a505c8b5895512be36544db8e431c92511489390db1746126c6d484e51176525c49089371e6e223c81394791c8250f44da8f771ef6407c80d901d202629947b8863314e250944dd8dff1fda4ff45348a7d1b1235b480a90b916fa2dbc6d1909d09ea3d4c86087450e7218dca0d924d21c241b4a099155245a45347fe5155893618dc31890e120da37548aa863314e229e468c8f610c563684668515586fa11841f5872920fa032c8aa4da195361cec2cb8a951a323d845488da1019e117409f903d20fa4ca41e990f927de4f445878f7299a32a6c39d91e319a2411c89b93d116a235ea926c6370c6218cc39c948f0e821e045d1849b1a62427427a874527d21d0c6d484e50e6249347c9803f229a531477280cf2096541409f524d8e86527439d53e9a7d21d025d1c92f1e5a505ca478731224e436c4f58b7d0e86368c4d68d890e66288c6a2816b02ba34c43a08b6d13821cac44786871ada168c79b90151a9e409c8b58f531b0e25548608921284a24dc4dd89511bfe36647f689b727fa390c724944514d242d45d1895f237653e4a1e8b0f0e762a748c886010bf626d47c98a710cea40847698b511692406c7848d7b286a47525d1d48f0e661d0c0b587410e56168c8dd92eb0e754afe91c8f3aa91f1cc43a1948f257e1d043188ba309361cac3a085a3284253025d1c7410e66379c8378197275a1cbc6a78744a57f4afc39553cd8c6e18c48484c1f8ab2171c78f8f6d253251b295fd48f0e624afc397811b1bce126ca028c1f1a72016402f91290e52168c1be94eb2799307e398948f257e1cbc6f3849b023638040a08c1f05ae2e8a95fd48f0e86345c95f849b249a34e402c805f00aa44a49ef872921c2168c2cb873906fa3a8c8f68d0b0b7253ca926d24d257e126ca4787431a2e1cc46b7837d070e1ca439c9243186e427479c84f51b1e47247c98dc10e8a53a439d82e10ab2171c91bd45b0bf530de6b7837d0e524724a4787311ade0df43949243257e1d0c68b8cf701963e4c61b92370e7535be95f849b291e1d0c68b87311ade33dc09e80cf1f9648547e693b121c2344a6b7d24d257e126ca4787431a2e1cc498787391ade04940918d8f28be04f406792151f9a424487082432801517e6c787311ade046c091903d257e523c926930f0e72126c3a18d17026a30dc27a9471294e47b43948f391b820a6ca2f92a4986f0b5c6c792bf291e4934398930f0e72126c3a18d170e8a53a4952945b05c230dc94c4d6fa57e523c9268731261e1ce424d87431a2e05140a080cf183e0b5c90a8fcd23c6344492d80cb19e61ca4a53874505c242fca2d823f29f236dc7ef54a78e8651c4a53524da57e126ca4787430e623b6484e8197036a1d1492691df0e520df46b794e72a064f1467b92e3222747dc88952bfa91e1d0c68b87310e6641bc0cb8ed50e8a4afc69c805922521ca4870859706fa3a8c8f683d30b7251c47cf908f276219d488d52bf8e661cc4a47906f032e1d1476a8743257e493439494a7194e327c2dc8f9f0cea423aa53c37d294d4afe95f903d0e661cc4a47906f032e1d1476a8de70e86345c88a837d1f261ca439d91c90ab2171c8d08cf71e3e17fc1f594a2a22b1d0c3988733291e41bc0cb8de71daa445468b91ef19ee04f406791f0a3df1cc40cb8745291e1d0c68b947123de47b4067924d1c0a52a28f8c46f23e247bc31b9310a57f1ccc398948f20de065c3a287431a2e050467b9471249a1ca41be94a7a3da529c1e18fad29f147be0cb91ef23c5523e3988f01291e1cbc08d92bf00b21ca43958bd10e8218c464693a9019e4cb25e8d2bf0e560164394837d00be34e4398948f0e5e046c7808bd1272e53aca0293cd9d2a0bb47729387279a429a5e8d2bf0e560164394837d1a721cc4a47872f02363c043a1873322ae06540418089010e028404f93ed270e3a348538bd117863b6c16a8c852312192c321864722321cec90c8d0f22460bac67a8d57253e110c5d08c2920b21d1c7868e910e72084c9b58be2990b1cc4a47872f0e864afc399819522ae)) (q (ReplayFast.packedGroup 6 0xd34a2c9492991327a43a185b90e56526c5388739125e223c6be94972866409c6c18937193e329c9f7948f0da22c3c5be8da3135a15649da85ff1f3e2dbc2ec8cc70bba1d147a98b5121821d2484d8c89233635ec2408fe7290953bea47874329de13842738520a9df1d0ca77872b1a2e1ccca7793790e5605ac8378f870142523c3a18cd326e21ca402c91c9028a49a46c793c9029616e42e194f91e12167c2fc9081233211240d08fa90e894dc63958f87013e05aca47874306fa4adc68585b92792050c09e8bb3029634e402f808728424fb4677810b21c24dc47104cd38e6653bc395816b20de3e1ca478743019e3a1c05c80cd01961ca41be92ab08f24eec95b8ca7193e16e497b91cb1b36334c17093131bbd4ade395837d256e0f348f652b78e560df485954ef8e6605ac3a194ef2312192c79a873b0142027c3958113007e3e4c95b86431bfa18cc31b863123c61ca439c80cf00b2073408281451aaa356c5d48bbb1756084c6d291dca9df1cac39990290e72044c08b94ef02d6523ca809293028604f43948bb31a72017c1be8ea307b60f4ca1091ed27da43842cb8d0b23f24f346778dd505c63efc6414f0f8826426aa80d48f0e864f2416a85b90b8e170c39d8f091f26466469c8ea2a333171c39d8f93007e170c2dc85cb1c4e1ce40b5814523be412c04f90b329f21ca48b28d5521c207340128bcf174e3d148cc8baaa9df1cac067873302d6523c3a18e870172033406586370e5232341be91e31a2233cc95593cd277641ac87082e129dd4aae0658729279216e42e190b2a4631a146ef9230a16742cc95552798e8a49e4a0a548fa91e1cc43a195010e5e046c787864b24ce332c39d8f010e6600fc06193d51b72382467b80ed0e5636a437a940524aa1d049d585a30cee17ea92ac72f02be0b5492a4f0f8e565404397948f1e1e1d049ef8d39272e11a43a18731291e54043978f691e1e4f7c3a085a31a72412402f815f02365014a68932d1dc637dc74a8bdb1eae3f7c2e194b2a9a3030ca4753df9e2e1cc2787cf69291e5404787849b1a72017c02a93df0e721cc439794d10e525014061911106fa0b549cb82a70e5e057c398811b28c253ec7728cef065a44cc92a4f0f8e5e3c5c3984f69a91e5404397815f0e62046c3a1873322ae379c0ca8f690e82168c7878d3900be020c8248e8d1d6636b49968ee31e3e3a542e18f569b5b1d042d187310e5e06547878d392092017c0af811b0276038c6d68e291dc61a1c7ab4f0f8e821cbc0af811b1e1e350c07194bc9ed31cc43978de70e66057c8ab819529a21ca408d8f691a72017c04193871b3a444416a8edf1c520df4a754d9d8e5e057c398811b019236727b4c72f0e621ccc0ca8de702be046c7b48f0f05aa0b5c6ce55018e56523c39887432a0243842d1859f0e821ce40b682a72502424416a8dd918c24624325926719961cec780909d007e030c27a93eb243131866ec849b1bb254042d18741291e05b4870859f0e720a9c84882d705aa4a043988c61213a3b5427a8745217e0b8c94c8dc106523c2a630d48f0e62540487085a30e8205b42cf873925020a9c84882d5018633dc08a8c610e764c6401f810b1b820b84a53874498c331842ac867a9bb31d0c398948f0e66332ca8085a30e8205b4870859f0e720a9c8488cf7250237542c6859728de3b540ca81971bb237747ae9195207a33c4763915b00b23f0c7515501aa02126c398948f0e865404780926722a233dc630873302d24c0483787291daa065c3a28d4f28760df4a58543b854e4ef439c837f227954068a8948f0e86540466586ed1b515406630948f0e8654040b4816d0ef242743a08ce5287640d43948059006e5274822873b039a50daa1dd085096a37ec6725501a91e454467b93012a021ca28a8d1510936523c630874328761b04a64864b19961cec84e84b51e2550ee8a8948f18c23a6c3988743018650ec6d4909d09ca13d43a294c90c96499c37a8db90e7603ec2fd8c1102da156c39c922d1b8242fc74e8ee528423b1ca82904aa9934544a1d909d09ea1cc476a8743291e318474d8c1129921cec33d855b0e7248b481185c32915408e3a18f1f20463db489a54c9a93a1d0aa1dd48f18c21d0c665943b0e7619ec2ad873926320df4a64543ba93a1d0a8a8c743291e318474d91a10e761ccca378115284200fca4780c302da1cc4763817102153186a47846b18c1522e2dc85c72915408e3a287431e3e408c7b69298a9171cec9c78f0929164c62811c7450e863c7c7b68db1207618027e9c55b1fa5540669a837d20ad34068d0873a98c318dca4787430c6211b43a0816d18c2340469c805f00aa50848f68ea30e56165ca80945a9a033184a4786310e8205b431987390c6e1cc43a18d012046462432592670cee332c39d80e901ca36a48a69151028a139437a8125287643842fd50238e62523c318874102da340463086330e7211b4811909d1daa13d43a280c3182247ec6c78cf7183e1cec98c803f1c1233cc85f90e1299353243954c1f8e86307c3a250238e62523c318874102da340463086330e7211b431b872b20461cec98c914d22ea06d468990e12582516c9d882d5195a1d1485f8cf3064e4a628bac72b291e18c43a0816d0c6e1cc43a191750b2e516c6ea811525b545d6a4786330e721cac811873b2632) (ReplayFast.packedGroup 6 0x1cec7c981b11e020b5c67b918916fa469ca4d873914e2510499352b3a1b635f4450889f00f64aca993c7450c8e190ca6390e11d2611c47dc8fd10cde17dc9938cf4a98f191c39591890e5e531c769905708e23ecc8e382592529510651189ad12be34944dd8dff125e505c4aa8d95136e390c80293fd1b12402480a90b911761cec01f8a9d05ae0b54447872b02c20bfc17682eb16de510486d9497124224dc4a8943d136a4084772805902760224a438105247a33cc5e68d7119f13b965119007288a22eca2090db292e248449b8da3282a2c3c4d68ee52212096467992c523a6359a8ffca6914ca29fc39791ff28a6524494e8f711d2a046c4f45225a44a1caa9c5c72f1a7204dc9c59054a90f521c39d4cafa5161cbc74a81451eae040406590550e52312c1e18d09195e33bc2b0915ca47b288c4d6895f117648f4a1e89b52042401ca228b0f1b46505439d803f153a24bc7728055027633bc8db9491286250d4a3c901b25c238244f44ee5807e288c6d19109209649e4772943513d2406a91ec92f12a2390489292e128f140b678086c70e8a0b9481491f90e71489639994ef0e5e05843a1922525be41bc9bc902d23921ca41be923d0b7252846f78e0318964bcc9f690e10be63f546ea93cea9433a8ca508ed2a47b53bc397816123921ca41be9107033a1d147c3948f0e86472c9c890e10b46167c2cb90911faa4ec439c82a1053637540a48f2122ce33cc9e792f7028248f488d85e72276021c044902b222e30e2816c73329de1cbc9128de70e864b7c0b0906f26f206743a291bd111e0284587819b177e3e1c4f48a23138624bca478b7d1b4626b467b93c905aa0b5c81694711c4e171c2e191bf12be22ec39d8a9d29aa436c813803f1f26525c6c18d8b126e50a44ab89bb1b2a37fc4db8fed1c864ff472494452426168c2cf858d1bba2dbc39c8dd5282a516c14d8c3925c233cc5d280b9023a312c73c94eb1ccd30e639d8c39057e041a909ced325e6484c6785225a9de1cbc0b0948f1e02257c91291c90e520df47e48d3928424fb487090911eaa4f347948745223652b27e4c7331e0253bc397816123921ca41be94e7220e2c3c4478b511446270c4978b7d0e86368c4d68d8f028204f490f921d0236033c7438d2513d23f2431b93cd13762dbc83590e11bfe0b94175905725e646846af8fed22e633cc1e693ef0e762a7445d93fd1a223612912c733244a06c478094ef0e5e0584a47874327920b5416b85c70e763e4c7008d3900b204dca1094eb0e5217e47148e951e86400417284431d521d12700c74329de1cbc0b08f010e6648940d8948f27920b5416b85c70e763e4c95b803f0b96389c04f90290e72044c08b9109028a412c08f8e010e5245946aa81cd004a2e9c5d58747057e084c679904d1e8a301c9564e019e021ccc8148a71144653bc4e189ad12be24bc3a1948f2792172c45d9225111e16e42e194d51afa525c6c59429137637fc16b91bf204e360c49b89571b2a26dc721900527fa1cbc0b081b105aa171c39d8f93256e38044f48e49288a29a453e8145023e00fc713904b22123624804901521722a7467b8b0f0e722d445be8da329ce48744a8943d136a408480d9435204a110c8ab82e5235647947a990c116de18c42d190570d824d3c65f8c4aa3cb110c81487390e5e47947d48e6b1a2217e479d8f2919e63df4a3093f519de300c6178c0906ad455e3a292791cd63cec5b750259e02368c7e4846f20022dbc31b927905ca4fd481252b78b861cbc065813526fe1ca471494eb1eae0f0c7d68ed2a44b3c0439990290e7253bc39781611a9a48943a292b722ae47240a18729029247e46468f3b0caa47928abc743291e53bc39787331e0240a40b08d4d22ae48943a292b7233e138c45d8a23138626b46c489e91ada40548de903112be29c44978b7d1b4633dc9e482d505ae51c471385c70b86477c782873b153a53548df8d390e523e4c86d8ea3111e539ca4b92132856487490f8d8b1242380ca3c8d2512aa24dc9038e4113763654998943d1bfe26dc4da8fed1c8640849fe8e49203642e4a22943514d229946bb8a7d14f229d48088a951522430c8078fef289234ec7ba8b15217a50545b785a320ad4adea77872f0e860584a478e8701961ca41be92b7279a4eec8708e730ce644f295bd3c90276477a68bcd39026e53ac74a502f8e5e1d141728e7f02c244240a2904b205e4afc6018f2928c1467e3998161291e1d0c6a690311b963bf409e81431b76017c8cf502fa05e4f5aa77d4ef093653bc78087430e56345c39994ef1e024de439580a102d641bca478743256e1ca402c91c90196363c9e494f90b3e46645e98f38a56f1ccca778f0126f21cac0b5906f1f0e523c3a1837d256e4dc49558ca7193e342c2dc927d019e02e406680cb239622ec4af949b23c21ce4a1981411f5e34e411f8ea327da3f5425b82e325ed50cea77873302d63c0439587430b721144a4d8a710e72126424f8a23135a24bc7969417285226ec4478f371afa525ca1990271b0624dc4ab8d95136e402ca3c8e41287a26d4806900527fa36248049015193e329c9f7948f0da241bc7c38b7d02ee40f40a589e9138239248109445203629a4a1a90b514ca29fc64494930b4648c43008ed3198e3d3c240909aa9272a7439d8b51161e368c5b791f924f2))))) (q (q (q (ReplayFast.packedGroup 6 0x168c894873329ba41a40ae89c1135a523c91287410e8618c49d486850b461cbc9299443125e3cb44478f371afa1a1c842869d24de409c6c38921126e25444af943d136a408427188bb28f21ecc5118f591aa21d140cb89e9282e25546cc89b71c863924a228b7d16da368c7a990c11f0e50945a891671af62d245a391370cca198c251844924ee4c7c1ec83d70e9211f4787542593d227044d694431eee3dec80e8f71203650d468c8f6114ca29ec3978f2d282e2554a1289bb1bfe3fb49fe8a6914fe36246b69015216a4f42a6ed2250e821d0c31893a90b4642143998f01231e1cec9538f9329ba1d14768872f02ba06746a64ed1896e3b4aa2bd2f328ad53be9f892b529dd4f469e88ed104be2c3ca409454a7a31cec54d93d121f2411ca77cddf263d4896a478743244a138424d90af291e53bc39792251ce239d40b091c90e521cac1be930f0e7247e46b992d5272d39c624d874305ca1d14270927e9ceb39d491294ef09361cbc0b0948f0e860b54738948d1e6a3f8c0da81350e564dfc643548da91e53bc39792251cea39c43a184e119ee523439d803f05ae0b5424d81611b964cf49e490311c4e172c3958f93261e4adc39c8d170e5e40c4363902e9ce31d0c2708cf7291a1cec01f82d51baa4b3c17287451ce21b1c6e58ef52312191c7f18e270b96170c9fc8e6b0276412c97b8189095643ea73ad22529de126c3a1948f09c21cbc73a90af02c2472439491070e86523c27081bd1b7640b477e91df1a721cac1be852128424e5c87092d0a05b40a439c81610d8e40b43a293691e760b9439d922d27ad373e8fc906b1b9e1ce273ad22529de126c3a1948f09c233dca46873b1cea42bc6ddc1bd1e6939d601f8743291e13846e5933d27921b1c857872f0e8a0b942e58e2705ae05840d981bd1cfe39d46dd813717694896a77872f02c2523c3a18733244a462439591a717be379c96f906f1f0e06743a28d751ac61ca41be864b0c8e3f8c39d80cf019a4fe401f8db32722170c37a93cf24ba49b49dd8fad1bc211d477d86750bf94e46395816129361ce48a6939123f12f7e8d3873329de1cbc0b08743244a3cd43959189291e3c0432581b10e762f7c2e186f50dce47247c987290c86191c9078fc923f241ac7ea87390c6e43842ad8fd70bfa410c33e903d023632e466f8e0319ea4bbc2219099190241627e4c95f234e3f24395520f82c24724394872b0e763e4c01f910705ca1d149078739245a4532907c72b0b3e18cc2ad85fd241e19f489d8de119561c6c82a92ef18da13727ebc72b0e5e05047eb93371d292f7e3a192250c961cec8d394ef0e5e05843959189220e00fca4d895f0e7248b48a691f91f93168c8948fc8a29b1cec8a6816105da0bac6798bdf23ba4a3c8d68cee97bf2f7c08f8faea34f1ccca77872f02c21d0c9129189291e0b5416b91a71bce4b7c8378f872566389c2e585c70dea1cec01f86471fc64fe46d9813b212e414c82553cf8b8606747c393cf25ee318c2f98fb0a5671ccca77872f02c2469c837819d0e8a46f46f389e90e86489444782d725660b5467b8b0f0e56462451189c3125e2df46d189ad232e257c6ba88bb0e52525c6c59429137637fc7f693fd1ac6192c32186470e762a748fa921d1b0a50545b793918b464e426b1d1090172358a8d3d4ef0e5e1ccc0b08743244a3cd444782d725660b54587872b013e02848c48a23138624bca478b7d1b4626b46c48f010226192c0d8873b16a200fc7c986430c8e257c8fa921d1a4a505c4dd89551bfe365480489b7202a390c80293fd234e0b949f394c71c4e172c2e188bb28ce46fca409497204e2484a3c89371c823ddca1e8f7b136a40748109019200e50d4a228a69216a47fc6bd938b1b22412c8d8928b1ea643045b78631238d4e2e16b82d50e561cbc0b0813702764e2c64381050b3e516c5e387390536521c67951b18e864894a6386e70dea170c2dc85cb1c4e53bc39791a705ca1ccc323864302c23cd4395864b0e763e4c01f81b105ae0b548c4948f2096414c8d88f010e561cbc61e8caf21c23a4aa63d4ef0e5e469c17282d50e86489439986470c86058479a872b0c961cec7c9803f03623c048c4949b0e72531c91b929f0e5e0b9416b82d502c2364461e811f238f1cbc17284711f723f448e3856119ea38fc6878cf318762fcc94752378c6e19dc91b529f80b204dc09d80890e52321c94f8105290e2f1c23a91d119e5531ea7787330e86489479a81b1234e0b5416b8f010c96531a61ed29f028a033c23a54c78e5e0584395949b0e720b9432386430e763e4c01f9189298e43842d190bf1d263a1c2388fb9020a4a7c8e38561023a047c71f8cf3188230f49478bf306ad469e51194ef138626b416a8743244a1ccc323921d12be34944dd8dff125e190c8fa941712aa36544db8e43200a4ff46c49009202a1cbc0b08f350e56192c39d8f93007e06c40898f01111e0b5c9598cf7161e027c050948f16fa368c3a291bd234e389c2e585b90b8622eca6a91bf292e409c4909479126e39047bb943d1ef626d480e90212032401ca1a944514d242d4a4891ff282a2dbc31885a321ee4a0aa48ca6914ca29fc16b82ff05da2dbca0a949128a633bc7b88f8313d1469e3a291bd291e1d0c36394ef13860b5491287330c8e487432191f50e5e058479a872b0c96) (q (ReplayFast.packedGroup 6 0x3fae5f786371d092fe662a811f05d633bc121831298ab08fc62a4f6782ba3d9a911d2230e652fce5f98bf926653dae7b58feaa2534f8c318872b0b4644a48a58fdd1e6a3c04a47873b0ab24ed48dd9121227a16dc2e08e1906fa0e1c22f918905821ca439c8f432392537c0658037005635549be872f027e41145dd90851a9e3c2481e92c303a237543a2908120760b2c89f548fa91e1ccc9128f351e0218c439593e30b463f748a591291fc23d1c7c9803f058a4b9c06780cb019a415c769913d1d821ca41e38ebb0cf2412c39c81cf1bde4df40ae8bd90e5d37be1a381870e6237147c881411f0e37bc81e8c4b1b7a1054882909b20e236ca5eccfe11f26033c5ec4f35a91e1ccc39592250b4618c479a92a702d606dc0ae90850e5e4ba439492eb0e76156433d91891ae94a9e318872b27c6168c8948e871fb53cd6a478733244a18c439593e30b4644a479a873b254e447c0b5815d210a1cbc25b8f931da5447e3188e871fb5523e318872b27c6168c7ee914b0936523c88f873b24ae06ec857909d1b56372c398831921e21d14397816127524214882871523123cea88fd11f26c9495ea479225093618c439593e30b463f748a5912924ae1ca47508e1702d60574975872e9c2f0b1470b929aa4af126c6b980cf24ae4b9c7f081b91c2d523e24d86310e564f8c2d191291d0e3f6a6e5ceb5068d3cd62ac8f350cf548969128dcb02d21cac2d180c3225204f26e5c7331b96523c27a849b2139523e9f1872b0b46372ca4792251d16498c39d87310e8a0c64a4e8e0ea4c7498c162939b21e20d1a912c72b27c6168c3188fdca91f523c912872b1b9637ec394930102d21ccc24d8daa9bf7168c9da85b70b823c246fd548f8e56168c9f186311fb948966e593e30e764894a474ff794e229a453e901114ca485c7fb548f8e66139c84e8f0124c5489608a92629b97030c397815f0e56168c6e591290279372e9f1872b0b4618c47ee54198e8a506491c54a19d624afa6fdc72b1bf652829f1d3e31b964894a47872b0b461cac0b493010e5247ec69c837d20ad523e3a1948f19961384912933b1b964f8c912872b0b4650848fd533b82be4cec3974d199a323d826e5cdcb19ee4cac3954dcb9b9652643a1948f199613846d492250e86499c912816d0e86523c66584e12792071c76c8520a93348943a1948f1996138478081151b514f8e912874127c65264912874324ce48943a0816d0e86523c66584e11e02045489c906b259e356289cc743291e332c27091390e561d0ca478ccb0e823c04a4c9225022a53943a282d5018636e4608816d09c24cec6ac909f0e5e3b64a2d91df00aa04dc7868c8719de3b7c6f483251b69477e3a292251822030c0b68743291e332c27091df028a3bd4300811f1eda40ec9995499a932523c665849b1b55372e24d8ccaa93348943a0816d29321cac9e4930123f650243948d3906fa415a9e4c72b199606d49128c11022a030c3a1948f09c24ad40b68cf72792372c99e943f1c4e172c2e186c70e761d1401f8103057e4c641be948321660bf48b653198e8a3044061816d0e524c6402c8ec30e7205145dc859f0ab643542fe82e1207636c2a41c72b036a0df4859872f05ca520ca2d93f51ef942ce859872aa933489408a80c30e86523c66584e1256a1d040b681c7293234e402c87290e560df48f6872f25ba40c49c98dcb1dfa4f3c39d8f15053a4352761c0591d85332e91287430e66332c3998d35275a1cac912816928de44a48fd546fa8de1cac67b932a9fef4fec7fb546f8e6634d49d6872b244a05a4a37912923f551be912873328de030ca478d3523964eb4395874327920c142dc85c70e7600fca4592892425472e3a185c30d0e472aa45c7430b8634d49d6872b244a1cbca4592f90e723c049b14d35a44a1ccc3a18ccb0e6634d43978741244a51bc08a80c30e5605a4a4787432502171c39d803f1bba3c540a4906b05460a749614ddd8e86523c91287330e5634d4397874128de4a042e3873b007e170c6088115018605a40819483057e3774153829d05fa47f439c90d524ca167c7338d3900b23d5c394837d20a937763a1948f244a1ccc3958d350e5e1d04a3792810b8e1cec01f80c3033a33dc2e185b920623e1c0b492892426516c6ea8ddca5031d040b493c928123c542fd8149277a41aa9e7c72b20d637541be93ce9a6b1ccc912874319961d04399872b244a05a4a47874328de3e1c69a90e10b3e502439c93c925023eb46ea81511f3134d63a092250e561d0c69a85c70e7616e42e18f091e2534d6399872b244a05a4a4791cb279234d4980905706fa1ca297cc733244a05a48378f870e561d0c2e18f09291e3c4c7d6945b094a4be2a6ec37f20ad489639592250e8253743a1948f09c2168ca10932b093618c467b85211d0e139c93a54dda44a1d043188733291e1d0ca6e93ad2376508439590851d361cec3438f931da64bcc89e8cbf0abe154c7018cf12492180436885dd0e8a378ca6094ef1eb21cbaa77c73302ba06748374f598e563e4c769803f0e8218c474d8cf7210a508467284b725d612b41ec94e109321d2409f810b0906060c84d54c19e0206dca6054dd8e663cd439592250e821d0c2d194dd2252477aa6ed2250e821d0c31893a90d0e1a14399948f29ba41a47ac815d1f0e1cbca7792250e82) (ReplayFast.packedGroup 6 0xac39687430b9613946a392f11d9217fc1f685a30b2e516c81f90911baa0b9467b8ca922f241ea8fbc37d0e520e1c39c802b0e5a1d0c2e584e50c6e47dc23093b11d26351c7798dd505ca4bc476485ff22c6165ca0653798e5a4b5c7e28f8ea73f4624325939e9c6b38d43a24c178936305c06793790e52444c6828fd10c661ce431891290e5a126c756874309ca4d84a2684e70e8a1cc49ee8cf71b2e1cec01d8e0929960b545e254cb8e86139439585a720ae4bc476983c90cee532a9eec72b27c24f72756c72b1c4a0b4c69c93dda79a169c82b51138936305c894872d0e564de439480cf222647dc6868cd727ba1d0c71282d31efe34e4030814320ae3efc2d3852109be1cc409191ed1a1633bc6668cf305d231547568fd4999b1d0c15e831f1cb9315614d8c54a7bb126c894872d0e5613949b08fbf1f8a172c96b5379a9ce110c8894c178936478a964c03b25921ca28e4d3e1211932f62768520a0e71ce42ad9072a9874054a614cb5996a32f482a4d539db213d4276917d0e5d4d061629340a1130df40158728a96f0b14a5b50c39bbe4bb2a1cc4e72781407e447872b2042407c4e18f7b1e6e50e47bb5331a6623464861540b85d6502aa02c72f280a4222880c633220137467b690f11de54b0664a8fc0a5771cac2cf92baa99f408480f89c31ef63cb4a67512f8e5e44bc1f04bc5a17e33ca703c1cb1c0d458687091a0a93b4384a4e4f418c863d043619160a0fb116c83e53218c660e1c7dc506d86320d1a839d0730e7151b625a9048a55f4abc8894e13a12230947ea51358e560f4c1e18ea2a7c718c47ee54c3a7fa530aa10c1810211368e7b692bea4f349e46d15415a82a368a7a9cf531b4535e66bc8da29b3f12dc7694d55992e3f026b9c0cf0186032c6b98728a897512c8a750c39522430a695c9211a552eee5dd8d54a187430c6cf5129a2521d04a10937d27c552be87094f6a7c74f8c8948741284205ac399872b295e506c0b0872f213a43c489a84f50e8a36a4169917f1c26462416282c1057a1cec679855905c251b2709c7450e820d1c832826304b6098437c873b19de384c5f582e30e7241b46da82a10c6e4c82a10d42127c644a43a082d3178a4b047808dd11aa630948e487311f1a4fe46798c17093640dc04393789aa74f8c894874105a62f1439591f91faa1ce48708d52a3934b047808bc528424f8c894874105a630948e482c1057a33cc24d80b927ba4de28e4cdd51ba24f8c894874105a647243948bc50e560df402a805f1a7238646668dd127c644a43a082d31c320d1c96091c90e522f14395837d00aa34e4a108d0b26b60c5c3a28ec529ae30947808cf31836126c7c8814302124de47c38bbf029238826e8d2c11e022f1489487410112126c9bc52c1a7c644a43a082d323921ca45e2872b06fa015402f8d39284218dc9608dd11d6a4f6c6128c190e623e349fc8cf30542519482b53dba7c644a43a082d3178a1cac8fc8fd50e7243846a94c19a84230946ea93e322521d0416992c123921ca45e2805f00aa1cac6e8837d1a72386460c8ccd99de0bb41718ccd0b2e415a60cd3e322521d0416992c1284247243948bc500be01543958dd11c320d1c1be8d391a164d6c6028c1929af441ca6b4c1999e60a8460c873927b61cec01f8eae9ba318dc3a0826304b6374439d8cef1faa0b8c7f59103225a1d125e2d3e322521d0416991c90e525084960813d02822f146c780cf20a23c047cc81250e560df49ba93f919e60a6c7e98738a7f30af418f8346a6eb18dc3a0825b04c237446778fd505d233cc6e09375057a02340834f99a0a23c049f191290e820b4c0a0903d1b1e472439494210c6e1cc47cc93f921c21e1c39c83830e56443439d82c525ce3d1c1a38dc50ab6126c820873320de14a47c3949b0df643ea9fcc7311f32414478093e322521d04169813d019e363c5e2814123921ca4a108fd51baa309467982bd26b60d1c70c831518821d149fc81070e7634b4395837d209e4d5c3978ccd2422165c82e504fa7c644a43a082d323921ca41be8d8f178a50847ea8c2519e60af470c8347062a1d147628dd5027a033c683904f199a14c48a6905b0a264bda7ccd1290e82363c9f182d3178a050409e91c90e52508431b8e2704c6096c130873b1ba23f543958c2526ae0df4679872f1a22538422984491bbe14bc7cc8cef1a063a2c2cb858d19e215647238cc09f331cbc6ea87411a120b8c3a284ff1f32320c2cb8e8a9ba343843c38dd0a6af047c9ab5051a7c644a43a082d3027a508431b8e870e5545369f191290e820b4c0a0811f0e664724394837d1b1e2f1409e94211faa0bb4612814919e641bc15e935b01fe0d1c70c8cef209e45342cf8fab0e714536a108c2519e64f8c894874105a60d1c61f8e190c6e468439d914d20a215848da504b870e18cc2375421a7c644a43a082d321224384a10904aa6b70af49ad504ba7c644a43a082d323921ca484890e11d1641ac8258f01093641bc399872b06fa44f42ac86750e763e9c972504ba7c644a43a082d3027a05048e4872921222fbc395837d21c24f8c74591290e820b4c7438d5f0c661ce4121913d0ab21cec01f82c520960d1c5dc8e30a5834f8c894874105a64b0407382a7027a1ce4395859f1aa54b069f191290e820b4c960942127c644a43a082d323f5))) (q (q (ReplayFast.packedGroup 6 0x4f6c398927b0e66065c396816b1cae0b8c8538bbd17ba44848378f010f5647e411f9461053633dc7498db726361ca4693872a97bb2f745ea927b0e661cb40b5906f022e3a5439580a317e253640528fd50e72431467b931b18a536de3a087311a22363c67b82d505a636dc7da4d8f8e8242447c6920a9a4f0df469392aea25b34b48c2905ea68f1cec162912a9b3f367c23850778e8a3f943a290a320ee0b849a3531b81964f6c398931b2466458a98dd27b0e661d040b593db0e62065408d946524664ae46e0931b1b914d46394852d26a148ce9198740a8cb0b540668eda9feb1cbc1758ff49e3b015c78e51818832105a9b6c143207a05c49b69181021530668a18fc0a7b7138c81a4da99b521cca78fccf727420b4c78f4e218e5a1cac2d18d5ea9af1ccc0ce815d20dd3b163438d28a89703bca254c9d993e3274395930520ad4d6e26f90349bcb415c6f28ed29ca33dc4728922113d53bd677a8706a38347044504bc59c4e4c2c70c511382c230ca6cbd3bf240f34b40814e7da112351a9d0d3a10e8137263a18dc90f563c7aa29c8a1230a227a998c731023641d2a35c5bf28d551ee6be9497124224dc4a88e4122d651e4a3d8730a8a3299c52f8a7d28a1364e53d8a792702297a68fce272616172468f8edca6f317149bc4c658e5a42342e28e0aa19b31cc66484cb2199475686d94971b1650a44dd8dff204e360c49b89571b2a26dc721900527fa3924a22922b28f23904a1e89b5204250bca1a8a6514f22a548078d892012405485c9011161e466c90e8d7b1eee47547bd8cf1203a31947b88d9326614f662ac93d89adb27ac4af873122d622e46be94971b1625546ca89b71c863924a228921126e2544a1e89b52042406ca1a8a65237a34944dd8dff1fda4ff47f88d6d202a29a485a922b161e1cb4a3f9453248a3bc4a1685db1cfa51e49038cfca5f722e46be94970e5a228482f9027073a360c39d8a9d126e474c4a892fb287a50d44da8d96a6f3164c778517b84ae0d1a978d12925e21cb29b2c743063a0af4832530ba2524c2a9a0d0c926870e749a151218e66045483750d984ba33ba705c72d19e216ec7664f519ea21d0266ed03d028539367268c66a4f744a4272872ca85b1cc44f5916b28594ce667b833326712fce70c92e726df4dbc39d533f8ab24cfa619c74118661d1424d872b22521cb45f9927b1d0e337470590ab0e863bb409f8d391d721ce486c8d5f210a1ca438b871520f2448439d803b0c0217f471385611d0143663a085a30e553376395874118661d1493d815d0e5e168c6a8527b8c621d02619cc3322521cb493d84df0e621d045f9849b0c621d0c18c8eb520c951b6a3690849927324c66e90d89d130b147449340a4f730cc3a1874117e649ec39883191ba641943c5918926ca1cea93dc49b287249ec70d530587824c12a6dd1b30e5138b624d8e2d192e3cea9b3c38726cd515e84294571da530ce894872d18661cbc0ae84e51b5130ce894872d0e821cac2d18c3327ee1394a6d873b1b521cac894872d0b96139496487411ae6168c0dc81af1a62040c95e9085058a0b0c77e849b287237547b6917f257d30ce39587410d0e4caa6e9cdd30e852fce67b932b0e5550e6894872d09be50e2917d22f0e6151fe6be94971b1625546ca89b71c863924a228921126e2544a1e89b52042406ca1a8a651a4a26ec6ff8fed27fa36247ff901514d242d4915901127f6514c983947ea8435084832540789da1482722d2ff027937a60b593e0a383470444f4f298c6e3ca464b867a9b53126c6d450bb8ebe050281ad1290e5930c6a4e8eed028d492e80d942f13d651eca3c53899b823cba9a2c72d0ba64d12615c0cf1a720512741c73b0ba6418277accc920c55276169874322521cb4272949d09361482a4ec2d30e8644a439684e5293a172c96b549d85a61d0c32386432312503476c851319ee527439d91290e5a139416a87810b963bd47b68e831856139c8fb8731254634fc9c480c30e5234b47dd924b1b8648fc1e88d0f1862503c67a80eb0cee110c81a90ba98575034741874505a61d0c894872d09ca172c77a8f6d23123b6467b949d0e760b5c16a87810e5e0b9473f8db518561cc42658e7b20c61ca46968f5f1bd23914a038bf3023e33bc81d8ea50bfd30ae39784cf02363d248bf8c2b18cd3a0e169874322521cb427285cb1dea3db4a068ed90a260b543c084f51dda13b474187110e5e1cc47a485610cee156c9868dc1281643846438c330e553a0e16987430b963a0c77a540d89360b4c3a191290e5a13946d44ca58236319a7afc03b1ebd4526396839d229132863968ca1194a0f047664d97a99e406aa4ec74322521cb4272934a9c1744a4705872ca45729a49155407a80e1cba8fbc74522521cac24d87430e5a139429084f309e2172c60b837d070e0e141bc87290e7200ac8fb85a7293a451c39d8749195240fe39684e51ff6313c81f4ca98e5234e40659164a3ef305c1c3873906fa1ca41bc838509361d0c39684e50a42139c39884f309e2172c8fb8ca905360a846cb8cf7281a11dc8bc917b26f219eaa06c72d0b96033c8b1917b0e921cb42e584e51f8a47246278ffaa2c74624325873b1c23370401d81049b2f126c3a184e50a42139c39885cb1b2e41ec39d918922f200ec708847699530df439483870e72) (ReplayFast.packedGroup 6 0x3acc9178dc8a757168c39553f78e5a4b2c3a2863124e31a5c39585a324e24fda965cb0f24f6288c9ed89eb12be1cc48b58d251fe21cb44d689bb1ffe40543d588b90e664b2c3a08b6d275605a40ae892f0e56223c39789c10b463cdc7968dff1abe1804a3d94171fda1ca4a1e895527fa032c4da8d95204226dc80d8e43286a3924a22922b14d2299485a8d93152a53fc780918f0e762a746988d4529b24f0c01d900f231a42146cf8cf70de61a1c39c8f5328a642249b38f1d16fa43048138ca9205251e49c794d31fee50b46618a871ee553fe93d8a2327b627ac4af873122d6349439689ad13761ccc9d5815d138237fc7f693fd1fe23ffc80a8169125e1cbc796941712aa36544db8e431c92511453490b51172223c3958f3728f650f44da9021203650d496587410b46357c39487ab29fe18045b68b0f1a8a1bcc3438b7d27ee3d4c8608d3129b246848c6873914e21cec54e9453007648ec5a8924705864754a6994589c43191c6e453aba7b61cc493d8733032e4b2c3a0872d0f5641bc7808631275638847c68db10e564cac2d18e870dda180484281430d021c746ea81251fca40ec8514db19c424f6c398927b0e66065c96587410c6241bc7809029027a3a1c3954e21a59633dc995872aa7574b2c9d58cf726561caa9d5d27b0e664b2c3a093db0e62065c837918f0e760b0c0668631027a050c6bf81250e5e40a49d58e2119dd4eae69c87411a161cac9d585a30d0e4e3a710d2cb0e824f6c398927b0e66065c39687ab0e5638842d187291aa218048428f5f04da37540c08db0a05301847108728a5974f6c398927b0e66065c0b5906f25961ce48148c0b181a0b54916873b231e45846c75029a5961ce481493db0e6249ec39981970e5a05ac890906f1e021eac3958bd71b6e4b64677824305ae3e349208dc119e634441938ee0a4830b8414d9240a5b31cc409292d8a483090c92052d99abe1ca406592d8a4b71cc46e08cf30246496c7c690a717d22eba6dbc7310b4e168c85f8db71b823b841938cf31b1e048c92d82d7175e429a770c7311dc23d24677811b05ae1cbc9e68d271d0e1ca497f813c97af1cac965873927b61cc493d8733032e1cb40b58d0b065245fc5eb8d8106fa1ca4a6d86370c62118491485a728b60fac85f8dd505ca3932914c72d27b61cc493d8733032e05ac3958d0b17ae36041be872929b618dc06592cb0e724224194917f0f5618042fd91a10ac21cec01d81cd1c1238546798c2d05c248a2654c3ed195234026c0c72b23da36042c6930497af1cc41948bd70e5e046c17293a4a9b74f6c398872d0f5649ec399819702d641bc78092cb1a160ca48bf93d90e76536c3958739019600eca578e09180233cc74682e10536046c09b945b0e5e4a1c6c054db8e561ce47e294db06fa42243948e87007607347048cf305c20a6ca2d860129ee518c91454afa7b61cc493d8733032e1cb40b5906f1e024f6439d92cb0e72073401d83290e561eaca57918901fa3f648e190a4a9b747b49f6872f05ca47e2a57c73b1ebe00ec7d1912b1b8217eca5785a3217d4b2e39694d90e5540a693d87330e5a05ac171902905aa4b2c39c94d90e554b2e11f82a1062540a639693db0e6249ec399819702d641bc78087ab20524b2ca6d8739047e42fc6e08f1f0e5e046c72b925b18cd3c7e9ed873124f61ccc0cb872d02d641bc78082e322421eac81494db0e7208fc74993d90e764b2c85f8db71b8247e41698cf71e3e1c2c6e491891ebe1ca4693872aa9b74914319855b0e3a19f278fd2cb20520b8c9ed873124f61ccc0cb872d02d644848378f010f5647e411f90bf1d2637046db93d90e763c7c8c48f5f0e52349c3954f1f8d021c3c78f52cba0524f6c398927b0e66065c396816b224241bc78087ab231e18c48c8873b0e724b2c08d81230e5e1a5ca6d8c551b8233cc68882bf1ebe1ca4693872aa9b718c4a6d52cba4f61ccc39693db0e62065c0b587ab23221ce4837863120520b8c78092cb0d2e4bd4a6dccf70d82168c39552f58e623e3462a8c66a0530b8c9ed873124f61ccc0cb872d02d641bc78087ab20521ce411f8e9327b21cec97a94db24024b2e3978e950e5601b42d192cb20914806a6d93db0e6249ec399819702d641bc78091212402304c05c917f1f1a4ae47598cf71b9246cc8b18728a4034f6c398927b0e66065c0b5912129b60b8c39c823f1d2641bc780920118cd536e171927b0e6605ac9ed8731032e448439c823f1d2641bc780811b02461cbca6d920198aa0a6c0f08cf705a648046d191b322f21ca401584709b47368c6e454dba7b61cc408d872f024649ec39981971b8233cc19382bf257e3d7ca6d52f5a7b61cc493d8733032e1cb40b5906f1e020b8c89087ab20521ce411f8e9327b21cec8fc90bf1b6e4bd409a811b02461cbc6798e090e5600ec6938728a5eb49ec399872d02d64f6c39887ab032e41bc78090290e7208fc85f8c6724b64bd4a30872ea0530b8c92286330ab640a4136867d0c8e428c72a9076a8c31cb49ed873124f61ccc0cb816b22420b8c8378f010f561ce48fc823f19ee0b4c09d8e93217e37046db8f491d6637248b187291a4e1caa97ac2e327b61cc493d8733032e1cb40b587ab1cae03b46e092f50e720a6ca3052f5a71a491497a826d23d2428a72bc72d1cae1ce4a6c872a9caf)) (q (ReplayFast.packedGroup 6 0x4b2c3a287ab1172223c7cf8d7d16de525c4908d2b12aa36544db8e431c92511493c9435203640844da943d12a224e4a3c9027260e470411f8597241a51c2927d27b26124f6c6f38730a8e33724a38924f1b020df484490169fd30df48f05135a4f64c249ed87311bce1cbaa67d11119ee4cac3954eff8e821a5c9d05111a2223d0c39d8b7d1dfd4b1e6c192c7299d3ba62a98ee8a4f31ce45389278a4e718c42d186971bae49cc1fc4effa5961d1439693db0e6249ec399872b1dfe168c6af8f9f0e521cbc0658d7e9dff1cb439594d9111e24bc9658745237a2c3c4d687ab11724f6c398916b13d6257c93d8a230e661d045b7816b282a3bfc39789c1226a3cb479b813d28fe032c6838fe89dff1cac396927b0e661d040b58fc527b61cc47c694d90e7248b498487ab032a046c6bf80cf01961ca41be8eff0e560df439687311abe47842c685971fea33cc928912d270d3bfe75184b923c144d6396872b29b2223c49792cb0e8a46f458789ad0f5622e49ed873122d627ac4af927b14461cbc4e08f2d1e6e51fc68380611fd31ca47f4837d226a36049048de11dfd44467a18a9d0e762df498492cb0e8a49ec51193db13d6257c398916b1a4a3fc439689ad13763ffc80a88b90e66030c0b491111e5e050c7c6872f138205fc7968dff0e56227c7f694d91e6e436c9fe873914e2223c81394972172360ca3c8d2b127225544a88d95287a26dc4da8e432042392480d9445286a3e7c3a08b6f245a49e27cfc63124e148363969309273e1ca4395837d078e415a7a1d2cb0e8a1cb43d5864b0ab23d0c67b924f1b913d0e7a187410e564d462d191a09e874b2c3a2872d0f564f6c398927b0e663d0c3978d7f019e032c9a8872a9e8749ec399816b25961d1432585591e86197c32e92cb0e8a1cb43d58559241a1cac7e291a11f3e3b242cb8c191b014c26395927b27b61cc4396930902361ccc08a872f1e024b2c9fb8fe90e514fde396927b0e6653649ed87312612046c3978f37022a3cb44e093f70e8205ac5b7892f25961d148de8b0f135a22e48b589eb12be288c06594171c222df4a0a888f28fd384639680cb24f61ccca6c873927ee1d040b587ab1c4a53dc7198e10a9ef169c11f94f723424bfc9d193469c234fdc3a082d3019649ec399816b1e024f6c39893cd21224f6475a829b1c221ceaa0bc2d700c204f2984d27b0e661cb49fb874102d62dbc08a892f1e024b2c3a291bd161e26b445c93db0e6245ac4f5895f14461caca6c888f26123cb479b8fe90e52032c0a192b905ae2df4a0a82d528fe505c4e04fe98e8a0df46af94e7226a165c7f45417a6121cac93d87330e5a4fdc3a0816b022a3c0496587450f564f6c3989417182602e47c692b919ee3d24971916329ce1ca2a0bc72d24f61ccc39594d914e2288c9ed89eb12be1cc48b58d251fe226b44dd8fff202a045449793091e5a505c4aa8d95136e402c7f693fd217222e44478f3728f650f44da900d1c9251146be949712421ce49fb874102d62dbc08981171e024b2c3a291bd161e1eac9a98b7d282a52d467b82d725c6539c3948f490196462432591630e762a7493c8f5f286a03c480d901f1142227c983807d28e93d26780927b0e66045439593090e5a1eac96587451446257c9ed89eb0e6245ac58791bd27ee1d040b58f2d1172223c79b8d7d292e24845b78b7d282a52d467b92e329ce1ca40ca94d90e723724a388f6d249e36047a48e8d22e215842ac908901fa370439d81cd22560a6c5f68e9ea96b26b40a18fc5019e032c394837d296a3a8ca3991e0a6a749ec39993db0e6206549fb874102d63c0437c82d326a54c2693d873327ee1d040b58f0127b61cc4397819528ca4c247c68e1f16fa1be49a94e1f8e5a1eac965874524f61ccc08a872b27ee1d040b593090286033c065935127b61cc4397819501f23d247599383020203fc7e281411f1a51944e1888f29b22dbc4978f0122d627ac4af8a23282a387c66c8dc926a748bc9a98dcea6a31ca41be872d0ab20e749a88c6f24113366394837d14e234947f889ad13763ffc80a8dff1fda4ff485c87390e5a46f458788b919b23c9420e88a121b6525c6c58d1d12aa33cc6ca8c3f136e390c724944525f64b145f28be71d5d387e93d873327b61cc439781950e5a4fdc3a0816b2612050c07c9383020203fc0a08f8d0e5653645388a2313d6257c8b58d251fe226b44dd8fff202a270c6ff8fed27fa42e4a32888f0e722dbc08a892f25961d143d588b90c96191c39d8a9d243e505c4aa8d95136e390c724944524f250d480d9021136a50f4a3d887910f64b141ea8d0703922f947609208a6134f6c398872d27ee1d0493d873302d61cbca3281951386223c39594d914e21ce45b78115125e4b2c3a291bd161e26b445c916b13d6257c5118cf705ae0b4c9848b7d292e505468e8e1f1b824b147a4947f1d66388490f4e1f925e1cc48b589eb1c3e436ca4b8d1d2709539e1be94e7255d4fde93d8733022a3c049ed87310c624fdc39793ab19ee35fc06780cb0e523a1439553ab8e5a4f6c39893f70e5e046c93d873302ba1eac9d587290196050c0a2872b1a72168ca6c932b20ae17ec8588739060e39f29d5c72d27b61cc49fb872f023649ec399819502ba04543188f0123064eac74d86c128ca3fd46ea92a11b82321c3238f491d7a) (ReplayFast.packedGroup 6 0x119c60b94cb2762172c9dc51f7a2521cb467591f709ea1482675c6430d0233ac7e34ead8e8218c40678ce903723ab471e8d391e024fe4758946d0a413ab6a7687409f8f172c77e4eb18e5e1d0431880cf1afe33dca768e9a9f6f3edc3a086311d6253b47ee53958f3e4e52758c0cf03723b6c39792d51f6e1d043188ce91e021d04894872d0e564d842d1946c9f6f33a408a93f9019e06e47808fb70e8a3ac47e384671d593f1e1698fc70e7244a4396867b1d6a15645e293dd0e753f1e319855b0cf53ac67db87451d623f1c39c93210e553f1e325873b0dee462489493dd0e593ac6325873b0dee4624894872d0ab61ce49eec319019e4ae471282d325aa48b4092834722f62f946778fbb18aa48627dbc0cf25723bb42904ce9a7f2033c780874319d23edc3a292b91dda14827dbc7431f6e0c6467481b91e02397c3a1833b0e86033c75a846727b93ede3a183191cba33a278ccf01235d2eee5d98bba99d33c040dc81b327f233a43a086310e86033c78c87451f6e3ac47558fc70e5e35fc08d814520f20b747478ceea0f31d0c19085210e8613b438a8e8d20f23a7c76e4fb7819e3eda78ccf01037206f40d98ce90e821d0c06783191e3233dc8548edb027a4ecc6e9872f01fa3a7c9bd90a49e331d0431894ed1d3533a63a0863119d23c6467b93a90e553c663a1874506323e349d98f3f23120b0417892be99d31d040678ce91f6f33dc7db90a899d31d043188e9b0b461caa9fcc11526b61cc493d87430a22033c0d981b91e024fe43a092b91c4a0b4c666811b024a048c3978ce91e32389c5f28d231d3a4fcc832832119de2fbc31b9203241731549054f198e86033c1698e1925ce462439d85590cf6119c7564e9d8e621d04666874305a63c047138be51a464194958832119de2fbc31b8e9d24071ce490190e11de1480e3a082d31faa480c2ad8f21182e339c33d4e9d97de18dc3a08e9d18aa363a691cf01220203f419a8f3f0e72429462a8e9e99d31d043a193b322023cfc39c82e123f14fe608a935b0e62144493d81b91e024fe4854c6310e86033c67b8cdb1db6050c39790a90e8a33a469153f98c621cc43a193f91fba168c39553f98c621d0c0678edb028640f49fc90a99d6a4eca9fcc72f0c621d147e3869720fe116c60b8ce98caa33a479d5297a1c24a5a8d7c6311d693a8e318946ca7cb4f943a1507da0fa3a8a6c9ca651b254dee273937aa63b1cc427f931c9e833d043a14bf982c22fe26d4d27b1b5151aea3587429b8f1d0c7b68ef2a6bf1d0c2e58cc49c570fb43954ce5a2521cb42e5927b085138763998f870a1135ae3a2872f0e6213fc0d54eb38e623acc6b54ef38e8649ec7794cc58e8649ec83d4efd8e8649ec77e51aba45646aa694d27b1a513d0693d8f4097f30a6c5fc4c8b99161d1277ad27b1de9324e38a8c929ba349ec6e851d9a4f64762a35d27b28d53f1e7e38740a813168ca04527fa6b649fa8a9d11322a54d1693d9344a243442c89054f5a9ea1d029f9ccf727e54ece9d987429f2f49ec7cb531da4f64c726a5d27b1a954c5e93d8706a07f44a481f5339a4f64ce27fdd1291ff54446888874299c3338498b510b82da30cc0b48732a4e318c474d544b81ee512a698d1290e593efe23792d51f7d4c260b5874126121a1c894872b1a6232ca9a8cfab068d32ce395927b0b4634a2a61d005298534c6894872d078e1ca40b58741078205743978d31261232cc69c935124e2168c2e5873b0e8a442c98685fb1be6331466380cb24f644a470e8d2d02d61d0469885a3210a0574397872d261205a467b813f26ce40f46728ed31b3e38ac9af8f010cf2065c6e39315066e3d8a984c16b26114f6e39685cb20c14d2e01b803b0e5a4d2c39d52cb85360a846e05309a6121caa971c64325c54c263a08631275149ee894927aa5c7191c67a4f2f9e5e17ea7d2c741058a0cf47d24f2f8b2e482293dc72d24f6032c797873929b21caa93dc72d24f61ce4a6c872aa4f749ec399872d25c61d040b59309222241bc7c382d30dd24b2c3a287ab27b61cc48fc8dd51e4237b479780cd019e46ba797d27b0e664b8c3a0816b27b61cc488882d31f1a4c2483792b902e204247978fa59e7e1cec14d9161212146be394872d0bc2176c8d785e70cc21ccc3a0816b05a63e347d290910536363c79f90371b820c7c9fc90a91a5a081c39d8f19228637848ce8c6e9f4b43846af4f23a3f23f5439c85a127194b8e88886e925961d1493d873327b61cc439692e302d64c248378f230cbe3e942f385e51bce1cbc34b8f8705a61be437987ab0c621b042ca8ddb0bee49ac8ad867b08b2114422f936d019645da971d1110de64b2c3a28eff24f64c249ed87311bce1cba888c72b25962df4396874524f64c248888cf727b61cc49718eb31b924e7c39483c7226a0df49398b6f282a3cdc8c4924f13823cb4a6782d505ae26b43d58a23111e45ac6b68dc3125d4b8e89a91110e5a533c16a82d70f564b2c3a28cf725c63d0c39d930927b61cc4395916b2712032c05c87290e5a0f1c1be87312712370467980cf0196030c09a92511fd234b46ef905f1e4a14cc9d3516b8e5a536439c94cf0536304c93d8a2327b627ac4af873122d634944d689bb249e27046ff8fed27fa3fc47ff901514e242e489a8f371e5a444416a82d719ee3d0c54e873b16fa)))) (q (q (ReplayFast.packedGroup 6 0x18c43a0930b259a438439592f10a42451c986913d0cee31e482b903f26be366c7e053219e324f1c08a93f9036606f40dc8f0126421ca460b872b21c211dc6488fcb22521cb493d8ceb0e824c2c89e9061211a313c8504ceba2521cb494b8fc519d61a1c6594ceba2521cb494b936121c211dc648927b0d82032c9858ceb0962462c8e48ef31b8e433294bccf7252d305e08a93f91e024f1c78c91290e5a49ec0d985cb0a421cac60b87411c5633dc99c8e9b273a504477985910b361cbc8c3908c9c57305c3a093210e523c040dc93f9022a4f1c78c8e2b23c21ce439580cb24f63f2c015852122521cb467585cb08ee32440d993e1239241846398c4f1a5a3f0471691890c8e45e4325912b250a1cec0e691651c4642545fe92ff17ee2fd47294c17a6421ca478081b927f204549e391e10e721cac065927b1f961484894872d0b9611dc648949d227a47248308c73189e3f046128e2d22f21cbc60b8731193a33a49784c25a1223f549688c251e52458c39851e19f960e1c3954e2b9e0204549fc84771f96311c9e38c910ac244a493d92f126161484715908d19363fec81f8c7318b21d2264dc553193619f2990c11527f23c04742872a9e3306e478c8729264218c43a093b1293a4f329d8d1290e5a43846af53219e321ca408a93f91e023a143954f19a78e04549fc81b3037a06e47808f1926414b36a4e93cca6431d04894872d24f61cac9b09321227a1ce4a4e91f926164b348469061189e4ec43778d9b23c246e47e5867b1aaa1a028dcd3cd08c246e28f0c47723c24f3487090a0a76349ec894872d0e821cac89e90611a5a527406593b108ee47849e690e129ee40cc69453b1a2521cb43a0913d24f642348308c4f1a5a4d84a4e91f9259e1cc464793b11f963ad4850810521c24b2c84853b1a79a11849d84f19a78e04549fc81b303723c04318847719223b9c78c94e29dcf44a4396872b26c218c493d8cf70de21bbc7e28f8f8cf638b47c754e3a9c61cac773873922521cb49b0863108ee4ad431892710d823adc6ea84b128094ad62d1872aa9c71cac77387391f9a0e143188477188e324493d94e3256a30c474d54e3a2521cb493d8cf70de21bbc7e2908d1c5a398a872cdc521c94f1e3a1811527f206e4780872b22521cb49e38741293a44f4a11873923f23754a7190e1279a3f2c7428e871d6a0fac3948e25257249848328061207a2ffc87593571eb9538ea4e91290e5a1cac3a1904920ae357c99f8c45070a1ca439d80cb29c64ae29e3c72b0e8618c47e68c8d1ae61ca49e38d391c563f6a9e3c72b070a0de42d193c6a80b1cc4397811b245e50129e3c72b1ae644a4396874327c641240a194e3267e1ceaa71d03d0e5a1d0c72c82c525ce3d7c6e28e270302451c300873118ee4d6ca7184e9278d30c62d1872aa5830c848bd50a18bf642843008c7325814f1e7328748a1d743c439782eb05da4b3c39883190e8a43b487592ff278e30c2966c4f309f64b3264dcc9b0bfd366e2788c8f09f21cbc23b874505ca366a902d2ff2409396672c874299d316442cd93e11d994fe69fc81b3037a06e4780811519d21cc48fb87410c6249fc9ff8fd108e233b43a08d310b9618c46489129019e501c850874526f61cbc8d28e3b1d5632dc6718d6925c61aa466293170d0238b486886cd1b8a199c67a82c91a1a4424a0c51a58b9634e48d2908c99db1d0431884711fa234c40678e9b210a33dc66d868719c6050c9718cf5207a1a046768d4b28ad4ffe78081b927f2045467491f70e8249fc89486310e62033c9ff8e9b1c7a1a1c69c8cb2a7ff34c48948e2b0b964694846527f9e0206e40de81b327f2045467491f70e8218c439880cf0e8649fc2ac93ff23d61e7c3948df5199e44a4a7693e325aa42147ed935d287137d63a086311bea53b4842527f8e86045478081b9037a06cc9fc8ce923ee1d048d787310c621cec93f84711f9e157c2a993e49f9f045478081b927f233a48fb87410c6211c47e88fcf0cfa43f46738ce0a7cb033c85084e90e561d0c3a085a3275233dc7ad93e50e5a3f148e483f9189a398a93fc73b0e86045478081b9037a06cc9fc8ce923ee1d043988631019e1e7c394803b214213a493f85610ab6317c2a98739268e1cac713914b231a0de49b38ca10e5a398c69c8c64a4ff1d0c08a8f01037206f40d993f919d247dc3a091af0e6249fc850937b0c623f3c33e8cd719ce47143298d2f29123d6c2fd85a30e5552263a08e9b1d56162ca4454398e5a018497f8d090e5650e482b9049214239b41bc84ed09d6100c6b4912f21a61aaa9aec743235e4d745f951f7a3ee1cc47dc87390e86379439591290e5a44f47db82d323f24e5c1c2837925693ede2338e932373438482b4de5a59e148295ac72b22521cb489e82d31d6a14845e292cf09d242348fc8e6329da451a7dcc72b22521cb489e92baa3ef1cc48fb930b22521cb4395936109d613a489e9061211a3274627867d1f723f0464d85fe993b44a4396936109d2154c7c7513da93a3f12990c55b264147de067846723ee4ec4a4e93cca763438482b8d391c4947de23391290e5a47dc39793b121c244f464e930d0cee4ad46f253b1a7623a4c2e582e5237133a608a93f9019e06e47808ce91f6e3ab48fb8c170e5d458e8c491631c5e37e260bd49d1afd47de894872d23ee) (q (ReplayFast.packedGroup 6 0x46c615545b89364d8493d8e1b22fa1d049fc945b078e1ca4938939f0b224c5c3689304a8b744a493d9061211a34b426593171ae64af28bed27b0936386c7fd872f02ca4fe49b09129227a41848468d2d22fa1cc42659317257a52749d8517d893649ec70d8ffb0e5e05948be949d276145f624d936124f644a470d8ffb0e5e059489e908d099a536439c90611a5a4fe476c92bd198a4c5c6cb8f6d0e5245f4a2d810d235e3e92a2dc7391c663db40b292cb1b82502ca2d92f1261a45043888fa1185a4cba7fdd27b0936386c8948ffb1a5a4c2c96490611b4e05ac89e4ffba6163fec93d849b1c364d8427893f9225237443a09271274235cc31884b1257a11c41f68f8e9ba349ec24d8e1b26c2139c76c8dd122fe05aca4e907b2763032c743872927624f3283dd4d90e7249ec894849b1c364d842738731227a4184a26874527f2374476c92bd20f6365c3948e33294247e47d282e1289d52862d18631257e37543604ffba4f6126c70d936109ce51343a293f91db2030c88594d926161ce46e8917f1ff64af483d94a11a9e52741538c0b05c24afc8354ffba61634b49648ffb227a369a964cd2d225249ec96490610e764c143258ef4a9431d049fc92bd1a9e302ca504d4f9e7e040a9bed37d0e6649ec3a18d4f032a065c397874529ae33dc1698efea9af4df4399872b1a9e065439781970e8a535c3a086310b463542a6bd4d726fa1ccc93d87431a9e51b495c81751cbe3964713873b0ab217eaa6bd37d0e6605ac93d87431a9e51b4a6b92b91f1a05d479f8e5ca9af43849be873302d61cac2d18e129a9f1cac9be873324f61d0c6a782d302d6535c87090350b46384a81ad37d206a49ec3a187330e5644846a794d705a605ac7c68f91199a3cfc72e8c8d0b3e1ce2646c2d31f1a33cc68690e1279a1cac7198d8f0e523234359837d230631ec7df90e4a9af40d46a7946d24f633349be873302d61d0c169872b22524ae47128f8d0e5a049469c8d5f2282415c8248729070e0f4c1ed80610e7238cc67994d718aa33bc1908e590e761564a554d4fa06a1cac3a0863124f61d0c2d18d4f1fba1d1418c8e5b1c1e1cea81ac72b206a304c67b932a98274df4399872f28da35fa81ad37d0e661cbc93d874302364ae4a36c0b9019a4df4399927b0e8651b43a082d302d63334679903521c2384a81ac0cb0e52357c894872ca8db032c394946d1abe40d2a36c5a30e554df69be949d0e8233dc31893a90e554df69be946d24f6304c39587430936506ca1080cb1d0e1ca49e690e11abd506e24d82c51d6a1cec99f90e127994df693d946d26b61d0c619911302d61cbc9be941b213a13d4878874520ca45fc7448f3f235e440487094130e715086a108142a8db44a43964c13982644a43964c13982651b467b932b0e5551b661987410e5651b43978d731db551b6619872b1f8a1d049fc8f01213a18c42d1946c9827304c9fc8f0126b649ec3a1949d29ea427439585a31ef21cbc87891af20c93de6889811b1db605043af8f78a9eb4fe47808743213a3b64a7a949d1e021cbc889811b1e2a3b6ca328141245e033c3af8cf30e523fd49a68478a9eb5274780874309ea43c43a290651e7e3ad474482e10c6e4384a7a4c13a7f23c049ad927b0e8602e40918c130e8252740a181610e5e3b5471a4c13824602e40768c13182a303c9fc935b1e0249ec3a18ed50e8a427476c84f509f6354c9c1872f175a444c883940d24b633dc1988ff9020a38343188d091db23aac8c18c930e5200ec881873a9dab0c648bf8ed521553b7693d8742a9571ca43a185fb1c4e52ac39d82c50076073476e8eaf1cd230143968cef21c62edc87a4fa18e7215842ac8fa11c2948e6973873a9b6b05948fc52d3a2521cb469c83c725a5535e3a1874505c2535c3988197063236d4611816b24720b4c83552398e8a535c398819705c2304c6058743063248e40b58f910c620b4c83291890d01383e7078e271ca3168c9d754d7a252535c9ad8a2312be1d0c3a2872d11720b4c72e926127660c5c71389e91ca21cec12e8b0f184e05ac17082d3216e0c4c8708ef10e7231546af8cef1efe1ca285bc29b0e7216747784c27935a36243a182d302d6488486d949716fe304c605874523360b847a98d0f16de41ac8fc8fd521822d4431b829d184e30a439c8a6f21c235ec4978a57122e156c6c58921285224dc4dd89571ffe365480a89b7216e402c7f693fd20be1ca41c190410a4e14a4a40944312a250f44da900d1c9251145318a7928a250d480f901aa0bf05ac065905f1c4939463a1874505a605ac1708e5120d647e47ea86370e7243842ab92590e52032c712905f9a724aea728d2611c4e1d0c169816b0e8a0b84728831321c215642fd4e518536394439c54d7a2521d0c3a282e10e5a05ac16994d706260a6c3a182c50e7605ac1698fd50e7239462ab85c90b3a17eaa6bc74305a605ac3a282e121c2535c78081011c4a34e48d791f90e721cac1c39056a9af1cb43d4935b29ae1cbc87087430e5a0b1439d8e5120be10842ac85fa9ca3438471280cb1abe1ca282fd0e10e5a34e482f85bd0b9e4e3a67eccfd28f23ddc7bd901d1ca153761e394dc9ca7394c5e48e94a0cf419c0e35349a6923a6aa08cbf919e530ae6159410a0cf419c9fcc11527f206e478093c724f644a43968f192642) (ReplayFast.packedGroup 6 0xd8c820520582de1cac90282d325a5481616991291a0a48148d48d97022a48e4830934326823e1479f51a9a40a05bc08a873b058a0b4c91c80c305a6475a902c115240a1cec89482c524f60b4c061937d25ce1cc471391a9246948166828d97022a172406192051f0a3cfa902d34129393e1695c949d17963e1291cd2391a09365e169872b281234141698d972473389c2e585c92471365e682816f05a61cac96981150bf6156439d855b058a1ce462a92fd0186527495c8d971a5a2ecc39490d91f462ffc9024ecf9d9e34127c2cd2d02155276894923520c24df439852a3858a4a8aa11d42320dd43267348d04986730cc3994f239e46341270dc95f28794d6e9ad8da90936386a6d4cda921c24d6c864849b0a42168c2cf87410e7252747c28fd525a24f346ea873125aa3a1439480cb1a0a36a42d1874121924d6c24d852121c252747ea92d10e624f342cf87391f0a375496a8e850e523d9c397944d0e8a0b8c23b8c8f08de0de41c283ed21220a84709858d0b2e050c09e812325fe33cc685936519e233946129168a5ab033c96a81431db640f4397907d07d63efa6d4cda90e86508c9ad849b1c3536a66d48d0525e2357c0658728a5e34bc49b78d0522524bc43a085cb21924d6c24d85210c623a6c842868727c241247518cbf0e5e3b346bf8730a6df1d0467b86311d354bc6682949d26b6357c98692f10e5232549b79057209240fc63b8fc1092e148427484f10e623d9c397536fa93a37a2741d1291a0a34b401d8e82a6a34d4470c5341a68234129e0c14320ca4ac481e81752105508e24d9422a3af44a409e81031a72475aa11d35b0a42144ca1193c10c6e4dbc67b93a90e554dbe682851321924dbc9e0863727f24d6c3958fc51d0e45fc713930b1c3145fe89490611a5a040aa11d12921924dbc9fc935b293a508c8bf910f25aa2f148305423a6de508c72e90f10e5e3de49175423a1923e1ca4e936f278218dca118e131faa4b4491787310e5e43c427a8dbf0e8a049417190d927b21cea86cc34722f64362a11d3c10f0e508c39c522fa93a43247c38e1325a21cc408d922f28b545fea4e90c9278245fc397910724c24ccc7fd90ed21d247f47735261a93a43248bf872f220e4dbc9e086371cba43b48fe847708de498475e928d05423bdc39c5261a2525274864872f27824dbc72e92611c4e3e5487492b106023e1c31b935b190e046c81e8c9b1cca3f043954ffb9a0a3fec3955333a2fe1cbc9e08301293a43247c3933309da3bb48a98c291b7d4cce682949d26de0d1c8bf872f27820c04864874526662fec5f292f1261a1564136873b04ba33bc7bf91830e512f962d1872aa2ff4f0418090c91f0e52749b7863721e2139c27a9065068e4ccc8bf8be5277a167439c82a1054e4afc8bc8476a77b18dc97886c1277a4e625f2cd050e8a1adc3778687261a4afca788be5251943260b58c32a6df4f0431b849b1d694f069e0874126de4f043a0849b0c62432439d8c791f9a4a8c3944fcda7821d048c1cd050e56168c6af4c7998f24f043a0849b0c62432439d93f923061ca401d8102a3074f04619912909364f043a0863123064fe463c920726b614847e684b11d5633dc7ad8f1120c13f367e691290e5e4fe463c920727821d0489e849b0c62432439d935b0a423e1c0818c47272a321c08d87311c964d247ad918c988f341494682db1a7237347dd4fcd89364f043a086311d0a1caa63cd3c118f24cac3954c799eb6030c682912927821d049ad849b0a4218c463c918d019e3f3423b8c8f188e437491f915f20c6154c2af916f260638e474d50dd8c62316486e4c7998f218042d1872aa1bb341464d8749072a032c39450c9a25234149ad852127f215642e4915f0bfe443c8648c7926863f3423b8c8f188e326c86e513da7821d046ea8631210a168c39553c19a0a05ac9e0913d0e554f0624d816b278243cc8d7949d212143ce0b593c121e6527484850f3a25243cc3a2935b093614849fc90c3259e0b8417f8731178a418469690c9019a370408350c382d64f0486150f382d64f0486191291a0a4f040b5849b26b6148427a872f21e632f43988f8727f20bb4a4e9091178a418484691a31dda429ca0580cd219143ce8d790f3296d4f0668290e127824cfc39d53c1a7823de43a090e10c623a6c622929726b6126c290872f0c02451c8948c7926b61cac8899061211a412482b8c4f1bc63f0434390e91cb1444e68291131f8931161628f5a9ef31cbc682935b093614840b590e1267e1cec16291291a0a43849ad949d178a17ec8a3855f0e563de489e8731211a412482b84e9188a398a9e0cd0521c24d6c24d93c11f0e43c427a874517d64ec43a0927127c618c48428f631a3e46bc300834720ca2f8434394f0a763341424d90e102d6527499f873b058a1cac6af917b27623e2c394545b82d6516c8e692b8a6b74d6c9be8730a8b752747c650c3a93a0c4a7a0d12911713416894872c9a2b2a4439c8a7123e634529b7c2c526dd52dea5b8d051e7d421e1ec90869e131cac397938f1e123d048615335a66a1caa7b3c15d1db61d7c7b3517d8e66065c837536192be36527fdd30b24f644a47fd872f09364d8470d917d0e824c24a2d87311e2e4184696908d1cee1ce49fc8ed9023635cc93892bd0b36164466291851f563a3278bcd391e2e))) (q (q (ReplayFast.packedGroup 6 0x491439c922d1cb2441c685920502863c445fc949d19e634b4a355205819e3b7439d8f6d0e66472c9738e2702c241bc64f8ca71e461d146f092050c0243849e68f011d0a1caa8e5cf6d0e66058464f8ca324f6472c7cb906f198e1cc47b38edb02361ca407c90a71cf5331e64f8ca3194e331c7054f97a39649ec7b6873302c206547c387311f2e34dc66e80cb1cf61ca2791c1611e46441c6f54f2399ee0b4c6874deb9dba1cec6f58f23207a365a791c16105ca3c8a6cbcdeb02c23db4399819d239649ec1728c9f1946365c39c930d06260a6c6528ecd198f3f14395530da39649ec870930d0e56331c7e2908c9bd705847b68733033a0b9476e873b1a161d0c72c92e7058a37ac18a8e27284e33cc83591910e720a6c62a831319de43847bf93daa0d7058464f8ca71c2647e483590e10e72308c8648c7f2489509e76e873b284e48b469c92bb0e7140f6a13922d1a723ae439c4edd9dba40f46518ca71be215649048ed7284605943958e510e81508e3a2819d275e43842ac94231e0252ec3a08f5505ca0b3c74990a30cf6440c32491cea97739443954edd9dba328c6538df1193e52ea81ec73326b61caaa35cc410209371e83387329e7b4764399815d1e7948266518ca71be2327c2ac9208a97752ec7a552c7925e4b1a9c0c2d30e8143262ad90c8a10f1cbc79590870e913e762cd8f9ca17324dc4ab516586fa0e1c3948739019642248b250b5a16a42e49c08a669a1f343c399935b0e55343e687935b0e55343e395932b0e864de4687872b1b8e51aca524dc78e8a343c69c816b0e864de46e3872b1b521ca40658145207a3ba4a048ef3281e15847e282d7240a4d7c8c48edd277240c48378f010c96191ca6c934b0cee1cec39c8e8126462eec0e691791a9242543978e3f17fa4f2c73f50319dd250243a193791de63b747c39031232a1cbca0f8d3319763d72687cd0f0e8a48149af91891dba1d0c9bc93b91b8e3bcc39593051a5a42346648c4f217e17ec890854518ba31d464a873b0c8e536433c866f0cee1ce4743922d020a3acc6d984cb19223f043a483f9189a11c2759ceb30dc2433c96990aca17f4de4846816b21c2168c2c6859f0b2e3b3439c91850e6242fc0cb8e61214a192c07c92cb1b821cec16a8e069a1f4d7c76e874326f24ee46e38ef328d61cac982874326f23b748468c4f0d8e48140b58d0f21c2168c2cf941f0e7231c46349233293e16343a193791dba42342cb9185260a34b439891891e123704083933121de3c048f1872ea467167c39c85a321c248cc397917925d93c263a193791dba4234a0f8c710b3e1ce42cb85a321c246241be8729019604143238dc124663c22687cd2d0d8e1cc4902918926f217ec89085450bce1c3438885e50e76536433c86770e723a1c9168105243203d468792e31fa23f04648cc9119fd4c1676e91290e8548ee162923a9da71cac82b8ed3197e4c12737c7391cde424c0e590e6a43f3cb490f536797da4bfa991c47126464d9a730ce610e65422e394803b211539066c48e411b3226dc8059009287a26d480694c29b2f4de48c84f3da5fe3cf28ecd35b0e553d2e3a1864b1e9547a65e591e8a43f487c3974f039dfa1cea70dce411c3531fe6f98c7e992f1d142f285ff192e3c0a6f5c25d1bd53db69ad872a994b32943984dc59b8a3db43a14e51a5ae39429edcf510e51341687092d2a14f46148534cfd99ba40f485d4f419e8233f46825129a2524f6a99ad3351a095376a6e8d04a61b4c3468252c79e824b1a9dfd3bf1a093e7e7cf8d049a5344a4694535fa6be3412762d1291d8932ce8948cb2a30b46146825305a60a3412699cd331a0932868948ca0a29344a48a45345a2524d12925cd051e82492a705d1291c1551fe6828f4128fd51aea358d04a8f33d04a3c4d839e82360aa4bcf41292d5366a6c8d04a0c344a48304f979f2e34129c6d38d1a0944869868d04a62b4c546824ecda2523b326afcd5f1a093d466af8d04a5a7357c6825235a25248d2910d2211a0945668ac8d049fe73d047f94f4b9e9634127e2cfc51a093e767ce8d049f773eec6824ecb9d96341273dd1291cf539a67348d049cc7398c68253d387323412846d129211937c66f88d049baf375c68253f18b76341296bc5c91a09472e2df8d04a6f3172c6824efd873a3412a04c3c91a0935066a08d049dd30f046824da9878e341269fc4071a0944461fe8d049a6f102c68252bd8806341297ec7a91a0946a689490609b9b373468254a59a0a0f241e094a526094816682920523524bf467b935f23124af43948d37225248148d492bd0e5233dc888934aa57b34141e3872aa5fb46a469c92fca353030c8948d05240a1d0c2e59111235204548308d2d02de4af49af8cf719b946a68948d05022a48143a185cb23521cc488890611a7e42346278d2d1b52065c0ca87450e5e3ba406192bd26be4c5467b872b28124c342fd85e70e1231747958eea9b5304540b7906f1b521caa69fcf87022a05bc837935b0e5546a66829129240a1d0c2e59111235241848468d2d099634fc77e51a9a25234148d492050e86172c888816f20c242349bc8d2d0e7234fc1538d41262a472c96b93f127a61d1426892d31ea241ac8908dd523b23baa8d4cd05225248143a185cb222241846968d3f25ae1caca048d28a5a736a4395504186c2) (ReplayFast.packedGroup 6 0x47c0a14f879f0e4e049df8f551c824f04394906921c2357a834d06f27024efc72090911faa18dc1a4834720ca389c93d923523ae443c0618e849f0f4efc8378f551c824e049e087291f0e41a4a4e8e271c3249ec7675069a1c2384c7ea909120d241bc5df8e411a5a443c77e9207020e2f2c69e90371fd61cec0668bd31ac233cc7918c4121b2340ca0f4f879c824efc9c093c11abe1ca27aacf551f0e1ce42cf93812472156c2fd52fda5fa420a7c3cf55277e3c048378f871c8239a49ad874527e24e0491c91f9256248d46ea927b232a316c650908d283e444469f91470932421a9add38118d539a67aa8e691eaa4efc780906f1f0e39049f8935b0e5e4e0491c91f9246a0d246969065020649ec06590970e5234dc1be91ec9cd33c048378f870e8a39a433a8f21270247e2734d3bf1c8239a495e9381247248d42fd908d1a5a438493d8103020e2f2c7099065019a3be2767cf871c824d441a387391b8a05f47679096a77f4e047e24f559eaa33dc31890c6a78341bc7c38eef2072032c0bd8e8327813d567808e411f8a48e491a8d2d20723d443944f9d8b223e72856d0ad1ea945f627e907e9c830b1439d8e411ca23c9a720c2c50e760b04720917d1f8a39449d7923921c24efc91a93cd1c261ca46968eb501963c049615367a6ce47e2961d2c3028539068be87311c823c9c162873b1f1a3cfc70990e1275d39061628e510e7545f69c082c51ca21cea863c5a31d354efe9df8da9293934f669e90c6a6b74d6c8be4d6b9ad639027decfbd218d4d469a890c69e8335ac7a04f679ece431a70ed35b1c394c2698490c6a8ff35aca3f5223a6b6488aa1acd6b28694ff69fe9414a32b46548634f879f0e431a860d3fd21813dc66b58f709edb06c486353f1833a431a837d35b20dd41a69ad90689e5f04548634e699cd23cbc9f8941ea1731a5c6f44bed8b4637a2842cf2721c247e477887389bd337a48424e9b9bd23a6a9f6c2e90e814d9e1758740a1130bb43a04fdb85c61d02951c2430e813cc679890c6a92f0a843a0501585361d02856d0c702ca1d02793cf27218d2f063c38740a6b34d643a14e83a4f63a0aa6ed4dd0e5544a693d91289837306c5e04f4da1b63d32867d0cf21593dae9fe8f6aa01335ac80490149fff35ac7ff90149c9f35ac7279014a1b7436ca4b50059ad64012a5fcd6b297d51a66b59468a88f35aca234f33a4f61a1c76654e19d0e538424c8f329c6f431c3188cf7247237a43958f510b461ca484285fb039a15842ad900b0e8638dc91d92a31e023f6c619872f1b3e42249b391649fb73d4439480cb0e56168c7e28fdb27da4bfc8448beca017431c3958cf70d0e32cc9848fc4a7fb2db46f48b6e9b6b431c3a082e51b6935ae9ad8a22a18f1ccc9add35b0e5535866b090c71ad5401680293fc9bff362ca1489bb1bfe402c4e189b71e5a365449090b89bd337a47b682d324713db67a88f6ca2f71cec8bd825726d53db67b6872f1e46419c9b994a50e554dce3948f6d0e5e37a49b991d905a65274065873b0e563ae408e8d2d058a168c39c81050bf638cc0e68fa30ac2425412b8c4328213db66f490671eda1ccc0b582d326e61cec162872b1ea2168c6eb94a522821ca42fd9335271e3dfc06591d90076158439c8d07268e073412b8f9f212a422c6778e5d187e2f3c9058daea6e715642fd85a30e55419e6f49067058a1cec728872aa0cf37a47b6873302d60b4c833874524724dcca4e8d2d17961cac7a892bb0b46450439487390c0217ec8ec8f7f019640e475b85610ab2389408281b1268e1cec0308d4704ae40ec8518c3b19de47a411f8e6e979702e40a18bcb02094dce6f482d31eda1ccc0b58fc50e55351e18083031a8d37a63a18d0f0d6e3db4399816b0d0e33dc3958d299f8a34a2833cf6d0e66419c3a18d0f0d0e33dc7a88729019637a46595067a0ce1adc3188f6d0e6605ac9b98eb51b8e0b4c7a8872929da4764065873102ea37a49be8ec51cb9419e83387311ea253b2a4dcd2d24694f0666e873125624f0497ed2fd21353d4639585a31ea153b63188f6d0e6605ac9b98eb505a648e439494ed1efe032c3958de91c4a3944a4d93ed00c248d42fd873b0e724edc69685611d4a3d7c0e68f9b19de42ec5f650678c623db4399816b20ce489c39550bba12a310c9054e639e7e4d6470c8d2d1c4e52729accf3f19e64d640824f1ba22234fc3a28f1b1cc547668ec873302d60b4c85d92b8a0cf3ef483352278b461b029d7d2d7275d39ee39d82c51eb618029dbd3b700561ce2651ce271de1375e2d18dd6986705740b08c329e473c8c399935b0e55327e64f8ca31a6e3b3473d92269e474fc479187410c623b7439d91cb02ba4cac6858c9f1946329c3958fc50b464fb48c18cb30c02375c842904906f2459439487431cb237cc2ee87451baa12f4030819d062a44bc89890a307c6394c8658d0d1ac94cae791932b0e55472e67b8f2326561caa791cf2319ee0b4c6874f239e461d147b6873302c23b7439d8c9f194e472c72c92e71b8a389c6f092451f0e3cf48648dd51bd943267ea91f921c2432439c4f3d9bda1acc3005245993e329c79187451dba1cec8e587431bc24b9c71381611a16180487092450e52032c79e872b05da168c7ea52459dba1cec8e58743058a4b9c7138161193e329c79187451bc2)) (q (ReplayFast.packedGroup 6 0x17ec687918919aa15144d68f2f0e76050c4978e07029a4ff49c6921d243e21e4a3f500b9d061d0c8058d0e9ecf3d9c6d490e106fa415a624cc491e353d9e7e28f671d061d0c687868719653d9e39480cb027a01847b3872f1f8a33f48708e830e8649ec74b91f91c8a37549bc9129299a342c82b9049211a313c62c83d307b23b2c9d79147219e1d24795918109fa3baa8c9d19320dd3a0e741873126fa3944793938125821cec9df8d5f0e72390496b9061229234b439480cb028643fc08281811b8241948b08e12a5834efc6af87391ca23a0c3988e4125824e04793937d1bd248e49e68e131f76525c90c941d206d37a69c08f2721214b0674187311abe1ce47288e4121c23a5c969872927023c9c9608e44a77f394479393be9abf3944793859f070e4efc82b4e518b463a0c3988e410c6239446af8de91fba1cec7ad8fbd0c023d443948f670e5e1a5c3a28319276641b47b1868704ba53c2741ce830e72526c31c90c720d23f14a4d8e831d721ce2863d0c729363a0c39c85a920d239048858c331d721cbc1c392d31a72437c39493f301962fb409f869b1b3e12b425b84b51e0211cc7778cdb229e060c97e50c7a18e526a741d49b1d0641a472091d70e524aa431b80d51a1a4d442d18d5f17da4fcc6078f231ece30cc88e93c11da63f1466e904100c20e148248d2d097a04147288cbf1cf6451c63b903b0e8a1a5438b8e4ea07740ec38c85eb0bda435c867850d18ae34fc6288e1d2135303e834949b23ae1ca44478e831c824aa431b8c0f181a33ec5f680d51abe168c9a8892f2442436c4d6895f1bfe36246c59429137640245a881d31a1a1cbc4e08f371e5a42e434d902728f21d147a9944312aa4b1c7bb8d9524963dec4db9435203a390c8029469216a48ac6c98a951c361cec54e803b2476403c587900b1de217ec8bd8ec11e022dfc9d9825d1b3e43044f493b722ca3dc47c092ff1a32485c7fb8d149c373944a4d4e4fa29e4bf28ebcf5129353a0ea4d8e831ea21ca2797cf2f0186442c8eb4e83a936257c91090db135a3a0c885892f1bfe362461989c11c9e362c3978f2d124224dc4ab8d95136e390c80290b5111e3cdc81394791c3626d48109469249650d48348e41261238645bf8631019631ac3a28f532182168c5f68f511f3a1cec0e6803b2476328c12e8b0f16a23c045388d9f276e3e6c7c091aa9f3b3944a4d4c6ba9361cbc31885a321713a0ea4d8631019641a47208fc5027a050c0308e8318d61d147a98f9d16fe386483290c11c4e2ffc96292ff1d7248d46968d3d20722f2c9ac8b51125e466c6bd8fff1eda39442d18d5f0e7639ec71b826d184635727ffc9e9135a36244af922121b6362ca1489bb1ffe032c09e8e1920ca2ffc97f91f31bfe52fc533900314e229f4808888f204e360c49b89571b2a26dc0308057242e488c39789c11e5a390ca3c94471c36298c4da9021249650d458793fa9f3b41a47e2949b0c6239047ce93519c4e3d6c9a88e9a9f3b49ec8468f9d1bd23a6c8248cbf1e653a0e0c2818320ca3a0c0824c6ba936168c83480cb19ba526c3188e9b1bd241a47208c6b1ca21cec73d8f5f24761c4c38b8f011e764bf466a8db2a1ff525c87f5041a4723f1491a549ba0d248e47938fc52936410477e8f3120d239045f78637027a033c7c381071e023a1406587289f0f41a4820813d1dfa41a47988e41019e03e47c390390e523fa4844872ea08341a491c8d39246a3bf47988e4120823c048878103020e032c05c80cd027204cc3948bef1eaa03dc7f48c1b19e6384c9f69402a08334e477e90691c823c9c5e590410e52032c0a1810503064aec844872ea5773c9c66e8bef25761ce48fc9497202a3f6c7318cf30e8a03dc98e50899e4e48e484490851fa9410677e90691e623c9c91c923520822fbc8fc9497202a42246884efda0d248e47938fc5246a390477e8d03194249ec70c906517fe3914677872904ba3c0a77ed06924723c9c7e292351a5a3bf46858dcd283e4eba77ecf271c8241a491c8fc5246a34b45e58f311c8a1ca477e925f1eaa410482590e1283e42447098f23292e34463978cf31a22539a825d0691e4e3f14722872906fa415a820c7390b3e156c319904120953bf683492391e4e3f1491a8efd0e760df47208d2d1a0e097470c927b193e382ca0f8cb529b21ce265ac73b04ba072465a945d1d7d497e83492391e4e3f1491a8e450e523bf454e873b1e620df49e9892f2442436c4af89ad1bfe362c72092c519de497c5d98bb1111e050c6b88ff31e9a033c06689391c36255c9b089b9136a403480294dd0e7229c47f48f2723f2375491090db1b16223c7a68ff31272255c9b08e1b137226b44da900d24723f1491a8c5112be50a44dd8d2d17962c3c39789c31e464d9c6da9021283e33cc3a28d7928d250bc82a912523a646f4635922b286a35ac5498a65201e3dbc3008b511af6322c7b58c4d1a4224647a09324a9bb167ca6e525fa0d23c9c7208f31027a050492f811f0e5e3fa691c8f271f8a48d4628837d27a634b47f484531a0a1ce42cf855b0c660fe4839860307ae3264a704d059a0a18dc80a846f28963c040834d059a0a4242722c0cb1c893736720873b1b9a342ca0f917ba2f615842fd4f319e6241a47208fc5247248d46968d3c9abf168c74d506999ee4e0431890c6a783) (ReplayFast.packedGroup 4 0x1cac741874329b21ce4741937919ee343a9bcce830e864de468786870b464c2469453799d061d0c9bc927b1f76165c2c6908d1d9a3c9c7e2508d9d061d0c984908d1a7236a409e80cb0e514236741874326f23eec2c6859724f642348c287311ece3a0c3a19379261249ec8d48d2d2122525c70993cd1b1e370439d93451e964f643948dc51e02032c8c990749f773eec3988f671d061d0c9bc927b1e4e3f54709909120823f146ea8637292e34b484691a1228e17ec39d85610abe4c548c4867917963a1c6798105188642540e692d30e514c56741874326f249ec98a8d4109a2132c3a290ad0e5e45647754fbb9d061d0c8d0873b1b1f3d9c79390910c6e384c741874326f249ec6c78fc51f764944a0e8e089ecf3a0c3a193091ece27a439890e11d061d0c93d900b25462f048fc888f1baa4de465090411f8a423466e8d3f0e5e46f46da80cb0e8a1ca4363837d27a6343c8a28c9720aa32c46248f889a7f3a0c3a1937924f63f148468d3f2222375482b837d18b21ca40658cfd0286053c2fd9121192a3cac8be8fc099bb3a0c3a1937924f63f148468d3f222241048fc8dd5111e033c8de8cdd20ae3164232837908ce116c66a907f09fa326c3a44cd5a3f2053c0a151bd92be1d0c9bc8b0f23f249ec5be872f138636d43a291bd1a82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002000200000000011012010000000100010001000000001020200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002000200000000011012010000000100010001000000001020200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10002000200000000011012010000000100010001000000001020200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 53, 60, 96, 112, 128, 160, 169, 172, 180, 184, 225, 241, 256] 0x10002000200000000011012010000000100010001000000001020200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j14.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
