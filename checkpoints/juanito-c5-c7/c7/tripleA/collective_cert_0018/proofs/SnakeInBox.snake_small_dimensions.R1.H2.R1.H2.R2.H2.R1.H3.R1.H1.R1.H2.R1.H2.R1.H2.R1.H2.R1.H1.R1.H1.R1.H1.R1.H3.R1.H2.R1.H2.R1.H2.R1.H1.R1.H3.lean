import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc4d82302)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x1921a424845) (leaf 0x120e3a272)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xf45e1258)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1696cb29a)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x12681c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13866927e)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10a60d418)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe1f43d85b) (leaf 0x17a2ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0xd2d9e244)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xb215429815) (leaf 0x12ce52278)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x12f8ae)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x10c175) (leaf 0x1857032aa)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x129822)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x1468dc)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x114e22442)) (leaf 0x1da3346588d)) (.fork (leaf 0x14e25c47887) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 5 7 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(inc h 32 2 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 9 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x121892)) (leaf 0x3605c09912c25044018)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13b8c6)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xf8dea3d2)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x152874)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xe25bd24e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x143856)) (leaf 0x2023c4778ed))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x10f617268)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0xd85a9248)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13165b4b4)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x104e02262)) (leaf 0x10d1bf)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x2bd)) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xeedd63aa)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x15aeae55a)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11be3026e)) (leaf 0x1e234466891)) (.fork (leaf 0x15a27446885) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 20 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 14 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 27 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 11 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 36 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 24 2 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(start h 6 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 17 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 48 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x120890)) (leaf 0x32c3585b09e12e24843016)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x124641274)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf6de625a)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1706d929e)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xdfdb836e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13e6754e8)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x10ce12422)) (leaf 0x19a31442845)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xd4da2342)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12f65727a)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1015fb260)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x158880)) (leaf 0x820fc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x12a824)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda19431825) (leaf 0x153ea053e)) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x11862926c)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x13623c4688b) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 33 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 20 2 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 13 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 40 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 10 4 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 23 2 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(pinD h 17 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 46 6 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 29 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x122894)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xc214424811) (leaf 0x129e4c496)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x154878)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe5dc4250)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x14968b288)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x112e1e26a)) (leaf 0x1d63346588b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xdb5af35c)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1346614c0)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x108609264)) (leaf 0x2023045e841)) (.fork (leaf 0x1f21e42c839) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf15db256)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x161ebc296)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11e635468)) (leaf 0x1aa34c49853)) (.fork (leaf 0x11318d) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 34 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 28 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 12 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 25 2 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 50 6 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 31 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc758730c)) (leaf 0x13225c43817)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x122e3e272)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf55e3258)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x16ced229c)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xdedb636a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13ae6e280)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x10be10266)) (leaf 0x19231442845)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1e23b4688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xd3da0246)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0xea15429815) (leaf 0x12de54278)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xff5f725e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1578fe)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xe9dcc252)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x14785e)) (leaf 0x10d1f7))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x11662526c)) (leaf 0x19a3144684d)) (.fork (leaf 0x1922a444885) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 6 5 (by decide))⟩,(up h 75 [76, 67, 11] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 19 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 13 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 26 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 10 2 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 35 7 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 46 0 (by decide))⟩,(bitC h 58 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 29 2 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xce595242)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc214427849) (leaf 0x128e4a492)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xfa5ed25c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x108a0f) (leaf 0x153876)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xe45c124e)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x10aa13) (leaf 0x146685286)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11161b268)) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x12581a)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x13365f4bc)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x106605262)) (leaf 0x1822fc5e841)) (.fork (leaf 0x1f21e43a859) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xf05d9256)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x15e6b5294)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x11d633270)) (leaf 0x1e234464851)) (.fork (leaf 0x15a2344280d) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 34 4 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 21 2 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 14 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 42 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 24 5 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 49 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 31 2 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xcad8e240)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x125e44274)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xf7de83ce)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x173ee02a0)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe0dba372)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1428d4)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x10de14426)) (leaf 0x1ce33c63847)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0xd65a5348)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1306594b0)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1035ff260)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x2b5)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xecdd23a2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x156ea6290)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x119e2c26e)) (leaf 0x1e2344678cd)) (.fork (leaf 0x19a2744688b) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 7 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 20 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 55 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 13 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(prev h 10 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 36 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(start h 2 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 17 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 47 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 30 2 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd1d9c244)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13c8c8)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xfc5f13e0)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x181efc5f6)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xe75c7250)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x14c69128a)) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x113e2043e)) (leaf 0x1ba344668cb)) (.fork (leaf 0x12e23c44887) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xdc5b1360)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13f8ce)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x10960b414)) (leaf 0x400608be1782e050040)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12c828)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x165ec4298)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0x11f63746c)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1a62cc4b893) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 9 5 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 15 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 44 5 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 25 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(prev h 31 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc6585308)) (leaf 0x13225c49817)) (.fork (.fork (leaf 0x19216424809) (leaf 0x121e3c272)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf4de2258)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14e8ec)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0xde5b524c)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1408d0)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x10ae0e41a)) (leaf 0x19a32462885)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1a2334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x123816)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x12d653278)) (leaf 0x1151dd))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xfe5f525e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1887092ac)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xe8dca252)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x15069928c)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x115623444)) (leaf 0x1a23344684d)) (.fork (leaf 0x15226444887) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 6 3 (by decide))⟩,(up h 75 [76, 73, 11] (by decide))⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 19 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 13 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 35 6 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 16 2 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xcd593242)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x128649490)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12e82c)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x17a6ed2a4)) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe35bf24e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x145683286)) (leaf 0x2023c4768d1))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x110619268)) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xd95ab248)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e8cc)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x105603404)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x63e)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x12b8a6)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x14a864)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x138840)) (leaf 0x1e2384688c9)) (.fork (leaf 0x13a2344280d) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 8 3 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 34 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 42 5 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 24 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(finish h)⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xc9d8c240)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x124e42482)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf75e73cc)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x150870)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe05b9370)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13f6774ec)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10d613424)) (leaf 0x1131c5)) (.fork (leaf 0xfa1ec3685d) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xd5da4346)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12fe584ae)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1025fd260)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x18ff1862e)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xec5d1254)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xea19431825) (leaf 0x1546a1540)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x13783e)) (leaf 0x1be33c6388f)) (.fork (leaf 0x15626c4788b) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 7 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 33 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 20 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 13 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 10 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 36 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 17 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 46 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xd0d9a244)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12a64d498)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xfbdf03de)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1816fb2a8)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe65c5250)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x14585a)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11361f43c)) (leaf 0x19a32c4584b)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xdbdb035e)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x134e624c2)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x108e0a412)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf1ddc3b6)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x10a169) (leaf 0x14c8e8)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x11ee3646a)) (leaf 0x1ae34c49853)) (.fork (leaf 0x1a22444788d) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 34 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 15 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 28 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 12 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 25 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 18 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 31 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xc8589310)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13a844)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x12d82a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14f8ee)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0xdf5b736c)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13be70280)) (leaf 0x3d83f0768ea1c83305606c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x10c611420)) (leaf 0x1aa33462885)) (.fork (leaf 0xfe1ec3583b) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xd45a1340)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13d84a)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1005f925e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x18c7112ae)) (leaf 0x15a2ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xeadce252)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x15369f28e)) (leaf 0x1161f7))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x11762726c)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1922a44c889) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(prev h 13 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 39 7 (by decide))⟩,(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 26 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 10 3 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(inc h 22 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 29 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0xcf597242)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12964b494)) (leaf 0x1151d9))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xfadee3da)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x17def42a6)) (leaf 0x3a05406805)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1288a0)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x1448d8)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13583a)) (leaf 0x1b63346588b)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xdadae24a)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x109159) (leaf 0x133e604be)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x107607262)) (leaf 0x2023045f841)) (.fork (leaf 0xf21a42c839) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xf0dda256)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14b866)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x11de34466)) (leaf 0x1ae35469853)) (.fork (leaf 0x15a2744680d) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 34 5 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 21 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 12 2 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 24 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 50 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 31 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xcbd90240)) (leaf 0x3605c0a013225044018)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x126e46274)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xf85e93d0)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x176ee62a2)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x12789e)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x14267d284)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x10e615428)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xd75a7248)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x130e5a4b2)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x131832)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x2b9)) (leaf 0xf21a42c849)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xeddd4254)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x157ea8290)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11ae2e26e)) (leaf 0x1e2344668c9)) (.fork (leaf 0x15a2744888d) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 7 7 (by decide))⟩,(low h 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 20 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 56 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 26 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 11 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 36 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(start h 4 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 17 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 47 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xd259d244)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12c651278)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xfcdf23e2)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x108175) (leaf 0x1558fa)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xe7dc8250)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x14d69328a)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x114621440)) (leaf 0x1da334658c5)) (.fork (leaf 0x14e23c43883) (leaf 0xb8d6a2d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xdcdb2362)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13766727e)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x109e0c416)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf3de0258)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14d8ea)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x11fe3846e)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1a62cc4d893) (leaf 0xc458123c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 9 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 21 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 44 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 12 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 25 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 31 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc5d84306)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1921a428849) (leaf 0x12163b272)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xf45e13c0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14e86c)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a812) (leaf 0x12689c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x140850)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x10ae0e264)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1f43d83b) (leaf 0x1822fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0xd2d9e33a)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12ce524a2)) (leaf 0x3b83f0700dd1b43506605c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xfddf425e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1568fc)) (leaf 0x16e25c1b817)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1298a2)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x14fe9828c)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x11562326a)) (leaf 0x1a23346288d)) (.fork (leaf 0x18e25c47887) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 6 2 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 19 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 26, 42, 74] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 35 5 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 22 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xccd92242)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x128649276)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xf95eb3d4)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x1528f4)) (leaf 0x1201c02803)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0xe2dbe24e)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1438d6)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10fe18268)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xd8daa248)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x13e84c)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x105603262)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xf21d434839) (leaf 0x2bf)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x12b826)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x15b6af55c)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x11c63126e)) (leaf 0x1e234466851)) (.fork (leaf 0x19a27446885) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 8 2 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 20 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(inc h 14 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 27 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(start h 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 48 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xc958b240)) (leaf 0x115197)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x124e42274)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xf75e725a)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1706d95b0)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xe05b924c)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x13ee764ea)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x10d613266)) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd55a3344)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12fe5827a)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x101dfc260)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x18ff182b0)) (leaf 0xf21dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x12a8a4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xea19431845) (leaf 0x1546a128e)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x118e2a26c)) (leaf 0x1de3446788f)) (.fork (leaf 0x15623c4688b) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 7 2 (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 54 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 40 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 26 5 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 10 5 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [27, 28, 59, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 46 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xd0599244)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12a64d276)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfbdf025c)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x1548f8)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe5dc4386)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x149e8c288)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11361f26a)) (leaf 0x1d63346584b)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xdbdb024a)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x108e0a264)) (leaf 0x20230450841)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1b23244c889)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xf15db3b4)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x107169) (leaf 0x1626bd296)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x11ee36270)) (leaf 0x1b635c69853)) (.fork (leaf 0x11e22c4380f) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 9 2 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 15 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 28 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 12 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 25 3 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 18 5 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc7d8830e)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12363f272)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xf5de4258)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14f86e)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xdf5b724c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13b66f280)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x10c611266)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd45a1246)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12de544a6)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0xffdf825e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x18bf102ae)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xea5cd252)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1478de)) (leaf 0x1141f7))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x116e2626c)) (leaf 0x1da3344684d)) (.fork (leaf 0x15226448889) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 6 6 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 10 3 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 35 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 46 1 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xced96242)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x12964b276)) (leaf 0x3b03e0700d91ac35064058))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xfadee25c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x10c16f) (leaf 0x1538f6)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x128820)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x144858)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x111e1c268)) (leaf 0x1d636c668cb)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x12589a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x133e6027c)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x106e06262)) (leaf 0x1822fc50841)) (.fork (leaf 0x1f21e43a839) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xf05d93b0)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x15eeb6294)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11de34270)) (leaf 0x1e238468891)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 34 5 (by decide))⟩,(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 18 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 49 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xcb58f240)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x126645274)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xf85e925a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x151872)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x12781e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x141e7c284)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x10e615266)) (leaf 0x1ce35c63847)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x124818)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x130e5a27a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x103e00260)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x2b7)) (leaf 0xc216428849)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xed5d3254)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1576a7290)) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x11a62d26e)) (leaf 0x1e2384688cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 7 6 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(start h 3 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 17 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xd1d9c336)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12be50278)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xfcdf225c)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x15587a)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xe75c738c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x14ce9228a)) (leaf 0x10e1f5))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x11462126a)) (leaf 0x1a23346588d)) (.fork (leaf 0x14e23c44887) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xdcdb224a)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x136e6627e)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x109e0c264)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1822f45089d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xf35df258)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x14d86a)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x11fe38270)) (leaf 0x1b2354698c5)) (.fork (leaf 0x1a626c49883) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 9 5 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 44 6 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 38 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 25 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 19 2 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc6d8630a)) (leaf 0x13e2644b817)) (.fork (.fork (leaf 0x1921a424809) (leaf 0x12263d272)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf4de23c2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x16c6d129c)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xdedb624c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13a66d280)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1338b6)) (leaf 0x19a32462845)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1c2364688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x123896)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xea15429845) (leaf 0x12d6534a4)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xfedf625e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x188f0a2ac)) (leaf 0xc21741081d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xe95cb252)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x150e9a28c)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x13683c)) (leaf 0x1da3346288d)) (.fork (leaf 0x15226444885) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 6 4 (by decide))⟩,(up h 75 [76, 79, 11] (by decide))⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 19 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 13 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 39 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 35 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 45 7 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xcdd94242)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x128e4a276)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x12e8ac)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x10716f) (leaf 0x17aeee2a4)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xe3dc024e)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x145e84286)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x110e1a268)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1ec3785f) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd9dac248)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x13365f27c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x105e04262)) (leaf 0x118a2f)) (.fork (leaf 0xf21d42c839) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xefdd8256)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x14a8e4)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x1388c0)) (leaf 0x1e234464891)) (.fork (leaf 0x19a2b446885) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 8 4 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 42 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 11 7 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(inc h 24 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 18 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xca58d240)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x125643274)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xf7de825a)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x10c16d) (leaf 0x1736df2a0)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe0dba24c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x142854)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10de14266)) (leaf 0x1ce32463847)) (.fork (leaf 0xfa1d43685d) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0xd65a5246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13065927a)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x102dfe260)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x2b3)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xecdd2254)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1488e0)) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1378be)) (leaf 0x1de37c6788f)) (.fork (leaf 0x15a2744688b) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 55 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 10 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(start h 1 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 17 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xd159b244)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x13c848)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xfc5f125c)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x181efc2a8)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe6dc6250)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc217428821) (leaf 0x1458da)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x113e2026a)) (leaf 0x1a2334658c5)) (.fork (leaf 0x3105209411822042804) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xdc5b124a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13f84e)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x10960b264)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf25dd3b8)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1656c3298)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x11f637270)) (leaf 0x1b634c49853)) (.fork (leaf 0x1a626c4b893) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 21 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 15 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 12 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 25 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 18 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x120810)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13a8c4)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12d8aa)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x16fed829e)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xdfdb824c)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13be704de)) (leaf 0x10e1ed))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10ce12266)) (leaf 0x1aa33462845)) (.fork (leaf 0x102a03) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xd4da2246)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13d8ca)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1308b0)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x18c711620)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0xeb5cf252)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x153ea028e)) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x117e2826c)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15226444809) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 54 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 13 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(inc h 16 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 46 6 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(inc h 29 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x122814)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x129e4c276)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x17e6f52a6)) (leaf 0x5a09406805)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe55c3250)) (leaf 0x1171a7)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x148e8a288)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1358ba)) (leaf 0x1b63346584b)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xdb5af24a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13466127c)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x132834)) (leaf 0x1822f450841)) (.fork (leaf 0x1f21e434839) (leaf 0xf21d434865)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xf0dda3b2)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14b8e6)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11e635270)) (leaf 0x1b635469853)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 15 2 (by decide))⟩,(bitC h 18 1 5 (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 12 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 18 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 50 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x121812)) (leaf 0x3605c0a013225844018)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13b846)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xf8dea25a)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1776e72a2)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe1dbc24e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x142e7e284)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x1348b8)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xd7da8248)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x13165b27a)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1318b2)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x2bb)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xee5d5254)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x157ea854e)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x11b62f26e)) (leaf 0x1e2384688cd)) (.fork (leaf 0x19a2744888d) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 56 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 14 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 41 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 11 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(start h 5 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 17 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 47 7 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xd259d338)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12c6514a0)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x12f82e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x10a175) (leaf 0x184f022aa)) (leaf 0x3a06c0a813)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe7dc838e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x14685c)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x114e2226a)) (leaf 0x19a32c6288d)) (.fork (leaf 0x18e23c43883) (leaf 0xb956b2d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xdd5b3364)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x137e6827e)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x10a60d264)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xfe1f43d86b) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf3de03be)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x168eca29a)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x19216424845) (leaf 0x139842)) (leaf 0x1ba354698c5)) (.fork (leaf 0x1a62cc49883) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 9 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 35 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 45 0 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 25 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 19 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 100] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x341467987f49a0b1fb43f78cfd99fa1bf41f283ed0df2014437f4cfd809a015437c83e90dfd340667c8d01119d33e64608cd11185340667f8cfb10b634044328855106220e2680ccc91a0233cc67b8cc719f62dbc45e885b117e229c681889310f633e43fa880719fa205c413883a9a0722b445588810e92220a67eccf319ee331c5b7887b10fa218c4298cf90fea201c40b8827106220da67cc86b10d222b445587ed0fde029422186fc9a03332468088a89993226c664889c9a03340467d8cff112e22644408883106220e442a8cf110f633d6434874510d533c642d886499ff33ec67f883e99f733ec5b7882899f733ec663881899f733dc67d88089a0333cc6804cf799e633dc3fb4cf399e633143f14cf399e6330c67787cd0f9e1f143e387b70f461e74395879e9a03340467b8cfb19fe2dbc663887f10b621943fb8809103220a441f8855106220e267fccff16de20aa67fccff198e206a67fccfb19fe202a67dccf719f61fea67bccf7198a1f9267bccf319ee1f4a679ccc319e61ee2661c7b119861eca680cd0110b6219a680cd0119f633fc5b78cc7198a215c42c884719e21f943fd880b103620ac418883c99e333dc67987d10fa61f1c3dc8c2b0f6534066808b6f198e33fc67d8cc519ee33cc6778841108620bc415881b10161fe43fd87ed0fca1f443e987c50f7600743ce87a299f7331467d87e6998b1f6c66287dc9a032dbc680882c96df207c66788209a03331c680881c998f203c66388109a0333fc680880c99ff33fc67d87fd0ffe1fb43f387db16de1f72680cd0119fe2002680cd0119e21faa680cd0119ea1f62680cd0119f21f0a680cd0119fa1eba680cb6316c21e6a67fccf119f61fa2678ccf519e21f5a67accf919ea1f0267cccfd19f21eb267ecb6116be1e6267dccf119ee1f52678ccf519e21efa67accf919ea1eaa67ccb5f16ba1e5a67bccf119e61ef2678ccf519e21ea267acb5d16b61e52679ccf119de1e9a678cb5b16b21e4a677cb5916ae1e42675cceb163d33b658e8ceb8e1a2c6a66fccdf141533a666f8a0899cf337c5034ce599be2812671ccdf140533865008cdf8e0a27fa66ec0090eda002a66dc0090ed6002a66cc0090ed2002a66bc0050ece001a66ac0050eca001a669c0050ec6001a668c0090e96002a667c0050e82001a666c0010e7a000a665c0010e76000a664c0010e72000a663c0010e6e000a662c0010e6a000a661c0010e66000a660c70f0e0e1c8265fc70d0e0a1c7a65ec7070e1e1c7265dc7050e1a1c6a65cc67b001532de33c800a996b19dc0054cb38cea002a658c671001532be337800a995b19b40054cab8cd6002a654c6690015329e333800a994b198c0054ca38cc2002a650c65f0015327e32e800a993b002c32d80089937002c32c80089933002c32b8008992f002c32a8008992b002c32980089927002c3288008992318cc0034c8f8c62001a646c62f000d322e30680069913182c0034c878c12001a642c607000d320e3028006990318040034c7f8bfe001a63ec5fd000d31ee2fd800698f317e40034c77800e17dc0024c75800e17d40024c73800e17cc0024c71800e17c40024c6f800e17bc0024c6d800e17b40024c6b8bae000a634c5d50005319e2e9800298cb138c0014c6389c2000a630c4df0005317e26e800298bb136c0014c5b890a002a62cc4830015315e240800a98ab11fc0054c5388fa002a628c4690005313e2338002989b11940014c4b88c6000a624c3ff000d311e1fe8006988b0fec0034c4387f2001a620c3f7000d30fe1fa8002987b000c1f9800098770f540014c3987a6000a61bc3d1000530d61e1800298670f040014c31877e000a617c3bd000530b61dd800298570ee40014c29860a0022613c30300113096180800898470bfc0044c2185fa002260fc2fb0011307617c800898370bdc0044c1985d6002260bc2e900113056173800898270b940044c1185c60022607c2e10011303616f800898170b740044c0985b60022603c2d90011301616a800898070b4c0044c0185a200225ffc2cf00112ff6166800897f70b2c0044bf980120b240054bf780120b1c0054bf580120b140054bf384fa00125f8c27b00092fbe13c800497db09dc0024beb84ea00125f4c27300092f9e138800497cb09bc0024be384b600125f0c25900092f7e12b800497bb09540024bdb84a600125ecc25100092f5e127800497ab09340024bd3849200125e8c24700092f3e1228004979b090c0024bcb848200125e4c23f00092f1e11e8004978b001411d80069787001411c80069783001411b8006977f001411a8006977b00141198006977708940004bb9844600025dbc22100012ed60a08000976704fc0004bb1827a00025d7c13b00012eb606f8008975703740044ba981b600225d3c0d900112e9606b8008974703540044ba181a600225cfc0bd00012e7605d8000973702e40004b9980ee00125cbc07500092e560398004972701c40024b9180de00125c7c06d00092e360358004971701a40024b8980ce00125c3c06500012e160318000970701840004b818002017c0014b7f800201740014b7d8002016c0014b7b800201640014b798002015c0014b77808200025bac03f00012dce01e800096e300ec0004b6f807200025b6c03300012dae018800096d300bc0004b67805a) (q (ReplayFast.packedGroup 6 0x3b8e1d487149dc302041254edf91c6129c4724edd89461c62755c6ff1d5604da76dc72d015d3b5e2278ed69db30a343894ed78e16112c2e887850b9d3b561db86f89da7082c3948d749da333146824ebd8dfa012475e4ecf84ce0aea766c3c7076d3b2e5068591141d3b2650f8a2103de07dc38b4ec78dfa1c0475080b1035206bc1c58b8f19753b16761827f05123a9c65d825d05793b0e15f82bb04c23a9a760c14f035d3afe201840b19793af603e8e349d7717443854eb99c6a01f437c4eb78e260e6c1d482be9d6b107c37d4eb38af61dec2bb4eb18e2609fc1cc4eaf88de1bf2756c3310e253aae37f872f02653aa6040807b1d4f0a6c14e8cba9d4b123c2814ea3879a12ca694cd29052202c2750c095012e32ea74fc70103522e5c0d64e9d87361c4a74dc34706e93a660a781610a153a5e2d385b10e313a560df855b0e013a4e23782911c693a46309861d19793a3e04d8dd519753a360b081949d1719fc6604e89842e1c2a743cba301fe346c3804e85896a03c4741c0f5197d3a0622f86fc9cff1bec1e68625083939f623786fd00920a440554dbd865a07946de4e4d9b060c4472686a69cf733f4024804f1c061c2a73cc7111b3a1ba273bc2190e1539c673887291a4139d66ce83471ce71ba43884e718df22e2c5ca80229cdf02d437e4e6d884a1bea735c3cd0df539a62f4822d0e11399e5c58b951a461bea732c19309e205843804e638dc21c42730c29d1b09397e70a8d8c9cbb178c3854e5b86ee1dbc1ba4e5986ea1c4272bc48b099d395627284eb1ca706ac3804da99b521c4a728c70b03d2085a727ccfd009638443854e4d8bbe1c2a725c0e701d21be4724c3c70965391e2a8857e9c8b0a441cc4e4386661acc3884e418e1608ac71fc1df042d38f65d18cbe9c771c540dc83471b0938e637f812f02722e8c6108cbe9c6f1b843884e3581561bf2719c2090e1138c637e845b0eee117a717c311073538b619883330a0538ae38983111c1938a62ae849f0a55389e21584350e3138960db81da9c471bf465e843108b5368624d8da09c430f5c1ee87189c3f1c4c198839c9c3b1c0c37b85749c371c4c198839e9c331c4c1c1839f0ec20e7270bc1b703b1385634d86951981384e389827f07020e72708c6ff0d0e133a707c17d0d66140a706c7130506378a705c48f0a15382627884e5032d381637c87311c09381e1d087129c0b009437c4e038dfa18f423a84549bf737ec5524df99bf22bc2700cdfb154d37fe6fd8aa89bfb37e45794dfb954233545514df995da336c5774df78372063a6fac71307160e726f9ccbd09d2142a6d6c4bf1b59379e0dc8de69be31c4c13f839d17da0b026f7c29b04fe0b026e0cdc1157137b66e08aba9bd7370455e4de995920a8c5654de7868e063a6f2c2890495378e1c0839a9bc306dc0eb4ddf99b20b5a6eec5410e01376e3208713052e1c2a6ecccd3065e092a6ebc20f0e11375621e809f0e01374e381846f0ae937463598dcf87321c4a6e6c3830735372e106870897ab1c545ea8bd7075d37261ce87129b8f1bfc269877d09a1371637f870b0d0e308418a4dc3820e0c2c0984dc1956a335c55b4dbf88f215d26c5c4c71b1536f617782d69b7706e40ee4c238756308c1d74db9829e06026dbc6e70e2136d624884871b671aa43538ca7196633026d8c6390c7e32f26d7c1b90e2936b625d8cc09b57011c0218716979f1c4c5e78da9865e0e626d3cc13197d36961f185cc9b47031c23986fc9b4312946604d9f836606fc6934d9d86a61c526cdc383073936661e684b29b2f0a4414686fd07d61c2a6cac6ff01da04ba6c9c3850e29364607f8107197d363e029870a9b1b0ec438a4d8b8992040c6608d8999b632fa6c3c26304be32ea6c2c3af0e29360e18986890dfd360624785029aff1c0c69485749afb03140648d7b8aea1c0a6bcc6f3018a1c0a6bbc6e50e2135d610887089ae72d545b24d7196a62d92666cccd150135be6668a7e9adb333453e4d6b999a29ea678ccf1129935a6678894a9acf33c44a44d6599e2251a6b1ccf11289358667889429a0334044704cf999f223326afccf91195357667c88c89ab733e44634d5999f22312664ccc9114d355e66488a49aab33244514d53999222826a8ccc9113d33fe67f88949a9f33fc4494cfb99f621e26a6ccfb10ed33de67b88509a9733dc4274d49906220d26a3c83110652dbe5b788249a8b2dbc4114cc7998e20526a1ccc7102533ce67988049a0b34143f94d419a0a1fc2662ccc50fc134fe66287de9987330c3db4d3d99861ed2677ccef0f4934ee67787a29a732d5c3c74d378e1e1b1a69ac70f0d7134ce38784f29a631c3419d4d2f8e0a07e2696c70d02cd34ae37c80210e46008a694c47b0df5349e2bd87029a4b14640ca4d23878e0f3c690c02b0df1347e1a38d1a9a3b1c041c180ff02ca06b268dc4e509e2065268cc5531a2f122c2814d158df60f3420e4d138e2a1c4c1ce82ad075d344624c84a11981343e0ec87029a1b0aec5ea82be9a171c1c37c870b03d6164a684c49d09523302683c70903be08ac1044ccd94ee333453c4cf1927e332c4a04cff99f621f467f8cf099f733dc67d8d0699ff33ec67f885499ef20c467b883699f733dc67d883a9a0f214c42d886299ef33dc5b7882699ef33dc663881699ef33cc67b880699e7) (ReplayFast.packedGroup 6 0x350e6a188d49ab7350c46c4d5f916e357a6aec8b51ab93bce7798d5a9ab322c46ad4d439a863562779cd431165355e4488d569ec7223c6ab4d55911a35526a9c88b1aa93bd677a8d529aa3221c6a94d439a86354277ac8891a87350c4364cc99a8621c267bccf71991352e6a58cc89a8721746a188489da3350c4264cc399863b426b8cb511ae134f63c58d3c9ec31e3469e4ceb99d63d82676cced1de933ae6758f6299db33b47794f6f9ede3daa78ecf1d1e353dbe7b78f6c9e3b3c747c64f6f9ede37f278ecf1d1bf13dbe5718f6e9e3b2b8478e4f759eea3dc27bbcf771ee53c867908f1e9eeb3dd46f54f779eee37b2790cf211b813dd67ba8ab29eef3ddc5584f219e422aba7bacf751bfd3dde7bb8e009e433c846fd4f75952a3dd27bbca931eed3c865488f2099c327a46704f7d9efa3d9a7bfcf7f1ef13e067c08f7a9f2b3e547c84f979f2e3c8a7c7cf8f13623e4a7ccc9891f3133c66788f689ad335a47c44d679ace3e2a6b2cd651f3d358e6b18fa09f473e8c4948d609ab322bc6ac4d51910a3542679ccf31a91350e6a18d4699e733cc5b74d439a863512679ccf3198d350e6a188031a821f2469f4d3d9a7a34e43d0502984d23d3438450279c861c4a6b9cb4f1ae62d245a54f039e061bfa73ec47b1cf93a4e23d8e929a5334a437e50258dc21c4268ac0cd1a293ec67d886fe9dc3334c7704eb987d63ae26deccd91b79391672287129c9f01247274e259c4a1c0a6dfcdbf0e0537966698de49b87370c37f502399fa0fba78acf150df13c1e78387109cb7396c3884eb39d661c0a810ce170e0538167028d209847308c38a501f835e1c0280ec1a90e01406e66880e0a0330eac38a50178af21c0a80ac4d50dfd404e26986fea02315f4381500f8aee1c0a806c53d0e01402e29f8700a01304c437f500784161c22802c3730e21400e22d86fca003009c37c4fff80461be27fec6e30e213fee2a187009ff3115c37e4ff799ae18d27facccf08013fce66d86729fe316843844fef875a1c527f6c1a70e013fae1d987149fd333643324d379b3a34da7f3c1350dfd3f9609c86fe9fc704bc37f4fe183b61c0a7efc37b0e213f761bc87109fb71b943884fd983aa1c0a7ebc1d90e053f561cf87129fa7135c37f4fd188b21bf27e7c4550df93f3622e86fc9f9702bc37e4fc9883a1bea7e3c0b10df93f1605986fc9f87086c3854fc1843a1c2a7dfc0ad0df93ef621186fa9f7700a437c4fb980421be27dbc59f0e113ed62d187089f6716743844c579972315a6c5c10d1b153ec6073812e9f5f1bac32586a69f5b334c3014fab8e220d1c7a84c579956315a7d4cda1096d3cfe22a8e8118f2323c79f4fa7897e1a0426c4fa589ca3992661ccc30f953e8e4a789509f43253c4a94f9f929e25527cec99f13453e6e4cf89a49f33267c4d04f97938e272a7cac9c713993e4e4e389c89e473c8c4ed4f919e4627727c7cf2313b13c867908a9a9e3f3c7c5614f1d9e3a2ba27c6caf515ed3c6e78d8afe9de73bcc5924ef59dea2cb278ccf19167d3e2e4a789569f13253c4ac4f87933e269a7c2c99f13513e0e4cf89aa9f03271c4e74f7f938e27427bec9c713a53dee79189de9ef33c8c4f04f779e422a727bacf21153d3dce78f8ac49ee33c7c5634f6f9e3a2baa7b6caf515f13dae78d8b009ed3253c4ad4f679e46278a7b2cf19168133e667c88de9ec73bcc5934f619dea2cba680cd0111ed3d7e37986ac9ebb130c25e8cc09eb71c4431186e69eb30c6418f8cbe9eaf1bfc0298311025d3d5675081aa9ea7123c24586f90dfe01246ca4f5186ee1c427a7c4b518a612ca7a6c6270df53ae637e8cfd07ce3ae27a5c48f1c913d261e583c50e313d1e37d84b50a3a10927a2ccfd0092115a7a1ccab19813d0609986fe9e7f311c65e4f3d833206cc0ed4c5798ae330279dc48f0916124c37c86ff009204c279ccc3f0df13cde2858e0b0916365437c4f358e2a3cce1c187009e6331046218ddc9e5f13942854f2d83be1c2a795c431087632f2794c0e302622eac0134c3f8e16013c7204c378df61bf422d8455186e313c61f8719078a109461984b49e4f33f41f083eb1c821be2792c381075d353e37c80210e4a009a67fc4cf0dfd34ee21086fa99df1bfc25d84d49a07056c0c04cc58df6107421286150c3e34166208cbc9993216c4304d019a0233e667c8cc919ee35245b78cc719e634146628cc30f961f1c3e283cf0df533266648cfb10b62182664ccc91176355c45c8d03111d330e6618cef1a721e343c58d3b0f3a1c9c3cf4cc9999233fc6a6886b10d2353c440874511053c8e38a89d703822752790ca9719a62a6278fcf1f0dfa2b041498abe9e3f2b046ed8abe9e3b2b9466c8ae69e372bec66e8afc9e331c4c59e8d9316753bce77987129e2f390c1cc4bcb8dfa02bc055873f05760afc6868bcb17de32ea78ac0270e5a0092789cd9d1b093c465068587141d3c3e008800d0e2d3c3624584b29e172f7c5ee818c9e131c0c06681d69e0f0dec3a983729e0b395c37f4f038916133a780c1d70e053bfe66b8cbc9dfb122c2854efb8886111475d4ef996922d3277bc0cd08ee1c0a77acb291b3a2caa779cb211c862c8a778c1ad0e013bbe21086fa9ddb07cc38b4eeb88a6113475d4e5d845e3972774c30f197d3b9e76782691cc53b96422840d108d))) (q (q (ReplayFast.packedGroup 6 0x1bf42a38f2b1c6143065868b0b06460c8438b50bf92ba05844af50bd949e293485285a90e3142ee5868e1516153cd62ac8f34a1730a7c11482c2a16f1c0407f815d203d3bb60f68eeca16b3ef4859c08f011232ea858ce5d0d4d42be0788e829e173c2c83e8cbaa00f123c8454c1981ea303460c84b5079e401a856c70b009e38fa83dd01519de41ea855c7110d5e398a854cffd195e12da853c86b013221a2852ca4f0b6a2932851ca2103ea287a850c193182e065a71fce3f0e152e865d08e82a11342243564eb99d72384284fcc0b1bad427672e86a69db7413435e509b9b4212d2832ccfd20c942466c5900a9b0f0aec15f8bed1b0d426625b8caf1fb539f623c846f0dfa0a4423d8e7d2132424484d86f91db6393c5f98e93171601fc82c8714a13739f41e384b2a12f1abc2c18fe8a1231c4484c90911cfa11e423786fd052211ec84b8d830de633fc67e8bcb1cba1a9a84bc711212239f423c846f0dfa0a4423d83130de6425a84cc5450e020e0c38a50978dfa422c35386f91cba01245e55091a12239f423786fd0522425c7168dcea12f151438083830e2942561a48e58a11f19f4660509399fa014c0249092a12311bc37e82910e22374484887010a8a39f48478e7d2115424e76a85850e1542461c18714a11f1be4727908e9c6f1c443128e36a11f3a4c846c07d0a052f8e5f18196a1170f1c25950898f121aa2843cecf0e1139f623c846f0dfa0a4423d848f09161be437f8edb1cfa2fcc03c807f210e416438a5087891e1be423786fd09161bfc23d847905220124248848717961c443798e5d20fe1a9c1898dd0a10b0b043ad82bea107187c65e50819b663ff2694c5dd0e153b6e23786fd052211ec76d8d28a0ff36cc739507d972e2e440c6507b897e330283cc1e319752db65b68716a0ef293c2d78a4ca0e328c4516902b20e141d675382c0a0e7102438c50619b1641825c4cb8f17120632838ca451482296c52b8f9f205f3e2c5458a89205e351456d8d489b1f363c37e506f8aaa3cd2836c6ad194e3ff2835c0f7197d363e72e85dd1b1e2f2a834ccfd09964022833c37f0e2941962658fe2a0c7155c79a506189ca3fea82fcca318ad417603c807f1975416e1a58f50a0b33a9c6c382c099e70f7c38c4ef39476295277aca3b14a133865098a2299cb284c5144f8f9f1e3392700ce0119c13c6e7c78ce09f3725cc7cd4f9992e63e627c6cf8d12c53e8e7d189629ee723f44894f1f91fa24626a1c8d711d1356e6ad88ee9ab3235c4774d519aa235627b4cf691a863dee7bd8e019c0237ae6f58f1f1ee63e367c68f6d9eda3c6c7b5cf6b1ab7356c77a8ef29a5311bc6944ef599923bd279ecf3d0e05330e6618cf29a97330c6a54cf7998633da818ccc320613da66618f689a87330c6a14f7b99863dea700ccc31c0137ae6618dea9e3f330c78f4f7399863dca7c6ccc31f193db66618f6c9e37330c78d4f6b99863daa6adccc31ab53bce6618ef29deb330c77a4ed199863b42664ccc3199140ce6619032a0af159c36750558c8e1912829c6470c5941463238412a09f1a7c2ca504d8d3e12b2825c69f07e1412637784f4a08f070c1a0504583860caa821c1c3062d4106154826ca07f0aa40fd503d8552034281dc32905e540e61948326a06f1bb436450358dda158267dc38f02d133de67b8cfaa06333dc439503399ee40ca6a5cd4b20613b46768886e99e733cc43750339da221d2818ccf310e933266798cc89ecb3d945a34d479a8e2d1a675cb1319d5331e5888cea9edf3dbc5844d499a922c227bacf75198d35866b08cc6a05f3dd4569502d9ac22b4a666ca6119993e865308fa0a057297c7d04d39946a292269fca3314913df651a8a4a99bf337c50e4f939f2628727c1cf831ef937fe6ff8f7c9ef33e0c7bc4d419bfe3de27b1c96d1305355e4b6898499e3248c6784f7192463dc2680cd01121535366a68d5699f733ec7b14ed19da2217a679ccf310bd34f63ce8d3c96df1e7c69e4f618f3e3d8278ecf1d160d3dde7bb8b6e998f3ddc56a4d459eee2b3a790cf2115992dbe7908ad099e733cc4254cf799e633da768ccf31da13d9659c8f649a8f2cdc7b24f19966a3c62675cb1919d533b658b8cec9edf2b7c7b74d4995ba3dba7baca8f1ee935865468f74999b29d46664fa194e633326b7ca711add3e7e5378d6e9adb29b46b64f8b94d635b26b5ca691ad53e265338d6a9ed33da45124d439a8628527b4cd431421337e4fe8cde9f2727ec66f4ce993f233a2791c9f719d1339e4fa8ce69f2327cc6734ce593e23392671c9ef19c93dee7bd8ce299c327ac6714d439a8633827bdcd4313d93df64e28f7c9ef3270c7be4f7f93823dfa7b3c9bf1efd3e064de8f809bf726ec7c04f9593723e527cbc9b71f2938067008f969f1f26cc7cb4d439a863e3a700cd4313693e0e4ce8f829bff266c7c14f8593323e126e0c9971f093e1e4ca8f869bdb264c7c34f9b93223e6a7cec98f1f3537ae6f58f9c9f33262c7ce4d439a863e626f5c98d1a87350c4b84f1f92ea350e6a189609ee7350c4b24cf1927633c27b8c93d19e135a649c8d689bf324dc6b44d67926a359a6fec9331acd35964988d649ac724bc6b24f8d9f1a358a7d1c92b1ac5350e6a18fa29f1b24b46a1cd4312213db648a8d439a8623ea78dc8ff1a87350c4734f6b91d6) (ReplayFast.packedGroup 6 0x6843568c572015475614886fb1cba0f348ea86210c9a3f228eac2bb1796474c1b386ff1fb2122c88151c59cba1bec8e28da308f211bc2b786fd0e260a4473e8bcb1d3a33f46c191d31e093bfe2028efea3a71bf41e68bcb2127012437c848f212547368e68e6e9b7706746dd51d18e22097c1a28e58a39f0a34188915ea38b1bec72e83cd238a1c4c7e48f4d0f0e0aec14685dd0e1547361458ea09dff103c77f90b2a3971c443128e62a393192415d51c79f561c52890c3470e293ba61848ee8a38b471437f848b0df60f3425951c583a61bec1e685dd0e1647141888712a387470c7e751c5a38a448425951c5891612ca8e1d1b11d0147062bf915503b93f466d88fd0984b15a46288cff202a30e438c4ba3974630928dfc3651cc546f638a871306fe363460d8fd49c0f1c4c1bf83071c0d357e2f485e5057533c61ce87129ed31c4c1bf83091c0d447e389906f1b9146de7f291b71fc540be14d82c0a31739742ef82baa31346248c5902ea0e346248c590709eef462c7bb5187a30e447c7b44f7ba30e447c7bd4deba30e447c6f54f6da23e461c7b64f6ba30e447c7b54d019a0233c27b8cd011ee1330e88f8cc29a97447c6a54ed1a23e3b42664d11f199140ce88f90329ab7447c6ad4d59a30e356267bccf71abd40c688f90309ac3462c6b04f75a3163dd27b7d1891edd350e8c38d429a9346246a44f1da3123c72816d18b205935168c58d449e43462c7904e01a23e461c7004f8da23e461c7c651bba30e236a8dcd18711b933e667c88f4a36f30845d48cbea36b179488451b3806e12ca771c6f10de60b047718fd6a21317a42ee9109057546c66208c8f197946be2728e0aa35b070438a51ab9c86364c6e451538e1216148a951a98d4e328483f51a786261ab28d2c6fd1e56400a8afd15f0e25468e02582951c6946866ce8d8ca33f16b42d287189b4f0e041d14c25984a369a8cec48b1b29466e247850ca3331a2c7f451978dfa3f343bc8fcea32b1bec1e38fc8a32733f41f58fe2a323079c2c38708a0d703ec835518f949e16cc5264b7386fe32fa695cfff1a562dcc38b4d4d8df60f1c20e4cf58b023eb26c3c6fd0e26141c28184e520ca1c047e783831bb63a725ddcf891ad63bd68c68ef496cf2d9c5dd87169cd339a42f280c51b0d340667c88f91a0133de88f8cf71106220467a8d4ca31b298c8918a64a3172aac8148aaca3132c148b08b0299f333e48c3c8d10926234a88fc6fb0f8e0f3c3e24d4da0623532872d0e5223e1c2263fcc7f1da946161e68fc8a2fb0f1c24684b2a2bf0cc46e74d8ba1c6362c3804ead8eba3f728bfc7131b260a5474e4f438cfa3d0c84451818c4a46028c1d18322fe01f437c86fb078e3ab43889027096638dc7318f4f19421c2483f915f22f945fe37d916122fe1a1c389870b22de0cc472187111c6e1c24731915f8c4618a48af517fa2fe460e8b08e44a303188c314915f0e1145fe37d8ead0dfe1c448138e371cc6392c38486230c52457c38587890d061c4c83f833905223d3c1e386f9009202dc73390750e2945f63c4870a9b1f17946c7517b908a42cc42351798e26364c7ea4e3f9c7e1c2a8bbc0e5030145d650681e7141d3d567aa8700a2e7149c8838194a2e3021c0458cba9c7f012c71f516f8e260a546e7516d82221c028b5cea1203945a61b48e62a067216c8195167879e0f1c8b2c6f903be3ee27e1cd09096d39de73b87571f85458e38982911b9d45866c18712a2bf08ac14782baa2bb0f343844c498cfa1c2a622cc45189237728adccd1198145663808dad1ff5455e88a900aa2ab070438a515387923eca8a8c1e10e11453e2a28700a29b13bc283514b87c2125467f51498dfe013c7d8514798ae12da8a2c6fd07c23f3a8a1cc7d190a3caa8a0cf591b193ca637c8f290dfd42561769094a27f0bb41a18e58a1d71c040ae90eaa0a7414c35f513d9dda3b4a89dc1071de144e65108759143d44de50681eb141d44d629b890ea2671c0c898c1b91fad44be0d98fd6a25b121c285512b90d610f443450e99f2e245c8748f9ca253259c4bb512791ca441c47150e9a1d225da6c5c90f1b1624326e1d0091b8603fc65f512595922b2c15382a51975448e527875f1499448624784930df2013c7f1511f941a1624507511d91ca3424471511b944207c450f51199d423f2a6c4cd891eb9445e6038c25197d445671a8745016d444e1768cbea2233a847f6510f8922121c660510d9616331a885ccd11eb1441621f9104a2130a3c38551079a123374857502f99ca290c52e8f9f19c228fc52c902ea20b3a3c2198cd51979307e60f8fc0a20733f40948cfea20312dc62b9014a1ff3cac80550fd9d1e394a87dc56520ae34da87ccc43190a32f287bc6c1198143d630786171e5543ce5868f59161543c621f8433197943be25b8771096943b6380815521d703fc77850e188524382874cd6312cd439e21684370e31439650681e1141d438e4878109121943862178718a1bf077c0278fb8a1bb139c2438508a1b73cac3808159188e394c21f8cbc9dbb127c76e4e8d9a363a3438050d98992131c6604ed39da61c2286bc6fd07c23f3a86accfd014e1bf46ed8fcea1a70f3c7e450d18e2a070480c50cf9cca43360e08714a197243c7ae890ca1932e6c0468716a18f074c6bd50c58dfa151c7958e80a187)) (q (ReplayFast.packedGroup 6 0x33f492b525f8dfe0fac708525d82ae060292dcc3b1d0149666328718a4af376c0548fcea4ab36447f252539bb649466cb82911f9d493e8b0868724861c2a926cef117e6407a925ca39227228da924d0af032d491e72e86a6a48b49143895243a4861c4a8bcd16122f149161889243851a373a920c71323561d848bc523f9b4615ac91ed1551fad48ee2598d992455416e388825f20b548e62c886f8a46706046bcc0811af1368e6d186faa42f409c90b870324661bea913d161244d48de1c08714a46b2e9465f52338e2611bc37e82911cfa3722918cd970dfd48be3858e970d461a4475d83d90e3148a60cc9130a42f485c914819922621c52916c713235637241c19158a457459c3845229a04e488437d52278bbe1a9a912cd290d4d488e188870aa4431c4c73e871308de1bf490fc2911b91382637e8ddb234946e637d861508163ef2675d0191fde0d3c5b94ee78eb63b9a76ac2b51da9476e5c591da9e3b3c746754cf999f2242267bccf72371485e6d186fa98f70a643894da388f6368c3814eb99d721bfa8b9cd9d22e53d0e3418f429b87370c37f4f0b97de3c2a83dd07b0dfd3cfe79f86fca3e347c438a51fba3f61bf28fcd1f90df9385e70b8702a3bb477437d5215879a1bea8a5d14b0dfd44fe89f8710a163458485851bfa04e46fa834c49320d1419624990649d9b1ac47d6521b8df6486c38887130e161c0c249861f1d9a1ac428185050a961c040b08fdb0e2a36740db83832422361408f81171d3a0ab47804ecd8926039c7664ef7870e0e8a90dc70324361bec77b92150e26124c3858d991d9a1c2463d84b3096e392c07580e31f7a485c1768cbf0612382428185050a961c040d98107071248760b08ef09c13337437d8ecd018a3bdc31f8cd30d6e1ad47ea8eb11a12309c1c490b30e02152c8cb850b07d638240e48eaaa43748543818fd703721c5290cc58b1fd1483613f8e9d17da0b0290bd217197e483407386f9078e1bea906c70904ce1c4c1848703092648343808389020e3f54721850502c206cc77852178e12099c38984930e16485c38086fb1d9a039c906d20d0a961ac428152178e12099c90a870b242e1bec90a87130e061c2c31f8493079e3b340738c7b24321ac4282850302c2152c9088714a433401472c8e43182a3eb42c78dcaa42f1c0c249811f022e041407c8fd91fc21bec0d08e9d1daa3b3290ac19d0e05484e30f8fac9dab1c2406080cb056e44f2908c701036e0e0c7784ecd8df20f8c7664c7b98f6124c38586fb24221be41e38ed4a4231bec30f87090e2640a463e849301ce03ac07185050a06152c38081610e021c0c0d98fe1022e3bc41c49095197d483e2f186aaa3cf3e2c8f34ed58df20f8c76a520d8a9638b4783520b87123f52904cc0d197d481e2a58f2ea11f1a0c8474ecd8b1a3b328f6ca3d147e47b451c520596622d0c6a34eb38e061bcc7594da58bba3692901cc831ce5480637d8e91230947c60de91f0a3ff3fbc3aa8feaa3fb0e3465f51fb87c63f3a788d1371e221c2a8fcc46f1f9d47de0e08714a3eb11e47e44d838df60f346c1510ba21638528f9c715038236128f8c3471b1947be6ce835f1b6d47b651b913919c147ae14f87169fe33fc43c28fb696e32dc438b51e999fa014c67f51e795123dd28f2cd6f1eea2a248f1cf8b1ada463452951e18d823ff28efccff0e9a13628eec46f1f91435e37e846f21ad369638585851b492e465c88cba982723e44804c539946314c6604c17982e304c6c651db8df2024c5ca80910e2e00d46904dd5a062352c6ea917aa3b30cd4131828703d23b828d1c86b10d244ac74787009bab21ac6ea8868a1232b648eacf1d161d46ee37c8b6f00323d826aecd5d237539a60f586f8a2ff26bc29d89aca083243c260890c9eeb2a2c7ba8d452081475e5108597143d46d6276850aa1cb189437d5137a26e439437c4d7980f632ea820cadb1a9142fe4ae895f217e13c43804c03898204543804d0f89da142275bc3111b9d2e5e5cb91c51cba1bec1e687130522179406285dd0e1612cc389848b0dfe0c4438a8dcf1d6e05ec6874e3f802e1be2846cadb19d62b6478e51098b563fda8e9d0af11c53d3662e90149b071bec2388fc8972f1c4c5cb86fb1cba03146c18291079a0aec7a691d308a23f228e9ce5d052203146c186fb079a474c37f877d0965360e37d83cd0c4219347e44b978e260a4437d8e5d079a2e5c7218dcf1b0634a437f848b0bca33fc062910919fa3d345e5844d1f9134a61888d28972f1c4c14886fb1cba360437c8b970e22472c31285dd0e16012c8468dcf1ca238fc7448c031a620cfc82085e51af246d4686826a972f2e5c2ee870a972f2e5c8eb87130522423474e917f211a360437c804b065a0cbc14891c50bca1a947348bc300f2031488491d5016e44541b38d191d423f5c28186ff0e02455424890911e7542366c086f906221bfc2458d19211a468a5cbcd810df21c4c1488dcf1b92177438583110dfe39a468c8079234703148d151d78e260a448eb8d831d3a2e5c2ee870a972f1bec6c086f90522012c19683cd0a0632842f28e69096a01e40629109016e3d341b383570a0e3bbc5c88b970a2e441c0c851d78df61c4c14891c5079a03148ea8d190a061bfc24885dd236a1c2c7a6836706223f247eb8f3b1d3a45fc2239155096a) (ReplayFast.packedGroup 6 0x1bf47ad8703018a3d6c0bd8e16a4ef188c81486250e120a3493b4b9f973e3d6c0bd8ee6973f2e7c3858f5b0e060cc4388817b02e205f419c817f1c86368c61086fb232a434c37c8fbd1cfe1c248b28cfd009e1bfc2a9848b0a1a3f6c38a8d9d0a3606e49378cff22c24332610c6fb173e1c2c7ad870306621c4487287091c860cdc0bf833902fa05c40bd8c211b4603148c18553228a1be40ef848b248e188c814861f1f9e400c28691a519fa0a3406080cb1b6e08ac3808fc107220b0c5dc8fed21b606d469551838e224394384870b0dfe0c4437d828d2306123c8cd4c218e061c4487287090e16376c61084fd0aa61bfc18891830df6466e1e384b298431c449238c791bb6439438480c51b461c2c610919b19fa3d2c24583e10a1a1be48b280371cda145c25c4f4b8e224394384870b0dfe0c448c18f4b0df5460e61f86f8a3373cfc8e1850d2336122c37c86ff03be013c7dc80371cd93086388924718f2376c8728709018a368c3858c211e7e3a04286919b1e56122c37c86ff009e460a610cc791bb64394384870b19fa3084245923b0df530866d1870b0dfe0c448048fe3184207248b390a11c7a065a8b3c70b0df6459c77f8e6ca3071c2c37f831120123f8c5d78b870392308438091831b86123c85086f91736077c85682271a55491e30a86fa973f2e7c7ad8703018a3d6c0bd871522621c0a70bc70322621c525cfcf5b0e0605ec0b88b9f0aa6152c37f87011c2e491c6ed8f3d0e2a452638092110706046c74e51838e023ffc38a9211069e36426cfc30907123a7270bcda320421c52923cb9f0a961c042a986ff1eb61c0c198871102f605c419b92471f9a0f8c37c8e7f1e7a050c38a92111c2e06dc1c18d91020a046c74e82ad1daa301c7f75247973e152c2a986ff1eb605ec0b88339066e1c5438087032422385c0db83831c4a3644729811b1d1e3a741a682ad1b092e7e7ad870306621c440b8817d02fe390c5cf8e311cfe1c2438a924723f62f74909d213087610fc6cf52138df23f3c67e86fb198a00dc7dc81e72426460a5eec6fb0e2218547de8c8b1aed460e8d291831979491e38886fb0c7e47dc30a8db11e56460e2198d9f8e0206dc1c18e529dcf1c0c8988714a3ef3ef47ed8c8b236136ae38886f12343188c7314b9f9eb605ec38a8da322621c0a65cccb9196a3fea7adc3310e221bcc7ad4fed8e0244147f64b6b9b6233d2918c1970eaa06427e3c103197d43361c0827f1d3936de37e86250c2a1c2428692531e4e3cfa75ec1b92021419e31f8f2aa12f1a2c84b4fff832a42bc25b4d219a421ca47ff4f5b8662390c7ad8e629e5b1be47968fb899d70a7c6754f5b9eb6419c75e83310e2205ec0b8817d067205fc19b8e430df638dc30a90290c3e188c3848db71dfe43347e38da31afa48c43858e6d04560a348b382c319fa2e448628e529f8f1c4437d861f1dfe188c71b8709205239e40ca8fc716d61bec30f861508de374c2bf8e6d078e077437c8bb1006e2e7c8d08714973f0f1c37c846f23e62e7c38a8ea7053e2e4c6918e051b56430c38550cd9b6e0cc4388862320523af419c817f219a47dc773857e9b6f0cc4388862320523af46db90cd1b3e1c042ad857f08de1bf41489183248e0aea6dbc3311c863d6c0bd81711cf2064a918c6fd08de430c7188701220a394a8d0cef11ca62e8c5c883b49dcf11bc7e34f5b9eb61c241988e431c6e1bea7e3c6fd05223f1c5c882c0a18f458474e4f5b9eb6431c37d847908de1bf41488ee70576460c9234ee7a18e3d6c72186fb08de11e437e82911dcd3d6e8338ebd02e23d6c8d091550afd468677885550afd3d6e75e857f218e4554833855502e2394c3808f5b06621c4472191a10df6188c73151a18df61c5419b90671d7a46848f99085181e43bc6c89230a3433af419c8e43053a3a9c750809b1c62400c3858ddb04563b9c15d4f5ba18e419c75e833102e20ce4721857f22aa15547ad8e530e2a1c048d08d8d1fde36dc5ee8ea720523a8404d8e3120061c2c6ed92769eb745548d08f5b0df543be6ed829123f1431e1988ebd20ce390c8668da3218e39e42bf8d8d1ce6147c25b90ef0916121c24886f90dfe38548d3908922921c2a5c8cbef17be2e42833cebd20ce431c6d187151b2a41bc2bf50c79b46431a6cac3830e020dfc19887111d7a419c8668da3072205ec0b883371c8639e47318e73032a320c85790ef096e1bec37c848b1ea6365430f8cfd218943368669016a0cf3af483386fb1cfa46b42bf50678df60e4c73e817b06621c4475e857f20de419c0b883371c8639e47318e73032a188c81490af057612dc72e8db4a4ef08ac15d4ebd8a8a1c0475e83830e2949d6311902905813af62a287010a9e1bf42a686ff066205c419c817f1c8639cc6ce86fb05223af46d180c50e2a3a7493a80951d4e47cc80752759f7e49ce0908fec9d7b153c37e82910a9a1bfc75e90070df149c614e82c0a4df42d40c950879cba177c2ee90869a4f072c8d68d26a4db1c4c1c0827f1b9149ae0e59269a19a4042933cda3039a404280bcda3039a405a8fac6fb0c4647d273bc54f1af53fc67f887089853054c7534c218e1630846148e76a4cb099c38483cd0df533ce1ec8cf2a44b458491251cfa39e1c4a63dce2d0e25376e6ed8c7b0df9498e37d8ebf1f7949866d88fcea4af)))) (q (q (ReplayFast.packedGroup 6 0x1aaa6adcfed146229147d090bf12de41c452d8a171f3e338c7ba8f9715123e747c5897714ae259c5208d631456245c510890f1ab62432909cfed217e25bc47c8cf719f2220437e912b2062354c6ae88f3120a24847b88f630a96141c27289871a823e4c68c89271bf225ac4bf8dc11ece3c8c50d8d39123a37f44b4897b1bda37ec7c88a19146229147d08503092213b427792131aee459c87b8ff920e2296c8348a171f3e338c7ba8f9715123e747c5897714ae259c5208d631456245c510890f1ab732b486c52139fda28c45228fa109221bf42a590bf12de185420d8f2b197a12d47fc907720d241c452d8a171f3e338c7ba8f9715123e747c5897714ae259c5208d631456245c510890f196243627a2cfed14721c2437e854b1d4a1be48ba90bf12de23e44558cf719f2220489590311aa63574479890512423dc47b186fb0a0e13944c38d411f2634644938df912d625fc6e08f671e46286c69c8503092213b4277885b1bd22b5c7a2828d05121c2c5318ea722f6484c8dd8d5b1ed6240478f891d1ace358c4b4896712f625dc6f68f9d1bf63e5c7c88ce31432285c838907721ee32f430a8fda9e8b0a8c37e854b0df6140c248850709da13bc68c892710b61c2475286f922ea22ac47c8ad7147230fc9098f452052185420d82bb1b623cac65e84b51ff23fdc2d585c1198232ac9074f459fda1c2437e854b1d4a1be461f8a3922ea42fc4b788ab19ee33e4440912b2062354c6ae88f3120a24847b88f630a0e13944c38d411f2634644938df912d625fc6e08f671e46286c69c85030922124c27684ef10b637a456b8d7722ce43dc7a28db11916211c7778cc3096200dc6a888e51ab2304c6a1891d1e3e37f46b1896912ce25ec4bb8ded1f3a37ec7cb8f9119c6286450b907114c6077c115804f1a9e3b0a7a2cfed0e121be461f82a3147245d485f896f115633dc67c88810dfa44ac8188d531aba23cc48289211ee23d8c6a08f931bf225ac4bf8dc11ece3c8c50d8d390922124c2a58de915ae3fe47a2906916ee298c93e8dfd12d225ec6f68dfb1f2228645188a451f42296c7cf8f7515123e2c52b8a41145628846438cad197a442466050f7a0ee463c87b8cbca4fb246c48e890f1202132488e88ec96ef0a7c15086f903be08ac10f8ec316ee49f46a751679fda13944c384ed225640c46a98d5d217e25bc29b8f2b121e322c64386c11236211c5108cc11bfa330c517918f12d235445228a5b12f635646098ccd1bda245c6fd8d631f22259c50c897714563e745208f9714ae338c6b78a171eea289c5448a3d22cd484e7f690bf12de33dc67c88810dfa44ac8188d531aba23cc48289211ee23d8c27289871a823e4c6fc896b12fe37047b38f23143634e42a58de919a618fc30f8fad1d4e45ec8dd8d5b1ed6240478f891d1ace358c4b4896712f625dc6f68f9d1bf63e5c7c88ce31432285c5188a2d148a290452e8ccd24263fe429b890f1ee63e8c7cc8f1b19ca28f452c8d6f1eea2a247c58d6d2246298a909cfed0b7e17245278a6320e1363e37d86f90dfa1c545ee8d8f242630fc6d88e3120ce469421d8cfd19a6187c7d68cc51d4e163c01b8d4ea4271bec37c86fd1bb60a341448e091f9e400c3858ea718de187c7d68cfd24262e34662858f006e40026c7d0851bb60a347048fcf0e16187c7d68d770b86171c6ce86ab23ef385480c4d3b8de61c4c3a88f011e12031469d870107061c5269dc6fd0df6152c2838ea50a0613bc37c90651a7646740278e81033a1c2c6d8863f0c2a47da69dd0651ea63f3a93ec0350e2d424e37d8ea321261c4c6c9927d079a1c541c084b5033a1c44312848b0dfe345424786f91fb6124424383cd0e0232bc6608d3b0a8a1d4478050938e26364c0ce87110c4a49f438081cf038a3a8c1e684870916123c2488fdb096a1bfc37c87151b3a32bc6d58381198234ec2a586fd21260a447e58e351b1e2e2c03f905d1f923bbc753907519aa312c6198523203242145ec8d371c2a3ecc7db86cb0d9a413c8288d0b18e2104269dccaf0e0234ec37e850709ca13bc7e48eef08d630cc6458d370d961b3482690510822061c85984ab19a6318426290fe9a7732bc38080490522141c27284ef1a763f246258c33191634dc36586cd209a41442088187011e12ac82e8c61098a455a93ed27d0e2549fe0628f00a4fb0e0c38a527b852202da8f3d0271fa9302e7f68cdb1816330450f918f1456296c5208f9f14ae479a93cd18f198135ce38084e51e56152c6ee4f199e3235ca6dacb6f00363d828d6c4410e01405e49290e3122d44e65188a45148e28dc89c8a2a9b2b25ec6f65123a246294a5b5ce9116d632f2848cd451e422b6c8484e3d812e3a9c65d90a1868a36128b3ca531ad948ee8ea8d7319da3c6678c8b449d6f3adc389516f862245ba6c1c6fb0c42360a7a5c48b1b31466e2a68d9721dd436e2018e90a283450438a4e698b1239a27f6ca851cba2a0a90fc7130a92154c38086fd0706487a5dcc4b718b2142a7f4c6af1fd136de2a78ea4a28b2e7c0c0518387c6488c37f4c1f983e3a22833c6fd1f9e419c7184e39981a3f8c5fd8e389abf17746af8c21851a1c2a721ca271f16290c52b4fb78bba1aac7db8cb1211d3b9e1c18fd4a25f44bc3814e178a9a15fa874c701135a41048744f5b8a0e1df42824b9f973e) (q (ReplayFast.packedGroup 6 0x446c944530192ee240497a52ab8c22186465e4e898e160a3c385805304563a227c8cf911a723e7495552ff8c463f2297cd2f922f54a965229139147135966b292a49dff441c77f8196a55f37b44bb8dfb1f3a4aba955cf9725553e7e7cf9292a5fb33cc2304f239e464a5a8dbcfe3061e46da848ca2d144e28bc5238a41256b28f495a4bbb8bca1a9a8f1d1e31776424297dc40f19794be666992f7908a211c95384051979338e48b92e5a5ca338a8c6d2d31ee53b4642d8ed0a0e72114423840720e5390e7219296999b122c2814fa19f4233348c68a5aa5eb245c6b15091a52a4a8484852f3a1e6334485d52f1891246d2909cebf24253ad66198eb4a5df34e48c44ce38e0226b486c8f9719c545ce0cc814f22e5390e7b38f229aa740c46a98f4511da35644718d51030e390a6dfc18709554ba69748f96a5cb4b947ce52ed88f24bb46df52d999864b6296dcf73145a4b6a87dd0fb0abd4bb63c1900e976b2ed438b52eb9aa63d1296dd2db256d350e6538d36a5534aa46a152e99f3a4b9e48b92e59ac625da96dd2db1e3544ee1c4913aa5c7044465f52e1831e1d3c0c852d99aa24b62963c701037a4b1a96fd1611b9d2e4e5c98d20a5bb0a0481750e9a1d23c6a96dcfa31f314b6678d8d4321d343a47cc52d79e8a354c6aa888325ab44ac6614f8b9f164a52969cd511a8541b68b0906d20f5487690e8700a5a314944c350a18e2a0e0c85052cf9fba2f2472c52cd8e061bdc6bd52cb9f023b2a964c8451dfe211a95dc90f020624327aaceff1cc94b1e38092c71ea9338e7b98ce31f464a8c7cc8a2d1e364aea963c15f197530ee61d8dc6a11b3514790908ca58b40745d48e52a5872f2415d52c199c64a8c51692b6a2d70d0c1a28d9122d54afe1488c12a57b32ec753825d05854aee52392b6a12f125c84b52b98df23d845b7800f002a1c5a95bcce5148647b495aca5d256936d66da86f8a56b33348f24f899f124a82959cdfb1d973e4494c50d9921e436448651eb854247aa7b1cce31ec53fb67f68ce52496290c7654d639ac64a92958cdfb255f3e5c956cf912557338c94c8f62a0c31c042aa9060a553330c6a84d0f890e343a953c845081e211a7dfcce3254539be73787471f7d3d8e9518f74a14f429c43451899e3e358c95289771f3a3e047c892991eea4a8c6718d5d9f2e3e544d68f9921c643a67b98fa29a43348437c4fc799ca290c8f68a5723c6294c94a8f891a8a4a8456d8f2115b23c7658a8f1c9caf395c37f4f119e223f1a894cf11225142fe85f90e8a3db3c448f64f459e8a35727f6cf111fda46228c3d0bf1e8a3c448c34f7ba17e3d147bd4deba17e3d146f54f6d9e8a3db27b5cf451ed535467a28d5099bf3c4466f4ce19e2233826b0cfed1ac133967888ce4a05b3fb48164e01a17e3d147004f939e223e4a7c6cf45217e3e327d1d0bf1f453dc67b890bf1ec5355e85f8f711aad4a9685f8966a5473c4450b52a19fda2a1a67cccf9123d33de67b88f2a53f33e4490529da17e25a294dd0bf12d54a667888a18a52f3c4450d52959fda2a22949cfed15154a4667b88f0a51f1774355528d840e08047dc528ba04e0cc428452899482289c765ca5d1d954a1e6d18e7d1fad43fe13290fea35b1a9c7a78f4309693ab67568f50a14f21ac85391aca50b2c54663528386860bb47ef5281865a0bbc0f2830f01d6377a8abc67d0d063ea269ad0271a6939c637c8b951ce143fe0f18dd897b3301c6048d8c9c7b1c5404a8e3ca39b473471a4e43908a330a70ec54d1c3941c66e48bff1d393dd67f68a31145a291c52d8f9f199a3dd48388a892496390a625c34703292e362498ba1096d448e74a900e9d171a147454be397c60652884c8450e86211a8e9d1d311c93b2e51e91e59fda4792680c4750dee15fa8e4ce5d1bb647225ddcef31775432e87190cb0dfd479652c91e4a26f1c0404a8e529ee333e47b891370e0234048208926a26f33e47b88d0121c6249267cccf711f233e2788cf110e1244dc765870a9ee3247c7b84b77892e3b0e35785029ab73a9c84252139dfe063a609cdcd0e2533de67b8f45915a368c45551db806e399c83cd0791f713f1e7f68a391462291438490bf12de40ac8388a1714b6338c7cf8f971eea3e7454489771f16259c52b8d631482245c515890f121a428c7e351299fda42fc4b789171ace25a44bd8ded1bf63e4450c9071142e338c7cb8f731f3a35948945175a31e42f434c8cc09d973b2c8ba86f89f773eec5ca8cba9a5713942a585069a7734ec0ce87109b1f417493d4d3b96861c4c6c990930e121bc469d81cf0286051438a838307021c046c78291210a0a7469584b323b61be41e386faa3b7012482e8e350a96140a695c29d053e0a84249848f1e761be408c905d1a5649ec0f191db1d4d363e4d68701039e07444f38145028607146c750dfa1be1be26c7d0bf12de23e44558cf719f2220437e912b2062354c6ae88f3120a24847b88f630e12152c75286f922ea1c546f48d711df22c5456b8a390df6216c68c89270a0e140c6fc84e509e213bc2768493092225ac4c390bb12fe06746a08dc116623e4c7b38d471e46331c50d8d391b1e3d148428ddb051a0a243858a6322f6330c6a88d59182624746fe896912f637b46fd8f911432484c30f8fad1aee367480c8e151ab6293c8b3c5bd0b6e) (ReplayFast.packedGroup 6 0x49ec245917d1e963c34820850b0e1228e41e283cb12364a64296852f250642f44bf84d910d632fc6e083db07d636d47b38f4911063b4479185d91aa64b4c69c86ab12021a74894910ca4f71c5438982911b9e0c3c37d8cf11cfa307493d8d990966392438486f92506012401b9335197e3f945d58d211e2a01e403f81fd257949ee389829119e21c541c189ad130e25bc47c8dcf183a0c3c8e99291124e4a8c4bf8dc11ece3c8c7b88d411f261c048968b4316663be46a38de922c22c54531870b15ae124c248848f1b164bcc37c891b198e01246fe8fe51c7225ec6f68dfb1d9628c47be927b017e030c8db8709146e4c9c94791391db638547d085072032302c278829f197e41ac0c68101219146de37c80491fca0a4494190b9236e32fc835818d02022eac38b8d210116417276dc6fb079a4c9c9478fc9096a30cc30e8cab1a6a3b6c255527b870637a4531870b05222b5c16092710542417493d911520fa2dd483a80a121fe028c3848a37207644e41788fa118154d26385871305224d2438886f31c6e1bfc2a6848b0d0e38446be925f1a4633f472e8bcaa5434afc38a4f4199e23a7481390b1263538de9a4870b0e221bcc8448d7f0a8a1c042a7854d0df6401c37c80490e260a446cf8e77204e38dc7318e731cf240a47a0830f21620e445e58da3254243ac6a44f418e121c4c1488d9f00923d4c7f18e9d1e8212dc8d98c05171a06940d081a301f204142938fcb1cde063405f80c3003e2db273bc7130a8a1c041488cf107061c526bfc6fb200e1be46bf8e770e221bcc37d8d7d00921c4c1488d7f204e383c98d90b11fc535fe38886f30df635f40248713052233c46e78c1d1cfa489418790b1254215fc38482bb1a1a447c91b902904c241747e48ffd197649ec8ed8d9d171a41f273bd02702f633329a4c70b0e260a4437d819d26920dc41b590070de61be473b86ff0a9a1a1c6bf918b1a4539de3798713052233c40248dcf1cfa48948588d7b1cee1c241618ed30a8a48dc5ed870120ba39bc87f8ea0a693066c3a99349204e345c37f8713065e0d9c0cd819d0ea61c2c37d93250a8a2e4c1c8934ca26f1c040af9136a69b1c0438a81bd1b0a38f475392c782be394a5c9c701257e1c52992c713065a0cbc81385030a0e4c942498491090e3d4c37c9161072201247f2934b202214548f9871517260a6c14e84f1258d2e4e74a86f90e2a3fac947870923e636347538ba300f22e4c0c6534b8e260a446d18e9300f24c527f5c7150e26385472f8feb1d2a3a9c80880791d254d2638982910df63f7c99c8e7d19e1345e2a68d16a5c7300c9715347a20e12d28c2c6fb0c4246129a2c16303614d0e8908d8ca31b3e747cd89871f463b7c8c652e5a0624bac6608cdd197e03c46da88e31da223b496989011e3e4b929a0d10703214cfe0f18ee0a67b143c808533b9ee235047c990311aa64bac67b8901254624744bf8dfd1b8225ec7b38ded1e4637ec7658a311efa3b4448b8d6312ee3e747cb8fbf145a291c95b8f1b1f323e8c7b992d31ed6238c0c38844a39b4ce46d180490df640a4932825f1f9211bc8e6512d89da44b299cd02924ca3f2299bccdb1b214cd607180eb197d4cce27b93318a1e12da92ad2550dfd4cbe2438bb8a64f4c9c37d4b6d9c66372c1148b6ca65b39748d4532b99fa04b467f4c4398a21c040b085111886157c6999049a092158a994d265096547368e68281012e3f2a8e6c04920ba4732993cfbd0ee639b2992c48f18f54c8e23a864ea2a71c2402980490e16454c37c5321a24247ca98fc1610e0141e694e9078a63b14847de531b9b560aec8148e62a63313942834f63a17e3d8a98bd00518123d428a9c5dd22a54c561608ea70e2944466c89110a4772b6491d53138de642c474e4d238de61a9a71fc3c71c7e348a988c715069a0a747f54f458aa2374a94ece71016d476e1e386f90092476c05b4d719d4e4062977cf2325dd3be677c8d70a5371784353508b8926039c84586f8a533246c94f529791da33da944ca2f1bf63e5c5228ecb1f7e3e845159288a52b0a141c08dc897332e646904ef786123bda976d2ed0e054a4e8599107031948a69148702a24b2f0c8929302a3db47b437f4df99b0a303e6078fee97e32fc47e051ed99fe1dfc8094d498e2a35248a04de3850a378a60dce9d18363632672cce523d935a68a086aca34346843884d6b8366448a8b5d16b0e013bd67c48ef51ad54a8674a81c7201d35261a78cbe9edf03d40ca4d619ac23dba816d02d1a9135ae6b592a0a53f4a7c6b44cf999f237e2951d29f1bf133de67b89069ab333dc4825291a52224126a8cd511ab13e3e7c792a29adf35bc9494d6d9ada4a52674cce9252d339e67392989ad335a494d4df99bf24a6a6b3cd67253937f66fe929c9aab35547a2506d862241b2916d027245948be350922ea3b7476c37c4fb79f6e1c22987c57f1fad45ce0d99172a41b483438952278dea489a97fd2ff0df5387670e8702a5074a0c38850cda19a1c4a73bce770e05367e6cf8712a26344c438150d39b46434a86acda321a9383e2498e0ea61b458418a530b9b46033a984d1610d194c1e6ed8642a57f4afc3894e6f9cde1bf2756cead0e2139c65c58e70a3ff47fc38a5241a04e490278bcddb1e2d34c68138d30a2f3409c8bc53058d061a9a981c7091472))) (q (q (ReplayFast.packedGroup 6 0x1244243848f0df2012498a8e9324d64ce49399027065e0cc419685071b1e3a74863811b0612487427293490de63a6c38a83551a3e39946c290af182e2f7c14d8ea7096a32fc82e8e3ea69349ec3894d8f8e260cc48138507065a0cbc24786f909220e4479d8c2717221bcc38a9061068e4d2a5c8c0490e260a446be9199058248348908e6517be2e446c7534b9cb248267468e87241149ce389870b0522373c8b0927b0de649cc1a387149d270124389870b05221bec6d18e7d1d26421c74e8cf1218e01fc691934b06c23a6a98ac48f0df2012424384912176124c4938713239a298c385829115ae1bec5a181d113ca4c543798b330e2a3be46f48d47162a331c9a4926b20223da4813817b065e0cb41ac850712de362c96b90c71b1a397c8f98bb3251e0a8414d829d053e3a9c384905d253a34845c38f0ea5af33e44bf8f7111f2124437d885b0e260e0c1bf838120c641bc79a83910e0226b48bd89871e7613c47bc8d4b25ae474c6e08f93252e23b493e8f67120237f4791891712f6358c6f689771bf63e747658f9714623efc7be8f75149e293485285a91e9239b494984b49ed347340e886fb0e161244243848f0df24d24808933924d642ec5a193150de62ccc77c8d47162a331c38a8de913ca23e4024871314c60a4456b885b19e2373c88f8f691c26364c1c190631e6a458408d830f130e1c044d6890d0ea6066c8e98f0719f225bc9488d5712fe246c6a08dc11bfa3e4c7b3897b1e4637b46fd8ecb14623df4742850709de14bc435903122721c241768cbf1b6a4cec76888831aaa23b44808f11149e293485285a91e923f2473684b5190a30cc6d892fca27321ac51887151bd223e424786f9090e12442498ad70df60f349939139251e3f2425a8fa11c2a32ac6428e912032443c2d582a3053a3fdc82e8db1251a220c51b8c0b25c93a168e989870df64ce447c848f0df2121c248871305222b5c42d8e850e120bb465f8db52066414c1e283cb217a3c4448088ed25ae45ec03f90fea0a73f247368c7d190a18ac8298d349d0b1bec1e68e851db54d260248713052239f47498cf100fe0d9c9a5531583a2123c37c80490e260a446be8d7b1ba63f2c71a8e7d171601fc67883672629345e8138b9f1a2d473638587130522473438886f326921bfc2a6848b1afa497c7088cfd1d722f2c28190b11ba14d2637d9349239a47042a287010e261c4437982911b3e3d4c9898f4119e241c46d180c5204e2e7c8078e791ce6141428981611ad54c4e37d91cd0e264d248e085450e020e0c38a4f538a8a1c042a7854d0e261c443798291092613ec2478f531cf2398c37c9161061e42c4814804917964c4c92a8715018a403c5fb83831d2a35a28e0c7130e221bcc1488d7d0e221bcc3898f411cfa47046bd51cda39a1c2c9a48fdd0a8a1c0438992cf065e0d5438a83832699474638081610e260a446cf91d11ad6444474e8ea1018a4cc480751118e260e0c38a51d19b4639f484390c70d4d4b3e2a287010e260a4467883830e29473638593491fba1c4c148854d0dfe15143808d9f0a9e1bec8e692cf0de64744813832f06620cb41ad83690a0a05849898d6b22223a7488c8ea0a2231c4c1c187149ad735ac7ff53139b4639f498982baa3a31c4c1488cf107061c52967cfdd0a8a1c042a686ff0a9e1c4c14892cf204e0cbc198832d0a0a05848a98e590e2a47441c1834322214466062900f1d2a3952750cea10e29454e814933904be099c8a98da322314b3e38986fb19e24b3c80251cd8e164d247ee854d0dfe151438087130926123c7a986f9061e01248e692551ea6458438983491cb20df48948f5e9fbb1c4c14886fb1fba1bfc24586871c5a49ec37987151b9239f499c83471ea13f7638982911fba38b46e7916124f61bcc93983470e293f767ee871309163d4c8b0927b0de61c5438982910df60d1c939833106c24c940628dbaa4e71c4c37d8cf11ea24b3e73e93389fbb1c4c7ee92cf1c593fae74a81b720213f7638982910df633c46e78e7d22c249ec99c86f320094b3e3898491090e123c7a986f922c23a6c379927a9d37012438991610df63a6c38a8347259e39647ee933904ce0e442b987091fd64a3a74dc713244a1c241338e9b0e293a863808383052249c475092731f95395671e8e549eef2c5456b87091472428c5208a2714ae28f47c58a531f123ddc56d8d610e2a331c6f48d471e4248ea8ccce7d20de15fa830cd930706418293dc2911afa421c35353498e161bec9a4927b1c9f1bfc786917d0df2122c6cc8709006e12dc2a686871c22497c80a8e4f0e22348c7af85c318ae1abc8cc4e4f9b321c243898291033606741b1836d1c9e1c046e483830e29393e28586f91c9e1c4c148852d20221c546d192dd057649c40fe905d1bb23eec7e2527ba6921c2c93d87110de61c4c37d8d7f0a8a1c0484482911b3e39dc81391bf02f62ff47398e790c2a329c89484b3096e14141e28c630a4e42bc62c84ab095e415c69b51298922121c7a98e1507221c540de8d8ca4f71c4c9a4829106c633c493d85450e020e0c38a527ba69223e4389829106c6373c6788c1d061e474c94891610df639f458a819b12de3dc40ce89e506de2ccc1b6875314c61c2c56b885b1686404474a9063223e3cd491b87151df2261c6f483831a8e1c044d68d411f26) (ReplayFast.packedGroup 6 0x124c86b86ff01ce1be41e38d89239e1c2a6c4c6fd0df20f8c6c48c7f1c61435e24986fb23ea1bf491b90d70df2039407780e724be1c2c5c884b3079a1c241768e07197d3b6676c87149c0f1c5476cced91c0d2e4686b86f901ce47d437e849324be1c2c99486fb172212ca72ac19f200946c673691b11f91435e37d91f50dfa11bc86b83e1078e46547408e6d236331e48d84c7f9cda3f2463f91b1990a46c29a6cda308ea349a867cf971aba26bc96a92d29def09fc77b523786621c4a87ed0fd0e01362637e83e31f9d31d66388c7523494d0e74a93429807300c6c4516d898245b2952ca3125494bb68eb8ec90e1147966f491e4a57f09fc6fa500f8922426a6d2cda50e15458e2379002984b1c443118e629c3b47d438152ef9f264bba62fc1b91a3d3fd62778ff4a29f42bc7464c2ba2c21a9a7abc6b10dd546161e380370df147d68fa91850e263d5c68b86fe9eb7409c5cf8f5aa30b1c4c1488dc89eaf3d5c8c286f523ea1c4c1488e4d1d3947d637d8f57230a47d41e584790c463ef461586f50e260a448a78c5f1cc637448b08e4d0dfe387470b848b20c630942ed86a6a29f1bec37a914f0e29317e37d8713230a3d5c23c82910c46317c6e8916322be36a41b5835b201e1c541c08383037242d43808e65257d403e37d8f5708f21c4c31186f5201e4bb474a92370e0242d493790cf03463cec2824c5fa30a1bec7ab84790e2647d41e586231f7a30ac37a91611c9a1bfc70e8e170916418c61285db0d4d45de0ad9176a30b3d5c37b91850e2a317c38886fb08f21c4c9a58701036e4d341968d171caa1bfa9a6c7150df63d5c8c286f70e26453c1488dc8a6971514716c5550afd453e1c1914f23314afe2a28506a30b3d5c37b87130df6317c388819d0e2a0d1c7ab8479230a1c247568d170dfe393438986fb18be1c440ce8715068e3d5c23c91850e123ab468b86ff065a2e7c81381b905224ce495f8e2d1d3a1c0479d837f0a8a4d2c2834fc7a0ee3f1a8c0ccd11cbd317e38986fb18be3d5c23c8711065e460496685450e2a0d1c9a64c5fa3021c4c1488dc89cfb304476951818e2646042a2870107061c528c0cf570df611e49664e6f820a3b2271ed0110a5a40528b5d027173e140a716c715068e1c4c1978e2d0a8a1c041c1934c9eef43cc7bb4e558e260a4438a8701070633c41978b9f204e4afc72a916b1c7a141c6c2901d1ca6153c7538121171e39ba8f4d027173e151498c4d7d8e260cb46e74ebd9d2a3af2950c07f1ab547365cf8506a553216c37d8f9d1f36261c7d18ee525523dca693c22b1d9d3d5e7ab8d270e221bcc8e6871305221bec95086ff0a9a345c9278d7d1b9247a47829015213a348c8c08bcb1cfa1ab461c8fc91c8e317c6338f351e914a867ab8d270e2247343898291062249146e88b9f0a06151495087009eaf4734389848b0dfe0c442498f571a4e0a44803932d1d39349e8e6871305221bec69386f30e2a378c83086ff0a9a345c9278dc9202a39f41c193390e02363c06282c1074a06747a84d8fa0220d1c2968f510336142a830c713248a0c4471692bf229d378e38a8713239a0a4437d8493091612447ab86ff248a473c0298311204e0cbc19690091d3a4afc6f18c271cfa1c0499c85450a0e418493584f11b1e0d8c5c88e6d216649ec85784b49a4f1c4c8e682910df6349c722854d0a8a153c37f8701248a0cbc8a984b30e26491481391cf0a0a0c441e383cd17221be438491d103be3a2293dc19706b206325c8c3c7079a1be438480371a0d4746389832d065e0d8c1aa91d09c8b349c38982910df635f47168dc91b9e39f485893390575349e38991cd05221bec249848b091e1bfc7ab86f9248a473c1889027065e3a7473e93391a4e151472287009a4f35ec693850703a22e428e6c70b239a1bfc2a687130522345c6e791611e0a0fac245932b24f61c443798d7d21622f2a93dd1cd0e261bec37f8d170a9a0a446e48e7d0e16373c8b0933924f61bcc37f87131a2e1c541a38fdf1c9e3d425b3ce3316ce35d28e6c713239a1c2c14886fb262a151493987110de62da48448f1122461c5438886f30e021c4c14892bf1e8233c408d81d3204e2e7c80785051d2a4872891c7110de613ec2488487235239e47318e5d20520aec72f81d322453c4693987110de61c4c5b482910df6368c7a04b69a62a1514380871307061c5280dc91725a6240a996c5450e021c4c1c18714a4e74c542a287010e2649cc197871507061c541a3934c9c8b1c4c1c18714a4e71c4c98a85450e020a4467883830e294c568e69315200f1bec38886f31afa1c4c1488f411cfa39fc3849007246e49cc7228dd1173e141c98d850318aa4cb2939c6f90092049485882bb1a1a098482e929d19754c5638991cd05224c5468b812b1b9d4c5638991cd14c61c2c1488ad70df62d0c49393151c5a33c46e78b151cfa046c092830f061249ac99c9273121a074467c88f91b3227946bd90111aae1c2451c86f320c641bc79a8b330e2a3be44c38de907060d1c9418d470336474c38089ad197e25bc285929109e214bc6a0897f123612cc72484b710d63e4c6e08dfd078a0f2c37c8db5215e40c47b3897b217a3b440c6901b1e4637b46aa801316d234e46fd88ed1d9624047888cc716160e9c16080bf170e430298ac713239a1c2c14886fb0926)) (q (ReplayFast.packedGroup 6 0x47e437d4c2199b60d0c72f86ab211e30828e2cddb052247143848f0f19fa47e437d4f0f8df20cb41c190091b223c3c133913e9e1f0d0c72e836906ca357c7698c111b194b5e38984930396074c38886f3091e1244243871507062e648f38e631cf2397c844870b24ee1bea5ccc3830de6489408d812718562f7c3848e5d1d8a39c40d88b8f971e2e627b4c54f23ea1bf271fc6ff0a9a44047af5169a05245a2744d0271d112f7e3788e4ca2df45bc3894b69897e2da264ec8e301e2239264bcc97193a447274dcc9319324472803ca2d200d48f62aa923ca69345843554bad9a422eb40c050799cbe0e4475652dd8df24b74148927120ba41e2749c6f920ba4a728a4d1490e25429e63790a6a24b1c040df855e9a671c040b08d329a5b1c042788d2ca55b4b549564eed9dda1c22917c693245d3f460248fd0988b31c46224bbd977a4492807d00f0965395672a87109e4b3c9438a4e2f9c5e1c4a94ad2950e25499e74a9266a36311148d8532ba2c24caa773cee70e2547be81491eea14f31cc8534f418522462a629ccab18a5448e76f92969dc33b84161509f99fa1c2c1158f2707c2300437c81df01ca307c65f91b3213e341a8e8ca39256931562818c550a0d429e8538de30df935566a592eb1aaa47444414f119efe4bba5b4c48b1f5149ce17682ef1b214c561588ed29aeb397c844501b9bda3e1c4c389771dbe406c6b14e4f82364072744cb9f0a094c066a89301231947466f18cc2a213261c8848cc8a2a7401c51c90e319f2355c4bf8f791f2634e43849153256a4b4c7648cc310d602744344fc78e16298c7e34ee19dc23a9a776c31d1dda301c76951fd8e2a40647f7834323f942365f08dd6a12b42543884f6f86923dba77ac703037206647f04d6d8a9644b2779cef31ada3bd48465153a00e4adc95a8f1b1f323e8c7b9890f121a042c07e8ec89c8b368c8ca4fd199fa013c7e8870a9c033c6c700912b135d460e8138fdaa4c31bf41f592609d5f1bec8fa8eaea00b4014435527ba4f60f848c1527b99fa0f847f14ce38e02449c86c92d319c5363e277850aa0c32e7c4b74de390d643c4434532da56a331a96acd4b25d623b448089171e3e438c96992d50e014b9e6fd8f81135a3e7487192e6a56b28bc5138a4525694ab69488d4b25d623b4480891d253e25fc6e08d6712f637b47bf8f231ac625dc7ce8f81219e4ab2803ca431482492c5135223a4463a725c8cde90e2948ce37e90030c7630a25f4cbe920393fd66ed8d931b9131163808c451e623cac7fa4f2585363c925f1c15117c648ca614c6fd197a18dc8d24cf58d6233d2681c9870dfe249c95d933aa6234c446bc50e98e0226bc87190e8a5833c6c7ca92c0a3e71c4c19c82891b35489e913870aa15b1c2c11590ac9c3747d437e854f1c35303e60791f2a63b4c747fe4eb18a523ef287dcc65194e43ea70dc7110de647d437e86fb0332374a703cd2318ce1ab2915c3cd2455496e60a8ed29b37366c3894e4783c609847704c03a2da300a717c28d1c5d38b637d91f50dfa11bc2a38e2c9fa33f4437e513ba2761c02856c70b051a42b28adcb15198e0c3c8794d898e12099c9408cbf25b31bcc9418714a607352c9758d59123637f44bd8ded1bf63b2c4768901122e358c4bb8f9d1f2e3efc5168cf912fe37047b38f231ee23de47c98a311efa4a947d09303256e468c96c51c7a1ae47d42a786fc9fa33cac7e84c7f82a6060292ecea924ba3a9a5e1c7130706494c6e450d7a1ae2f0c24586fe97871bec8fa86fd08de48dc5e186f32242066c63f4bc3a46e491438586fb23ea1bf42378dd30afe067c74a93391c62313c5e187012242155c8e38d89087610d48de8e7f198a1c247a482ed05de17645f59089197e4c1433e869722b52f0e29a87130e2a0e0c5e18e1ea00b441443450d78336435a5e1c7010dfa376c1448ec11786055c87e90029d830a2413f87151d4e428465d50d7a1ae1bec259926523ea1bf423792371af61c5437983471ea1435e37d84b3079a1c248c283c5078e499486b91f50dfa11bc91b819f0e263b049298dcf1b92458499590051c8e1ab435390631e6a319c7108f4924b61362760c6fb09660f34384871321ae48dc0cf91f50dfa0f1c37c83c524ca11bc37f924525021c2c7188ec11c0e386c7f1915f20123ac4613926b1bb60a247e78d030afe42248cc8c4f20c633cc890869d0e2a3ffc61490189a0748dc6814e07a3ea1bf437d846f21ae48dc0cf86ff248a1c2c718871309660f3438483c70df24a041e292650612381c6ed827f05123f3c5c88d038de61c547a88345068635e465d8d03197d2e468b086fb23ea1bf4237857f1722469a703c7130dfe0c248b084b31d8247d437e86fb08de435c91b819f248a1c2c71883cd0e120f1c37c9281230a0f141e592651b9240142bf86a723323a5483185d91c4e4484380814f1ffd401691b8dc90df21bcc37b87151ea240149368345074a35e416181fd1f713b068fa86fd0df611bc91b819f0dfe49143858e310e26499492b8dcf1b9245840908ec10de63eac38a4ec18df60f141e591f50dfa11bc2bf86a71d2a313c83185d91c4e3d2438084391d812e463538c65189e17646794beb8d5a319c3534bdb97b62fac6bc4c7fa6723d426c4c6fb23ea1bf423792372242066c99c837ca1af1bec8fa86fd08de) (ReplayFast.packedGroup 6 0x458c38081b706861c4c1c1819d26523614689832f018a0ab475386fd1d3a3a7c2a9854f0dfe046c7f0523d9d3e3b0293fd1f524fd458e38a854522c60674062930ea2c7152c37e516fa38e1c540dc81991fad4b0667c903125d6330c6a88cf7123637f44c08f6b1206245c6b1897d1f0a3d9c7918d571ef23e4c7b98fa312f23e1c6fd8ecb14623df49529301258246a67b58f731f463e646f593059dbe261a7aac6fb0a0e3d547de4e019b3a0d1c6bb4cc999924b4c7b98fa31f32380286dcfc921b639b2673c1bb01824ca699481dca407480c73150838df646e48414ca39f9e3cfc78b85069dff3a7c75351cda04e4732680c4f7201949de6ce8f24a61f06e47eb4ee39dc637228e2cda31f9149661e68f0ca6533da47eb52519bb6494279ac6fd1c4e38c47fc846b19e53da60e88f691e6a15c437987110e2a4ca492c8faaa2d3409c8b44d338a9e31ea98fc4f1263d3cd60e881d303963da479a86ff1a6647d437e8eaf0e26153c5cf91c521ae4c3c93b8e631f7a3ff43588c8b1c12430c75b870aa4ef1bec93b861f19721c2a987c1d103a6072c79a86ff1ed234cc8fa86fd0a9e1c4c5cf86fb1d5e4c3c8e290d7248a1c2c8448e31189e388430a861f21e21c040a78e5307061c52710cfbd263a3ff464590faa38b3cd47b481cb03a2074c8fa86fd0a9e34cc86b87109a6747d437e8eaf0dfe153c98791f50dfa153c285871322d6140c75784b717724ccc6309049248a1c2a824ce31189e311c2979125209234ca8bbcd79197645dc65f4eb58df61c647a48eb509713cd62a68f691e6a31ec79a9027238a1a1c385871303a61c443798e6324ee1bea79ad24f238948867738714a38b3da42a68713238a409c5cf8502a38b47148fa86fca38b1bec0e881d31ed2153438984b3238a12dc61686f3039648849878c6124a61bcc389854d1b9e37240958f351c0e388467f5259a04e48dc28151c59ed212cc8e28709079a1bea8e2c1d31ed2153438984b30e2212dc61691c50a06409c92c8d0123361bea680c7130a9a373c6e4812b19fe497c7a6870b1a4e1bdc6808beb1e6a38828e2d1c70e213da67b4848b0dfd49668fa86fc98371c54389837f1835434689090d098cf319c92c4f6983a2074c0e58f69238a3bfc38886f31946339c2ef9305090e1c443798db31ffa188c37d4ce78e2607440e981cb1ed2471477f871119462f7c38086f30e16339c25a8eaf235217ac2ed916ea35307440e981cb1ed2471477f8711096a3d3c37986a70d5246a4659ccb318a545be98785570df61c4c38886232342409c78b916f0dfa458c2138c331c4d339e38981d103a6072c7b491c51dfe1c446518bdf0e02339c3b886f9247a357c8568708a47b1c2c0e881d303963da48e28eff0e22328c3808eaf0de64c3c91e86a70d5213346508cb326121a3c81b8d43204e49126a1c7111cc639cc3078d4299471c0467387130e221bcc651902719061c2c14682bb1cba08ac8d48709242a3d3a641c7110de6409c7318e7319061bec8fa8eaf0c3e430a651c7110de6328c73192450e161c0437d861f1971328e38886f3248a1c2c3808ce719463ff463e8cb9a3ea1bec75786152185328e37992450e1642246538ca30e26121c27b910f1b6632e4349869123923d042b58c3699cf1c4437990291cc63ff481386b1248a1c2c8fa8eaf1f7a322c8615143a2863f2277fc7011dfe1c2437d91f50dfa3abc3898493091e124467386f904ca078c94092d707960f148c28e031b522f3c92b8fb899cf26b447c91f511021c0437e912b20624bac6ac848b124e4a8c6ab84910e263bfc384848f0df24a046c5891b1bfa26047bc912711da240448b8d6312fa3e147b38cdf090e42ec51c86fb1d5e216c58a92d707960f148c290d712de25dc9548f871f023e5c6748ce71a724a9473d90290832211c701920d261e44848f48507204e1b7475651e98a5e38c4856520d99864b4c7b98fa31f422d0c38986f70de62b5c9068b330e2a3be46a38de91f56331c8f489871f323e3c51692b7177a3dec8dd8cba9c07121c24891f51d5e4584188870b1c62380c3798715068e3eac83c8397210e1aaa73dc7010e26123c86b848b23ea3abc2498e7b04ce4c8c188870b1c62380c3798715068e37bc7d590b518d54c8e1338713091e1be486b91f51d5e483485690b51c62380c3798715068e3eac635cfa5204e141a701d1f50dfa3abc98790890aae389c86fc6910d2e443a73dc6f923ea1bf475787130e021bdc7268d011cf638b489085590aae1c5486f870b0bbe380c844863d19e631ac99150df8df2077c86f8e0d1a9e3ca4041926f010a33ec69652d7a3ea1bf475784b51f9239b488392d717321c2c718914321ae141a5ccc71306222e6486b8506973347d437e86fb1e2e450c8b152d79a3e1c5277fc6fb23ea3abc38983cd264e12d47e48c850c3a430c8e391a51c121c2c188924309223c5c6be8da923d2141c2788efea38b1c542478713238a049c08d92d70926072c0e981d117323084248848706221c2c843916107060d1c72f86aa98431c4c188870b061245841c18493072e30847608491090e4d1494783471cbd4d1637c8709268a3622610c713244a1c241a38eaca68b39c49a251c58e260e0c96b8f690926072c0e981d11dce3a741968ddb091e1244243848b238a30846c88f3b20d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f22913c54f1c39424638983831fa948f63808715070648f2906d20d0e2947d638a8713070638ba91bd23706f94cae79488809c3b3ca437e5289a5224a8c48d8dfd130225f47c28f671e46355c7bc8f931a7e25dc7c392a92511432e9518d5712fe37046a08f671f263c8c6fe8d3912f637b495990ca9b7b36f43844f298e260a447944c59890e3162977cd592546355c4bf8f791f263544480891d265a25ec7c28f671e4634e46f68dfb25de3b2c9698f751d363efc86c93011f2d31ae1ac87109e533ca43888c6b1c393ca67949161265647d472e86a6a3eb47d484886ff09164cac9138e1d018a352467e8f2922c20aec686902920261c2476782611e0606cc8f687009e0742ac37f848b0e263c0c2a985491b8e42a47ae8ec6a0273a8c37d532ba656336479491611a9233f48098f05244e38740628713210e367436b87150372487c7808c1b173e0e445c18d8d176605240a69043208e4c3469882152585421e99590130dfe122c79491610d5e33646a48cfd1e0a489c70e80c50e26421c7648d7717da47b46e38b830e2a40a41c8870103720aec10a8dc5243a3d6a6e2cdc5021e410c6f7532ba0264cac37f521f8dfe487c7814bed8dfe395c90f8714a0271bcc848532b9a9233f479491610e26122c096932b202647b43808bed0e2a0e0c90f9071180648747ad4bed9a9233f42458f2922c204b48f6870103663872913c6f11a9233f4794922721221bfc245916123da1c04389871507063724813870317da4c3c0ce91a10df52fb67948d4919fa489c0628702a1231c0c6a48f29024e0314764c7031fb21d447805227a2c21c4c7828311244d3c1637f854d1e09352670e80c51a912df667c8d5720624bac6ac891b1bfa26047bc8f931986354448089171ac625f47c28f671e4634e4960930120364ae47cb8dfb16fa3efc7658ec9212144de66992fa9a9335246e48f2922c21c4c89b875117da38d47e58bf317161244245848f090e1bfc37c8bdf20ba2f2c72e86ab0e2a3854938829d17ae40625c5cbed1c6a3f2c5c58d230e2a1bec7248ea30df24a843844d23a26e35246e487131e5245845ef86f10dfe1ab469185490e020e0c38a4beda26e1c4c794916117da2f7c37886ff0d5a154c691c6ff09160664761910097db44dc3a88d491b923ca48b0871317da397469186ab1e021c541c192950e02152c0cc86fb1d86476c24586ff062242147758708a10b123c37c8493252a1c4c842875b053a4b7482e8e930e5237946ad51db9e523a8c8ed8709053a42125f6d1370ea21c4c7948d491b9230748b082bf1a1a2fb469487010a96066437d8715074a49fc3558b970e123b1474984b71c923cbc37c905d016e4a7483e8c0117413a4e249848f1d2549fe6a48dc9226e343415f8bed1a521c042a581990df63b0c79491610e261c543a8927f23b6124c245848f0dfe1be4188905d253a1c245cb8eeb9cfe424c1e68eeb096a32dc629529d8e264a7476251dba2c212cc7248ea322021be4384812523b53b0e2488ec29a531c4c1c18714a26f4ca40dc87149a9347d438180c50e26352437f8f2923ea0e4438a870303721c4c843848b173e409c37d8f4b1a323dec3848e35226e2f4c6ad86f1234135268fa87031e521c4c1c88bff173e409c18883090e16421c37d8dab018a352472e8d291e820afc5e5931b0e1240a45e486a31fb634c438a8d9d067a06e4762829f1b1a40e47808bb3024a046c1928e9f182e34ac6c08b89253935268fa87030e263ca484390270df636ac062830907222ffc5cf91610e2a06e47808125028605143558d4921d633446c08f7b24ea12447008e5ea4eb1be4389902924ea189415d902f24e22edc150870920ba348496e80b7006a2dc267dd1611a52348a794c7131d3a3ca438083830e2941fe0d9932898b3316425b4f298e26373c5cf8dd11d3a1bec8fa87031ef6124424584870dfe421c0628f291a7641fc72e931a9e531c0c062930f0e29476e82e91daa04b1c443579024a10f03148434cef8dfe15242448cee9c1b1bfc2a4907b0d5e1432635c0c5210d37be0a68148a6474c546c85087a3ea067498787149ef73dec8b54d81a04e123c6c08f7b8f023a22693c28d1a4d3e3e0838eaaa3d3409c69d53378dfe458484793371d55483677f8d849dfb487c77e4e7b8e160c4485652ed98da31c46d8819d0b021c4430d8ecca287450c73650cba54a3e843858a6320ee3dd452d8fbf1f3e3e5c8168f9d15b625dc6a28d631f16245c52b890f121a432c520810f02264bb451550179bfa405c6b352fb880a4bea5e7c3c7096536a66ce83471ff93d167a287029c071c0c0db8fe0a65b37f46b389272082245a8ebcb151936475c85d932ca5af453465e50f9a38a43e47364c83a1da3ba26a1cd430e0606cc64152bfa57e1c4a90ac2ad1b09320e37d8713173e350c38181991fc2053c6418db909fa392437c807d0dfa152c38a87131dce046c9084c839a861c4c5cf81750e2a3b9c0928e249d6706fc0db8eb29a87153c6a153118e260e0c7ea4f598e261c541c18e131eb24c426a1d1f50df940de1a38fa49943162c65053098dfa154c9304ca18d6a3eb27ffd31f1ffd4c5698a819d26514c560ce87130e2a0d0c1c18d85055e368c38a83430e260e0c6c68c11180e36148b1837d1cb2409c1988e7f1d4a4c5437c51638e2a) (q (ReplayFast.packedGroup 6 0x3a027e7cf291f9d3f367948fcca1b71bec1e690da9e7f387437d83cd2361386e81490e51ea1350e6a18700a44738746368c711bb636c49114e3fa1de3f8292fce1d0dfe1a1c1f591ec9acb358c6b2892720823dca90ac39324293d7e7af8712984f3f9c6138ba32685374e2478e489ebf38742a7846f1ebe43bc6bd4f5f9ebe122c37f4f5f9e5238747af854f1ba643bc92f870b0dfe11bc2bf91551d46392425984b70e121be48c281df1c7e39e47318d190a1a480c8148e1b263e3cfc69292530456341c67e8f27183203c460f8bfb197d38fe70e854f1ba643bc37f916b1ebe1c44357924f1c7d3d7e70e854f08de35ec877819d0afe1bfc8aa8f4b0916345c3848f5f1b6e140c8908ead096e4ccc7618e8d1c7e19fc6844db79c3a153c86b4f5f9c3a153c2378d7b21de1bfc24590d70a1530ee70e8f290dfe0f5c61d8e80a4af38742498fe324ae373a932c2890672373a6c3cf29234a1c02877d0ef1b0e1c440ce92651f561c52877d22721de3abc7af4d879d5e489c8778d871ebe1c426c3ce1d1b0e489c8138b9f1b6e1be467d8bfd216e3da40ce835522d6345c8e6919d1d56495c74e8c2723ba48226c3c7151e52489c8138b9f216e3da48b584931b0d43be2b690ee9c37067c70d50efa1de1c2c8cc922722d64912877d199216e489c70e856b1ed243bc67e83e30df20fac7d88f291c3a12dc2598c2d211231947188bb9189e3d0c5f58cf2a1df1bec877916b1b9d466685b8f69244e124c247848b090e1be47f1804f0e161bec7948e1d0ad6495c6e78e9d239a46648319048a16f1bec70e90b70e220c44385922708de38b41e28c3725373ca470e8e3108763312716ce1d244e38b4237857f06221c2c8448c6522c24a6c5f58c371e52387423792271c4e38c261bce1d244e38b4237857f216e1c5438883110e16422463291610d4e2fac3808383186e409c5cf9225182930de7948cf11bb630da912d2271c5a15fc85b92250e12409c5cf90dca16f3ca470e8e2d244a1c2467d83110e1642248b0929b0d4e2fac91382ed1dd21bec237857f1c6245546328c4f186e46c41e28f491c4e10e485b4e2d8df63ca470e8e2d0ae60c4438592271c6246c43798711033a36947168ddb19f648dc38a8ce724ca3da491383c7079a1be438482ed21723ba4699848b24e60cbc1aa8391239a06e46c28e871a3a4ca46c68ea71fca317c81b80cb010e01145da52738e2206747d54d339c3a1c440ce8d33068e3d426d2ce1d0de61c44932819d0612124c37d8e491a661be498b93349c5b3874379871124ca0674188830922c238b43848da50df249cc24993351a664c5a939ce1d062238b43848cfb0de61c440ce87150ae61c2c1878f69244e49cc67e83eb1c723f94991870118be43b67948e1d0df6435c1e68507228638c2991c715036e4c8a939cf290ae6489c7e74e2d9e52387467d86f30e220674913830906221c2c2b982ed1c5a499438a8f691f9e33f41f58e391fca49cc3808c5f239a3eaa716cf29266a47ec37c52378dee393267dccfb0e2248dc1a38714a3bb06e438a5337868e1c5267dccfb224248da67dccfb0de63abc9138e1b266e1bec8ee86f901ce15fc716919922aa1c5438090ed265247cc7898b9f1dd249746074f139d3a3f5415690271e2639ca8eeceaf23b94cde7948e1d1d5e386c8ee86f901ce1bec3799337244e39fc3848e7b1ebe38c48aa8c4f265203040659089190a0f2c1e291931f9e18fc6158f171cc639cc9018cb921f530ae70e92271ebe42246328c4f22aa039c70d9161061e30ac7038c671c4e10e438090b7029e2e7c7748f590301464e70e8f6907b2464c6338c2a990b3ca470e92270e1239ec71886fb1ed239b47e48cc523623214620861f197210fc7e792610e0242dc67e91931fca041407c8ee9216244f28eecf291c3a1bec7b49227078e477473686150c3e470c845927a99f733ec7948e1d244e3abc9a586fb1ebe409c922870b0de642246328e31189e455479b91611856381c94d8c3723620f148708e271b6218547104f379c3a3ca481392450e1642246328f69244e3c5c6e891f924ae419479b8bb920914d2e3798eaf182b38747948db70df239cc9138f5f182a1c2473d934b20c6141c62a9048982b472c37d534b9c3a36dc37c8e7b244e3d7c8aa8d9d1b1a42246538695221e140a67dc6f3266e3abc9138cfb0e1215fc9a5915520de437479487150e02409c35791e719e2384c8b0830f0622469c8588ddb05121c2c8fd86f91da6460460a8be11b223a7c65d5181a30235a286ece1d20de45549138e731b6e437473c85130df2142473d84911ae933ee3798eaf244e33ec98e91e720de15fa98ec6f321ca398a99bd33724ca1bcc38853379e5240a499b870b1d5e4c7493287111ffa398c913857f22aa38c47de8c4f19161ac486190fb21114cde932871122d2491298eceaf263a4cdc385831124414c7675792270ada3d7c99c8710a4434994388934b0e0245a49105337a0523abc91393370afe1774384826726394cde99b92650e214cde8148c2b266e47bc91b8e62a66f3abc91391e720de15fa91bc19d24ca0df491b8e59204e0cb499b4f5f8de615fa99bce1d1e5236dc37c8f69244e3abc68c85071cfe3b0c62a87091cf638c4379857f22aa14bc38093371ebe319472f906f2091499681492651d5e) (ReplayFast.packedGroup 6 0x249c73d9301226a38c26d7c96f0a163bf437f892724ae0c3c6c593009ae746e46b94e1783723f82622c713188a067470b8daf1fc1385e8778e170dfd311638087130d621abc7fe8ca31e56361c6228ddd1e2e36c427b906d0e15328e6458fbca42f1bec90b84ff1946435c6bd91770e221c4c3578501204e3d7c8ec915524a2373c5e181991fc1456638992511b9e458496f84b718ae1ab25e1d1610256440435652df8e26494496f8e1ca3b34764380921709fe435c8138bc30e29490638990272481476690b84ff1946435c8bb87110e261ac435784f9204e47648ac9241a4823fd438590491f9d45663888ffd0e2618547048f2b1b9237741c18714a3b3409c8ec8bc30e294766388871323b237748ac86c11e55476692891aaa2ef485c99c84ff21ae1bec8bb90490e1647647139217194635ec28090270e26490c9289161061a0c1c70f86a70d5a39747a18e550d5e44027a1cf430df241243858cfd181232fc07284b324b248ac38481df006e2fc484651779c4e485c27f85010e263f3c78b916119fd4766713921709fe14048ec8fcf0e263c5c8b08cfea3b3435c824870b242e13fc6518d7b033e389c28090272486476412f8f510d5e458488086aca3b31c4c86b90490e16409c90b84ff194635ec92192511c3e0c1c1868f430df233f40cf91d90e123d2c37d51d98e164764133822b03be0df45f882ed22ed2fc6385828317e1389e90b84ff1946435c6bd819f1c4e1c4c87792511ba204ac8b98fe09c4f066c90b902726723eac38a50d7a42e409c86b8e27033e4ce460e8fab0e29307681386fb242e13fc60e870b1c6230b48d886ff21ae389c1e386f91e7e1c246ed871326724cfc0cf8f17061e323c64085010d5e1b747de9173096e4cdc88392129c4f1bfc60e870b185a485c65190d70e2613fc71885010e221abc713517383721c52713c7110df63c5c187916123620f2c1e286a7234e12dc2ec8c631c4e43843808db122e6491c7fe4c2da1ae066490b84ff183a1c2c3898ca321ae14048138c2d22c219f464f8be718fa1c5481490911f561c0492391a497cf373c7ea8be71f7a49947d48fc321661c546d48df6985b3074385921709fe3f3c86e8c151c62328c2808c2d1f7a313472790891d6a318c25b4e4f8bb21a9a616c6ff242e13fc60e870b23f61be40738fcf21ba328c37d8e310a02409c63e86a72112176425b84b318c630b487390e11e6a32f43808db919aa3cf695f8d78a4a74ce47a850d7a42e13fc6518d7a983b1bfc8139244989f313c6308718994713fc6518c1d0e06435c3884c1d99461c4438a834719461c440cf90271ea2485c99c4c838e021c540db83831dce4c54641508da11a35e2651c4ff242e409c35887131946307437f90ef248a1c2c71892530e023cf48f9c7010e261c540db91f307063b9c8828e4ea4a7485c27f8ca3183a1bfc81392450e1638c436c86b124a63cac60c819919aa1c4c38a926d0df648048ca8e4b0e121be46bc818102a632ec1448e46983b1c4c65186af0db613fc90b8501204e1c545e1924f24da49443808dcf1b9230747fd91551c3a14cc25f8dad1c623a0466d870b1e860c3437c8cbf01ca2da47e1819917c5387680a84d9248a41243854ffb8e2646ac813921709fe2f0c38084f91ff6377470e922c99471bcc3814e1d8e221ac479586c1183212fc38986af242e140468490270e2a49446e78e1d0db21bcc65186fb1f7a498c86992fb1dea06647a58fc322fa440c09587092462497c0b6816f1e59328e37992289c3b1c443588f2b248e3ff287ac7110de243d47fe528983724ca296dcfbf25b54cae9959288a5df4cac9774b7da6562df2664d32b199238728a1d1431c393ace7598e1c9e8b3d1470e52c1a6564b028d4d32b23513ca67948ca2a5db4bb470e53099e524c2279acf291e694c069959300a00b401470e4d6d9ada387284fd09f1c39406e995901a99c74cac6715153a656454a878d0f11c39340e9958d0298eb3ca463a4bc397863872919cf29246531166228e1ca55b387499592aca36346c470e50fda1fa3872867ce1d2656433a96ace1d26564b52614cf2918514c0e70e932b2605378e6f18e1ca69b4d3470e518da6564632954d32b25514cee995933aa5a74cac9694d51a6563542975d32b25d5354e9958d529b07360c70e4d2b9a5638726b9cd731c392dae5b58e1c99e733cc70e50679e52419a8fccf2923f1486e90d8e1c9c133ca470451fb9e5247ea917d22f1c39481e9038e1c9bab375470e51a3a34638728d2cf292349465e7949196a25744ac70e5105a20a38728a5d14b1c39439e8738e1ca18b3ca486250e1a1c2387287ad0f51c39461e99591869bd74cac6f54f6da6563db27b5d32b1ed53e369958f8c9a33346470e4f279e4e3872795cf2b1c393bee77d8e1c9d1f3a3c70e4ed79dae3872718cf291c61388e7948e229c4f389c70e4da587ba387286ec3df1c3930561ec8e1ca44b18fc70e50039e52400a61bc42d1c3936c66d88e1c9ff33ca47fc4e2d8eee3872824c3eb1c39418e31b8e1c97d7346470e4f4387c238725dcc46d1c393ec62358e1ca3331dd470e5209889638728eec54b1c3942de2388e1c99f711bc70e4d098aa63872985cf2926154cce2158e1c9b6f10fc70e4c1f886e387260cc43b1c39494e2188e1c9a4b112470e4e819e52))) (q (q (ReplayFast.packedGroup 6 0x3a0e7418712978b3abc99c4e838e063a0c5e28bbf244e1c547538c391ed2404499086f30e2130e675787029d070e0438a4c9d91ca238c64e8e829beb409c1988d1897d31c041c58be91be94bfe37d90b725fd36566a592eb11da4b54480891d25ce359c6ca4f119ee23c7c6b3897b1f0a3e0c6b189771f0e3c42828d0510e221bcc7af86faa0a341443848eaf264e023491391c71d5e41443848c39033a1bec7af90111d2a4c9c62887130de645c46cc83cd092212d47e48f4718c21874079818d263e141c9668d35224a40d435d51718ea630e282ac7130e021c5482a8da4987330e43898eaf0de61c541a38f0521de471c913933920223af47a88f25204e0cbc8b885070a2a399261ccf5f0df5414638a90510e263abc61c870b0e224b8c13392271e0a43bc8088e95238e38c49638701070642848c6928319e24156848923d01fe3ba28c6c32f231a4732963d2270a5e412c2834e8f8e020e0c74792c69fcb3f8c07f8fe4a0a31bec3798f5ea09b1bec7af86f3244e3abc7188c811e0a1c448268ead204e141c98f82671cb2396c17687130e2a43bc19790111d2a14bc89d8701197e0e0c8508e8f2589413638883470e29413e91e8da4a69b37a438a4c3998723c1437987110e260a348fa934d0e02413c825d2cd0e25413e61c86f30e223c148fa871321de471c3809227051a4d3480883110a0e14bc71890ad1d4a1be261ccf5f0df532068e387110de63d7c37d4e178de6489c6bd52cda42e409c78290ef244e4b3437990110e221c542ac85550aae448470b93390a6614b47a88e0b0df61be46b68e3120063a042858efd1cf6320461c84910e1234d499383cd0d7a1afc7e484b5209e412c826905120aa184c6198d0b20464c1c2f38c771f6a10446588dbe9c2f2d0c90b896f225640c49758e17204e3c1487789e5244e3b643858a63187635cc37b90110e2a3be456b85590aaa155c6f48e131a8e261c47c86fb10b635b471885350a5e30648a189ad0a163bf487692f907960f1424889271472330c85e90bb25de4a1276ccb43242e25bc8958e17204e3c1487789e5244e0a346bd92cd20221bcc76c91f515ae155438a8ef919e21c444d68de91a8e364c99c912111f23d4437d885b1ba61be468087091b1208ac73d8db5058638c458a83a70a5e2c2c77e8d03198d340637d922718ea366479f8d0098773c1487787110de6489c6bd4ba99752445a8fdcddb051a47ec3854d659e3e35926d2c38319e147569698f729e0b1bfc78286870e161c4c8b08d17248547868f08710985313bc6144fd39fa614dc7404f059e0a1bdc7af86fa9e0b3c148ea90270df63d7c37f90490e163b645328da516861bcc5998ef91a8e1c546f4871323361c4458a92271d5e30ec42d8ad71c9a25bc7b8914b124a23e47a5848b1dfa4ce43848a39202a316c96c8d271e4e499c1868cbf193a36d48b692912066243495192eb123625fc4768dfd120225ec48b8f851ac63e0c4bb8f8722123dfc7c08cdf19d234e49458987068e3ab40ce84b7096627948088e3d1e9a0f147658c430e0226bc952884723e23e5c7d08cc91f7e33948038a2d1fda296452e8cc71ade3bcc58691870d3a313c435528b89161bec7af86f30e221c4c75792271e5e4a2c99e84b69c2f2cc4599932b8db64b8a8eace4d17d61bfa945c701244e1c541c18feb262a4a2c70c4e4da38e1c443798f5f0df548d69138393051a48d48e64d4d9982463c95652358e160cbc91a931f0e163abc6a650f599b6443a91ac19d244e3abc718852f202135363808715244e38c47f590a121f94b8e7af86faa5171c04196928b25c648726b9cf5f0df539f66038e7c9fc74cd47748fe298eb489c7578c75200630649005147a28e1ab2850c715053a42828c6d31f21f93da69138f691af547c638a838323e1364e6c98712a21323e47ce910923194bc638a8c451ed2279c38087130d62485c8138de925e21bfc49392450e16298c47c8e311ada3cac65192a70372216c6b98fbd1cfe35342078c890e1228e437c8a21246a2b5c37890f51c9a067489982b91ba148d64d6921712de1c04895903125d63564951897f130e37047b38f23145e29146618d5112022474996897b1bda37ec7658a2b148229747cf8f711ef23e4c69f86af21762c545a1923521b23304980918f1f2e4bbc52b8fbf198e3e2c5138d45147a2b6c5298f891e422b648ea8ced1eca3be291ac987162a1c4c90b896f204e336c74d92d51ac625dc7ce8f971f7e4ad46638ef9240a06741a392811bce46f491a8192a5e31abc6229027249e1c4c9288dcf02562c546f48f6913ce4bc497ac48b22b14bc649286af242e1c0497890bb208244ac81892eb135a25bc37886db1df22b5c92c88f9240a28e42458cc7096e41ec74d8cb111da288448092f52655311658a86b1188a1bcc38a86f11c2e1b6c77c92051bd2279c56b8701225640c497589ad0e261abc90b896f1ee21bec42d8fbd1e6206e46a988f91e0233dc4808d151c8a35b448e932d0e1228e437c90bb253e26044bd8cc71ef23e147c98f671e4634e46b989871bda37ec7658daf1b0e36c465e8a651cf6323437f8925149e3d8a6d7cde90e0244ac81892eb135a1c4c357921712de409c64492a71442330c5158a41256a3efc7cb8daf09ee44d485f92df124a14dc7188e7aa26b44ac81892eb0dfe) (ReplayFast.packedGroup 6 0x466c4c389271e4a331c8bd92a31976330c4bf91bb1aa23dac480891d1e22293c8c790f7221e48947d68ca722cd38ae38a8bd923ba1c4c92593390e2240a418892451c5638bc8138bc9173e45a469d8fdb1b3a1bec695850703724c7c943926e9fb31c545ec91dd0e26492c81493391f1a1c443858311248a0a347179027173e45a469d8ea50df230fc3848d15226149ae5ec91dd0e26492c81493391f1a1c44935870b062249141468e2f204e2e7c8b48d3b1d4a3f6437c8d151a7149ae38a8bd923ba1c4c925902926723e34388926b18da334c3588cf5244a3eb47318fdb0e1216348c886f11b3a467490d81b90df61d6c8148f011e123c9415a90d320ce4af48c1ccfd1a9d467693593390e221ac481492251f5a163437c8bd923ba1c4c1889245009e46748b5526ba4d61c54389924b20524ce47c681b707063c0415782b51b0a36946ce9182a4d71c545ec91dd249640a499c8f8d24d63f6c0dc8f0917aa2f1a935d24b26723e34388926b1ba20ad47ec87511e0149ae90b896f26721c44357902716622d0c92590291f1a2f6438a8ef91a8e26b46f491dd0e26279c1878d8b224e2c549798cc724d63ff43788ad7037245547808f0910b6306415a8d1525ee2dec8d5870911f2261c62282611a2d2dee7849262a4d74ce49258f8d17b21c54389871123ba40a40dc91551e122f566518f2aa2ab40a45e391550ea23f646d182b5235631125e3cf091c612f6638a924b0e261c0499c8f8d17b2409c95f81b707063b9c6d282b5178e3c0408d8e9f17aa32ea5ecc7010e2640a47ed87151b3a06cc1c18d8505560abc6098da51e02046c5e4920c9f1b3c148778712a4971bec38193390e221bcc7af4d1fa42e143299ccbc50e06067499c8da322621c5270dc3470e06067499c81b91b320f3424884b52262471473f8e1b1cb647348838d1e9a7330fc3844e49891e39227becf7d1a72492c5174f399e721c228e8ca2123a145466da8cc8a5ef4bdc37d4e699cd2454291cce7b0e1146468c892389f4f062c4c34ceb8e2a36d467592b8a12f3dac81892eb1da235444808d6512ee3e746ae8f95124e3e64820848b212e41247d3911d1f19471e6fd8f81135e3e746b2897699eb489467a50458e06411438886f31ebe1bea8cdd12d1d8642ea68bc52f26063bf44935045a08a1c4c3818f050256345c6e7919b0df5345e38190451a2e1c4a822c715124e41141a3870325c61bcc38191c7244e2f6477c901124d62dec389896f1ee22d0c7418f0513ca2ccc6a3906f130e23e442d9235065e0cb463d91cd22f63754248931f25d6449c6c58d5925aa33e448d8d951ac625fc6fe8ecb12ee37044bd8f871f3a3e0c7bf90cf1f263c8c7df92a51462401c7be8a5d1f423394380838323e248747298d8517463c2a672c9e50e063c1442d91c712de4b546b189771f3a433c7df8713065a362c913902718aa473480892e3225614c466189ad25a63dcc7d18b151f321bdc85d8f1b15ae331c67291e4a46b2f147ef506f8e061c4c8378d85246a3f7c155911ea46b1c0c389855520de489c8e68f050e26487408d92351d392f66757870296f71c0c97186f3178a3962822cde9124e1c0c38991c712de2d0c7418f05244e27945e288f9208a2dec813832f065a0d941b18ea516661be45ec8ad7162a3be46a3905124e241648d191bb209a1c2473584b31e9e124485d8d8b198e216c757917b258240448e689af0a6226b2826cf05209a39ea828c3650e061c4c8e3832f065a0d8c1aa8bd9244e409c4f283930a06124424390511b0a3abc9355051a38e25bc7828d8b19f225fc47c91272522246c6fe897b1f0a2ccc5a18ef91a8e2c5485d8cc7051a298c3858ddb15ae489c7528de9053a0a7c75391a3237640c476892eb1aa2406c9808f7f1f023c8c765904d254a471c4b78f051b1633e44bf8f7111f2449c948891b1bfa25ec7c28f831f2628c47be8fa120a21c2451b8c0b05e20bd481f8d2f143e28ac52092b51f7e3e5c63a89ae97b31c0c37b92e296f71c0c97186f7124e1c0c56b8b7b162a3abc77c870316861c4c97186f31666351c47c91c7178a37a44b78f711e0a489c4f2901117b2261c1a38f510df6216c6e9932f0df22de4895904b258e40c46a98507229a140c718900325d633dc480852d0a6212445328e7b25462474996890f135a42ec3848a3712fe25ec48b8d41198e48046e08ded1ac63e4c6468f671bf625dc5278f231f212de6389870120aa301c8f84bd98e263c14837855517b241525bdc703244e3abc9355045970e41145bd8b79028e052c81e930aa08b1c0c8e392271b463be48089267170e23e46f4871325c625bc7b88b431d06414478289e5162a1bdc3798ad71666351c8228b7f175e2ec45d990c1121a238c8688cc719f24a4414e82ad056225fc48d8dfd12f63e147c18f9317021c044d6912b268615548258f6720620dfc4c38ea51e464bac6f686f911da37ec4808ecb122e4a945188d631efa25dc7ce8f971f7e28b495b8f1b1f323e8c7b992d31da236d48dd8cbb19a60cbc6c486fb10b631d46618f3f229a4a9c7188fd10e160c447284b818e2636941c183551b194116381871325c62e1c8e3922724ce368c8089051028e47ac0a6814b21a2411481e8c0726162e049978c230e020e0c9904c23a38e489c890904b1846140c19284911c29)) (q (ReplayFast.packedGroup 6 0x32040dc8fab068e3bd473f8bdf06fa3c94093870905da3ba45d6808100f63aa480c8e3b1c2a0e5490792bca4af2e7c0cf871522d23eac6dc848f0df2368c2458b9f1a86495c0e486fb0e2a12448b49217237239fc3848e7b250238c47f4910b190638cc30f8dcf1e560ab491e870101fe47f2719cfbd0a521baa641cda31cfe1c2437d86df1906373c8698f2b1bb60adc1568fad2032079c1ae8e329fd338c484486df1906373c8338f2b1bb63eb42e385c30d5536e60cf8b9f1a86485c37d8bcf1b3212dc725850d0df21c2498f8e7b250236e47f4870103663dbc89d8d91197e42bc9268be29fd3350c5cf8bcf0df2067c725931f03023fa47188c471832335477b90af18be1c5266ac0811af2335482d834b1b6232f430f8ca1216a4d027f4cda322dd36e690b8d430a1a146425b4d43a3ba350a5e7c48f179d3cf60cc8f3d1b7136b63899169173e36b4388819f1f561c526d6c70123ba1bfc5cf924f091640548a591ed1cae497c38591691b5a3fa4734909f1b321bea84fc6f919fa1c2c8ee8709213e46cc11591651bae3f0428686fb09de14dc7d78bdb05853ebe8ee86f11f5e188c85b8ca3246536b638091dd0dfe2e7c927848b202a452c37c91ed19fa395c92f870b22d236b466d8e810e12427c68391b304563c9c0ef8bfb22ca353c800830702f232fc28686fb174e1c547708c5f0de23092740d1dd0dfe2e7c927848b1cae3a0472e91010d553a068b486fb1b06189468a82ba9a0f1c248d98d06991f323c7405277a4ee3f6a8b5c5371ff145a638a8bd90dfe122c3898e5722d2304c380925f0e1634248b59242a2d34ce45988b431df2351c38a8de922d22b5c5ec86ff0916342449287132052492c7c689e722c233fc80a914b162a41243858307061a3ffc6498cdb1d36300c9798cbf121a331c6da8cf92066355c975929711da246c6fe89811932261c8558dc10e0226b47c18f6722563e4c7918ed11efa4b4c48189171ac625f46f68dfb1d964a9484c90bf935a261c49286ff242e25bc47c90bf25b532665ec86ff09163ffc6498c991f513ffe5ec86ff091634248b08cff20921c2c38a87131ffe38343808e19204e2e7c68c4e0d97b21bfc24593390e2213947064fff8e262f6437f848b1a12458467f90490e160c3418393390e221c549259029037242ac380907b0d5e3f6c6ce8d190a1a06647ff50ab8e2638648138b9f1a31395e37f8d09051a365c38586871cad45a699c87110de22f6437f9169205242ac2458d09249e451c70e4bd98df640a499c924b1f1a279c5ec912b20624bac47c8d5924d63b7c4768901123a4a7c99689812126485c4b78f7112f63e147c18f9323ba46bc2728715204e384c38886b10d5e38ac5318fd9162a37a45a18b311dca35b48cd8efd1df242044938d4715ae331c807870914720974130885b19764b5466791bb1ac63db44bb8fa31f0e3e6c7bf8f811e463b2c7be91671f7e3e5c7ca89ad21c646a2807cee52052492c7c689e7225640c497588f91ab23b7c4768901123a4a7c99689811ee225ec7c28f831f2637a41e684b5201e12948c790d9122e358c4bb8f871efe3c8c7be91c710b64ab28e3d2d11ddd49ae849921712de4ce438886b10d5e409c7158a631fb2492c93588f9162a1c546f48bd923ba44ac3898b4320523e344f38b31130e06e437d885b1c9235b48cd8ef91a8e331c8408ad7238e34547a58d992652249c24991ab146e1d6c10281ff1d8a353c8dd8119024e243477389ad267546ae9258bd923ba1c549358fd921264ce438886b103721bec90b8d6d20523e344f38e2b14c6409c357896f130e216c7248b1523362cc45a18ef91a8e331c8408ad7238e36641e684f7096a46ac895903125d623e46ac8f4b124e4a8c4bf8f711b823e0c7c98d152652354c480891d265a25ec6f68f7f1e463df49738ecb1c2637a45e090971f7e401c7ba91d724f146ae813871320524bdc9648c19051209846d291ab1f6e417c8065097a0524ce49258f8d13ce49ac389871503721bec5ec8fd91c56298c84990270e221abc358921712de261c42d8e491ada2c548ee919b16622d0c77c8d47198e420456b91c71e96249c47c912b1a2a4ca46a9890120624bac6ac891d265a25ec6f692e71d964a8c4bf8dc11efe3c8c5188f711f063e4c7be83cd096a1be47098143028a37a484b8cc31ec22dbc007801523d62f5c65d828904c237446d28ff1061e32c46714bd7a05209745eb91f71f6d2f068ee912b199e2f048dd916722f6425c7df51c79ee2384c895903125d623e46ac8de90e1228e412e826122f632ec6618ccf237635447b589011aca2474996897d12ee4a7c4c08f851bda3e747c18f7f238e3e4c7918ecb1efa459c7df8f971aba26b4493812b1dcd459e8038f75256a41dc8c78a21143e32f42cd8cc0a1031c4437885df2101424e7158a631fb2492c47c871517b21c4c5a1933916623be46a39093173e384c8b3870904ba098437d8cbb1c92392c37c8d79033231fa8b3d02924963e3468a9228a1274774687909322cd34e69698f10a127177492590291a2a4ce47ed8d9d1f1a1c440dc9131212636146c68ec30556385486386aaa2cf477468793390e223a944b790291cc61bc456b8fdb1b3a44ac81892eb1ab22c546f4924b1f1a279c3848a3904ba098442d8d2b1a32140c761914d0372) (ReplayFast.packedGroup 6 0x409638a92f10e26307c4b78f710dfe4bd4531907718e631dc6d890a720624bac9a68cd70e06279c0dc91311e02067437d885b11f2354c6ac8901254624744bf8dfd12f63e147c18f93204a30dc38089af21c60e0c7b389171e46358c7be89771f0e37ec765921119862f147cb8fbf1eea2b5c6d58bdf23cd48463808383108a45ec0c1914924222f3408d8fd4a04b1c4c38a92f10dfe1c0c89890a710b6354c47c890103723c040a181450df606744f38c1f25ea298c66b9169204a30f4903909b22f60a248c586ab22c2431c6e88d3aa137124485b8ad712de429c81892eb11f23564951897f1ee224746fe897b1f0a3e0c7c99077269a426c1e68625251e12d48e3867d1bda44747bf92ad1e463df284dd0a71986121c85b8ad712de40c497588f91ab24a8c4bf891d1c9241dc9a687091472426c20b8415096a471c78892d31ed63a6c8dd908f241e3b1284dca390e12429c66190b722d22b5c7d88bb912de40c497588f91ab24a8c4bf891d1c9241dc6398c771b624d3484d86ab241e176415e8ec5054246ec69c8f6b183247747888ff9130e30542728d2b1dba1b4425a8e291e91426e2488487216e2b5c7d88bb9214e40c497588f91ab24a8c4bf891d20ee31cc63b8db1269a458433e908f223a4b4c78889872136368436183c508363fcc6bb902709ee13ec8bc90910a561c042ae8c191e6a467c6348ff6a40f42dc8b48ad712de429c81892eb11f23564951897f123a39240a1814520ee4d342598d99082a1c2451c88471986481c907867d22ad481e56b896f214e40c49758d59254625fc48e934d057a3b1415091bb1ed63c444c392071a734d348538701135e438c5be515791f21a0c8ab911d130e34e261ec6fb216e2b5c7d88bb912de31cc63b8db10d421a8c61e84b3096e0f146558c63245e467c75d92091d864cbc6604c3d8d461a8437d8c7318ee36c486f8c3d078a48bc8878699233e33cc75d4c3da1be429c81892eb11f23564951897f123a1bec724885b14c641dc6398c771b624d3425a8cab18c6443c9178c3d186630bc25190731dde3d844c386251ed628e47885025a5e21bfc38987030e2a1bec85b916915ae06e47808e4911f2050c0a2885b226206744f38c1f12de4bd4531907718e631dc6d8934d214e335c84490250922364c25a91ad1956315c72e85dd2316443c48782bd0e1228e414485ab196a0a84151917b16fa3fdc60c89ae9b2712442438e1521be2ee438a8c7318ee36c41e2841b1ffa36a46538e5f2032443c6c982a30d2616ac8738ff6a04b1c0c38a86fb216e45a456b90a720624bac47c8d59254625fc898885b1aa6240448e81b91c9206744f3934d0966366425b841b082a28e47fe90251cc636a44238527204e330c4c391fb1e220a249698f6b192e46ec70a8d70a55325dc7c38dfb1d963dd47df8f97260b3e7498292a8986f31bc6398c91a3ba469260fcc811c961c0a730c7150372398267dccfb1c614bc69788c1f192230dc639904918ee36c43438ebb0bb21a1c82486fb1a12122c78684b709b231747a44bc591f24c02890c8f912013ade8248c7318ee36c42a48ff8a5e341246398c771b6234247fc52f598e631dc6d889272092342497a91f90df5407e8ef901ea5eb249c6849049124a31cc63b8db118de1c0c97a87010366122c9848ff91d324bc297acd09209231cc63b8db118323fe2978d0f1203e047478452df86621c425bbc22b2579347e2728d1f240d49a637d8d9b24d233ec3a88702a4d3366c2a492690ea2366e2a48d9b1af61c0c78086fb1b4606740cc8711091634645bb850b24831524920902709164b7c296853925e21b6497a4fb98df23ee40f18b8f197531ee8dc90669af7366c6bd86f319023c142a487111d5e0674808848b18f6142c2978e3120061c2c6ed8eb69af73d7c37d4d9b8e26366c7f08f050a9238fc640848b1af6409c2814d7b8a9235ec379871122422f147a84d9b9d5e3f8272bd0ef1e0936b690b896e9c971c543898b9f1c96485c6d68e571b35392e38986fb1c962e7c9448bcf1b721c046d287149b73485c5cf8db925121c447718da31a8649143858e311d6239fc38491690df24cfc0cc8bdd20ce33f471687150372384c7664eb197ba1bec38887151b4a3ac286ac90112393b8e6dc9289173e06648b487111dc647ee9228dcf0e1645848c586a6a5131c54146870b1a8606649448da30df638c48fd86f901ce06e46dc921717ba0ab413f871121aa35e46c283831d631c04795861f1d6235da6bcc351031635e48a250d5851a1c2c6a181992512368c37d8e3123f61be40738c81037236e490b8bdd21aa3bd4144827f1bb61c445cf8ecd0e02053c07381b9033247cc79e861f06a249ba766c6fb1cfe1c2471886f9242e4a6c79591850c3e3b3485a8e0103ce064c0b78fb89b732e7c6a1819f22d236e4249848f0df2495c8e79133211243fc36f8ea90e2a384c8b78ddb05120ab40dc83471b463f3c80c837d24de2eb48348ba91a2a36f287fd169033e2e7c7d587149d532e7c38a8dcf22de368c5d65133973e067c6dc848f0df21244243849322d2320470a8715226606e47d583471b463c9480c8e7f1d520ab415882b30e12060487f81532579473e8e7870aa4af067c640871522661c546d19257175b0c443859161173e067c6dc848f0df21244243849322d2)))) (q (q (q (ReplayFast.packedGroup 6 0x38bc6068b72a3eb42ac37f92f10e161c4c1888c6f18e6489c72b86f319024114388871523ea0d1c3808eaf2096404475e85550a064314283849319fa35047f3902904c63d526a0c7131cae2794978870b21561bfc37b91f5135a32044b78f710e02489c75790110aaa261c6a08f93124e412c37985070a5a243c67c897f1b823d9c7918f7d18e631bc8d28c8d149e3154281885b1df22d0c5998d4715ae2c5453290a720624bac9a68d5311f233dc480849112364cb448b90bb12f6358c9578cc69fcf3f9c38886ff1d1a3a1c72c8e5b181a309c65f52bba57636d49604c198e0606740dc9328a15734248558c1924821c0c82292671af5490692087110e2637d460c90ab0df649043888715068e49a47568f4b0e1149062458c191b4642ac6848e4b0df63b0c5f592410a1549a60e7926898334bc43858c1920c61c241158713051a45a415d50638df60f347864c19a156306483190030df542ae978870b0e0242ac38a4c8f991e3f3a801d0b7200538266378c731c12457a801d00323323f328fcce5703663f82978d2f1091647e43818c7318ee36c4978904920ee1c040d98c6f1a123fe48788e990d0e407a83bcc190a923fe28fccc7318ee36c491392f1209247e437d52f18e264bc438190771c2e4bc4381922724a61bea83bd2f11d5e1c0a812c3511cc14bc63898e5713ce1bfc978902514c6249c83b90a720624bac9a68cd71c9625bc61b8701135e06cc8718cf910b625fc9088da30182032c66c8e3f033a354c3888b3111f233dc4808e7f22d2246c80b89170e1228e44bd8d631f0a25dc7b38f87260a3c8c6fd8f971d963efc9528a2d200e296c52b8f9f1f1635145a18c590de22b5c38a8ef915b60e0c6a390eb1f8e3c7478d8ad91e423e245298a3d144e446c8518ee92122304c5e682ad056e48548bd8cbb23fe06148d48fe31ca62e5469e4fe38dfe3ba43848f8f1fc632fc0228eab03ca2ff407c8b6697eb2fd47bb4f8f8dfe0c247c74c598e2630dc9788cd90e2a1c040d986ff1c7e2d0c0ce838321d6316266cd2f10dfe1c4c61b8701036645a458a9211039e368c7258cd9262a1c545998b150e0206cc37f92f1068e0e0c72d90eb168643cc6638d471df14c5638081b30df6392473f86f90e121c5498a9281068e0e0c82a8d91065e483266cc70116622d0c38a8ef90706351c8758cd8a423395c7258701036644bc0ce8b1516622d0c38a838321d63be46a38cd9998e33645864c5996621c5458a8e4b211233646638d471df1336658590f30d2a1a6c66c830f221e33048f38c590a0930de61b86fb242206e438a4c37962a392c3888b3123ba4bc48cd8cc71df22d0c6a35025a04a30dc38081bd0e2930de61b8703244e306467d86faa04b30dc3819227204a306467d86fa986f1c4c37f8311051a30dc8ee870118261c5261bc6ff186e1c040d99024986f30647258e5718e631dc6d88c371ff2368c2e585c523d206e438a52f18df64bc497a8714a5e31bec9788c7318ee36c460f8c191d6e477461b8cfb1ff21bfc6d187030b96171472591e98e064ca43538713248a38bc18891e8a6534ca43814c1fa5e2307c38a50258e2a307e3808c1f23ea3c1260fc713183e1c046398c771b6231bc1c190250dfe41249848ff91b4643c49148e5302c23d6c77e50258e020c441468c12983f1c043898d09070638bc37f52f198e631dc6d892f10dfe1c4c60f8715204a1c4437d92f524221c041c190eb24a6489c381819d20fe458c6d18ee92622409c1969323243a40742828db720d23f32929c7150e224bd49088701070631bc639925319f643c4729816102be3b048e68da4a4a71c4497a92110e020e0c1a38c7318de1c0c0ce907f1b4638c48788e5302c24734929521198e631dc6d88c1923ba30dc67d8da30e06067499452f5837206f43818701244e306467d50258df6409437c848f078e12ca812d0251b4639fc8128da30e2a4bc43898c1f12de1bfc97a8c7318ee36c4853903125d64d3466b8709147248445c2803710b623e46ac8c3725fe39b438089af15ae438c1c1891b19be41140a190ef096603044f3848f092212d469c92d122f6432c14489011b3e41c464e88ec99bf1c4c38a8c7318ee36c48128da3186e1c040de92f10dfe438c4d78c1f12de4bd4531907719be395c70b4cdf9ee2429c81892eb1ab24a8c4bf8f79123637f44bd8f851ece337c42d934d13ce3f847918d531efa240448b8d6325514846812871525e21c4c60f896f1ee21bfc97a8a6320ee429c81892eb269a484438189e7037230f48ee8701135e438c1c18cf912fe3de47c98bd31c7e1bec42d8d5311f233dc480891b202e245c4bd8d631f0a25dc7b38f871e4637ec7be8ecb260a3e5c7df8f7515ae1c5437882b30c4636a46c24bd3987a4774380921113ce1c0c51c8709204a1c549788713183e25bc37f92f519ae05140a188f90df63924060885b17a634e456b82b917be304a5e9c701108a211c8bd808f051245246098da5024e04945e98fb8987b484438190251b464bc43898c1f0dfe31cc63b8db1187a481c61b8700a40f1c540dc838318e631dc6d88c6f1c6230dc878901d1ca6046c0b091e70a0d30f638987150e0606e497886ff1b4631cc63b8db118de38fc7188c3721e21c041c18e5302c206148e68d12a4231bcc7af86faa04b40943798f5f0df5) (ReplayFast.packedGroup 6 0x6748108714a06f40dc38192e38de64b8a81bce4b1a31475e3848a3723ad47567d18cc323a94af613092bc9b4f09fc6d34de19bc21c0a822d1dd20892f762838bdd0dbe0d1c19790371e4a42d25eec6fb1a5647d4283931f229a2f7496b8cbd24ee38046cdccd324dd411630a92d69e8b3d1482286f30e061c540dc8d9a9e8b1bec8228f451b3645f60dc8714a08b411424586fb22fa1be477a90270256152475187090e2642b47258f17249e3874824916b0a153bd62a4848b1c96140a96bc61f25ad472e0dc8e5713ce47d4245848f0922121c37f89270df2472c3848ef5183248a43888b310df6216c58a896f11f242ec5a18de91cf6422477c8d47198e36a484086150c3e32f46678e791d8a397485891ad0836388a6d4c711211247d46d48e631ffa1ac46d992f71cba177c56b8ec51cbe329c8dd83830e0226b486c912b25813bd66d191cb0e12122c37f848f0df2121c24881b923ea1bec77a81cf20ca0d1c9408de720322e748448e151cbe47c41c0870123ba419c7188f2b19a644fc85a8e4b206e141a89fce5f06fe40a430f913f1ea241e465f91cd1d0e41a25cec48f0df2122c73d86fea033472c384848f0df2122c37f8e7b18da4d3437d92a723ea06e48e587091b463bd424586ff039e41941a38de70922123c37c92811b162c5447c8143028a121c85d885b1472249c72b89e72112385477c901923e22e7438089ad225647745a18ba516663ab46a39061173e0cbc6638d2b1eaa2df48dec61115ad2e9630a8ca30dd5379e24586ff091e1be494086fb204e3ab436e86b11f7a498c97d8de703262e948b491bd22260df2832cda323961c2424586ff091e1be48fa87111cf641947318ffd1f7a13ec3588ca31a0a38c2832ce5713ce122c37f8da31dea392c4b78927092241941878d8b19f225fc7b888f9224e4a4448d8dfd12f63e147c18f93090e1c4424786f923961c2473d90891c2a03040a28143037233ac81992eb11da240448b8d6312ee3e1c7bf8f231efa216c8848f811d964a947d086fb21022cc48fa861f248e32f473c84fb168638c47958f28a0cb121c6d1849109161bfc388848f0df2472c3848e7b2112385472586fb037247d4832861f248e32f47118e799cf2397c1c18701240747748a64e23a04e13ec78b8ee71c461c02832c7111cc636a46e882ad20314206388862321013bd66d1848b0dfe395c0dc8fe11686067438888f91dea472c8328bdf13ce3bd44b7848b124e1bfc248830f1b1633e44bf8f71224e4a4448d8dfd12f63e147c18f930e22123c37c87091cf637a45988fe110b647d456b9203244a4bdc96a8d6312ee3e1c7bf8f231efa38b48ee8d25135e21ac6fd93051d964a947d08f289c5b122c49386ff09220c3c6c58cf912fe3dc48939291123637f44bd8f851f063e4c42d91f5244a4bdc96a8d6312ee3e1c7bf8f231efa38b458a831114c6458424390bb234e1a9c2dc8ef9149e351c66392ad130e062463d8f332301480e56b89e71dea25bc24589270dfe12441878d8b19f225fc7b891272522246c6fe897b1f0a3e0c7c98711162a0c445319161091e1be43848e7b1bd22cc47f0848721761bec42d91f5240613ec27b86b11c623f3c97b8cc521ba4b541e284b11ac6469c353897721be16ec77c8f87149e351c7bf8cc71e463df4956898716f63afc84186d30a56319487052038916249c37f8491061e362c67c897f1ee2449c948891b1bfa25ec7c28f831f261c4459886fb10b647d49018e630c3e4bdc6f18d551aa6330c980901b1f023dfc6748ecb1efa4a947d08c911e53122c37f831114c61c044d783831f2e43ac7df8ee9200e28b466d8a5d221e3e7c8c78bf4a0cb122c37f8da320ca3ca47e7919709f61c0473c8c13242a3b9a794cddb1e2e304c9018e630e02477479451cb8922395c8b486fb079a39b460c8d5f23961a9c3548cb3096939b637d83cd22d247d46d18d151cda39fc86d861d25f61c440ce83471bce396c9a351f58e2647d461f92e318e61c24855870123ba1bec38a8c191b46386a855cc730e1242ac6cc86faa15731cc3848c3f21561bfc8fa871325c61c0c0ce912f1b4639fc8b492f10e160c44249848f0df2013c80480ff0e2a47c41a38e5b222e3962639d0ab0dfe1c4c37d92f11cf61be41e3848f096530fe8fa8c3f0e063d7c37d4c3f8e2a1c4438990ab0dfe4bc43858311051a374472591f50df6472c3848c3f0df23a9460991dd0e0147d685586ff25e21c2c389831123ea1c0c63987110e2a06e41468e4b1c5e374437d8d3b250e2f3c73f92390df131ce8fa870321561bfc978870b0e260c4463986df0e2a30641468d151c8a3ce2639d1f50e0631cc0dc871498e742ac37f871325e21c2c1888c730e02317c1468cd71afa1c4c85586ff25e21c2c1888c8f1b85335e8fa87030e2606747eb8da318e61c0437d916919ae42541a493170e12396419783cd264e303425a90b30a4a4b82647d0ab0dfe1bec978870b009e1be424783c70965317e85586ff23ea1c0c0ce87131c7e048c24992f10e160c4414686fb1b321c2472086f9078e12ca639c71321561bfc8fa8703033a3f5c6d192f10e160c446378c7323ba317c6479009092646947048f170a05323e67e8c8e98bf1c54978870b21561bfc38991f50e0606748b491dd068e3eac72c8e5b204e2e7c2838c5f1d0e)) (q (ReplayFast.packedGroup 6 0x4a945158cc71f42290452e8f9f205a2b6c6a28f8b14ae463c85e9175198234447f950d9a1b21be45e786faa1b33fac4c38dad1ee2493c49386ff206e36ac895903125d623e486a8dff1f26356481386b1248a1c2c9a68b1523ea4bdc8ee8a6315ae1abc86c8c9b19b63a6c85d88ed0e2a3be44809205123a4cb437d885b198e25ec6ca92d51bda3b2c6b18f7f12ee3c8c7ce8f7d254a433c7d08fbf200e28b48eb92b717b213dc2778ea31472459a5eccfeb124e1bfc6d6903125d635646ca8ecb25aa358c4bb8f9d219e3efc5168713206e36ac5ec90271be22b5c90b8e0b0a16124c8a889ad25763c6c7748f9923ce37447d1837f05123db465f91bb03ca3b1465d8ddf04062ef28a8cfeb124e1bfc3898dad204e3b9c87191511dd143667f589871b5a3dc492789270dfe1c4c81b8dab225640c497588f921aa37fc7c98d59204e485c35892450e164d3458a91f525ee298c56b86af21b2246c6fe897b1bda3dfc7918f7d1ffa0c3c89391c510b635b46a651c5a06e2c54357871525e6331c8e24ffd9fd6493c4938dad0dfe40dc6d5912b20624bac47c90d51efe3c8c35790d90d6247d497b91dd204e4914531870b15ae485c5c88d6d2336330438a8ef9231e481442d8cc719862f149588ee713594ac67f592b0a3733fac81b92170d62493c37f87131b5647748fa9027248a1c2c8dc8ffd1df2481438a8de90db21b4458a8dad225640c497591231dbe23b447c8901123a4cb44bd8927254625fc7b890d51f063e4c5ec91af09ca4bdc5318ad70d5e466c66386fb10b6498c75f8cc325aa2ee47d88e291dde358c1e283cd12ee42f43848a391f0e3dfc7c08f231d963df49528f752056296c7df8f9f205a2b6c6a28f8b14ae29045158a21143e428c65490d9178a3e5c7ca89ad1bd6363c7734ca99952166479a8f1723924d227fec7151cae1ac438991f523ba485c7fe91cb1be53ff681b86c51ffa185437d51b99b4646e47954d8f9b6a3ba2927c48b242e34249278d8f228e410435890371e8a47d465e91e1236a3a2a7a2d24f1a121ac490b91f51b1e32f430a86faa28f451c92790411e8a47b4824870b1a12452c37c8cfd0e2645a41468e41213a1c248728bbb0575439672b90e51a29451e9278f45208234243579161228e4052927ce571a121c4c813870109161c5477381b7070638648b08dc90e16412467f812b1ebe34247849250a083122c72b8f5f204e410438087131a121ac492787151dce06dc1c18dc91bb6365c1448cff23be04ac80e8f09220a3f32820c7130de2122c7f58dad1ee241047a2892519f225fc92f870b204e1c5470c89ad1ef23e4c3578f0d22c233bc85d8b15206e3be49028cc71bd234248a58307061a2b5c895903125d641ec66d8e9b197e4a5c4768db512363b446fe92d312f6240c7c289171ece358c79189771efa3e1c6fd8ecb254a347c85f525f9e8a122c92f4f0d9e1a122c7a54f0d9b463c327a5c28d0df63d1468492171e96142c3848f271fa53c363789169051a0aec786822b22ba1bea720c70b051a390285bcb31206e2cca7f2ce571c9625ba99acf8f266a3f926d5c7110de21c4c5ef8dab0c461bea6d5ce63204e360c6d54ead9aa24482737c0f91cdd36ae38a8dab1d5a1c4a6d5d1dd1dce1c02756c6fb0e123ab47738dab0df642dc38886231f7a1ac438092171e0a142c6148c8b25023ff2782ce570e221bc48e54ead9cae40dc0ce83471d593fae7af89e69caf3d7c3814c81a3ea4be437d4f5f9ebe32043898e571fd63c1491391f50df63abc6e9901120961be4963914d19f6480491c4feb9d5e1c047af92270e2a3fac7828713070638bc38586f31c621c44850918d1b92424482a8289247a0c3c6fc834321fa0aac7ef8ba91b193d7e7af86faa5d31c044d790e325d13e0696a8d6312ee37ec7c089af135a3e6c89590e323a947169028ef89e5747747958e30a5031bc438852e39efe3c8a86acd59254625fc6e08f85130e25ec76f8dfd11da435298cd1dd263140de37d90370dfe1c4c9718703033a4a041ad8331238a38fc9718703238a368c38990370dfe4a04198832d065e0d6c813819d0e2a06e499191dd17b94c8e38a870126460e0c9064e3f8e2a06e471f92152492452681385051ef64c7c8a451c5a5c61c0c0ce932903721c52940d2e30e06067481b86ff248a1c2c971870325021c243128e7f079a17748e28eef1f622ee491f8ff11f6612cc61a8ca51e9e12d47db91ad19561a846318c5719821c5474b8cb520423bec76b900aa5034a045e786f8a5031c4c971870325021b7436f91f51c964114380871520fe06cc73a83831a254a069408da30e26395c99481b90e294a0681b86ff0e264a04133904f1c963d5c176834906f9413e81b86ff0e264a047258fbd209e47d438990370dfe1c540dc8e131c024c548ee8507263e399489bd13724dd413e38990370dfe34ac3808715264606e48274f578daa1b6c7ab86af1f7a40dc37f871323ea498c97d924917f24c7c8be8197220e12da5fcc50b17f247747748cbf24161c02924d1cb0e292fe65fc850b23ba1c040d9815d249212da81bd03725ae122c6d186db0d5e409c6849158a5af1c5481b92171a121bec245850b263e4b5c3808f2f26724cac381819d0d5e409c0dc8c4b068e3f0c1be9259096e337438482ef229d4b5e81b932b0e06) (ReplayFast.packedGroup 6 0x298c1848927168641847b88bff204e44ac8188c93254e1854731934d1fb640dc4c38c8719161b043788c9d1df2288456b92971a8e4a8c42d8eef12fe0f346e08a391bfe34fc5cf91dd1ef6443c8cd918f198e23e49564c9399a60e448138c931fb6367438a902723ea494465e8d85199e3a9c19c92029927409c5cf9045a3ea411284ad027173e346268dd2511d96346a875c39121d64bac84a8ee899a7334c1c890271926187c8ca8c6f0e023f6c6ce8c31241a046c37f8b9f1a3131be8138c6f0dfe15245cf8ccc98df44ac81891951926187c6698c6f18da31c45a190611ee20e445ff902722c20c44911921b025636d495a811b024e1c2c5318b151f5a249c5ef88f9121a2dac64a858d1fb62b5c6ac90d519f21c248938d9d123625fc47687151df237f47c1890125e637a46a3897b122e331c6b189771f0e4b8c7be8cff1b0a3634150829f1d4e442c95c8e71171e1aac76881b10b6e2f144d68a4f25614656649861f0722409c8ca8f8f0622488c90d870b1f5a46442c68fdb1b3a1c5467f871519a63c047848d8521a6465c8c18ea69f1f409c37f8549173e33328cacc930c3e334c1c88397204e1c047ed90371b3a30c47f08f010e2a36146d190d3232a39fc3848f8f0dfe342468c870b02d605cc0bb8e051ca62e545f786f116ed3e3e38a870107221bc490680f91f1d324e975906125be409c68c892717fe1bfc8b083110e1632548938c930c3a1c2447c8b150c322b5c51c8c79205231bc6368b43194236d45e7926f1a56477468789872176425438a8ef919fe44c46f48ce71d96351c6d1885b1e4a331c83392f921ba3652937d2df204e346437f8ca10236334c1c887010e2a3d84765920c99433f8467f871499274b7c8138c930e160c4468c86fe9927409c649870125d60e445ff9161244a32847d6926f24a21c52937d0271fae368c8cb85c30d561c548858e011b19324e96f90271a321bfc188870b1926477428392eb0a7638c46d18cbe99274b7c8138d190dfe0e44188870b192631c48138c6f18da2dac384926f25be346437f92231f5a163437c919119a61c547b092991bf2363418e8c110e2a3d843849169241a3b4c6e58105046200d48f54c93a5be409c68c86ff0722373c7744c95a04e3254649910f2431373e6e790ea9eff1be43848e7b1a1237847bf8f231ec23c241c18ddb056a0ab415b8c09266a33f47f18eab1dd2465c8754c09981239f41da4c099812496a7c7c6f9070638bc3858d091bc23dfc7918f6110b604147c782b5055a0adc7f18ed51dda30241da4fe381fe3d841c18ee91dce3f8c7f74f8f820a0e0c717870b1a121be47c78de11c063d848388d9120924a448e98e6ea5233dfc7918845108e023438b91eb069e0c6c1da50499efe3c8c7b08987031236346fc9169209139be1c18e2f14c628e47bf87091e4639bc4d78fe521c61c2c684892719f225fc47c9291123637f44bd8f851c8628bc52292d51ac625dc7c392b31456290452e8f9f1a9623b44808f711ef234fc7d090711b2203fc8798c13162a2d0c6f48ad725d23efc5139153216e28f48ad8a4f149a29647b28ced23c6338466492b9237642e41098229257936963808383212236947f7811b05123bfa72bc85b260545268a48e569fd73fac95d4e6d9cda395a7afcf5f265142de85b8bf49cc3398472b4de19ebe3782897cf5f225d392e7258e56986306cc72b4b7d9fd62df2664cfeb1991380e7af8e0299cf339c72b52c19fd64b02976d2ed1cad454e7f59152a55b3fac95650e99fd643a2981cfeb26053efe7f58fbea3133fac8c44d3b9a76395a65fcf5f225d486e7af921aa2633d7c8984ed59daa395a6a3d0b71a8d3c6e7f58f1a9e133d7c7844f61836e395a6dac1451cad4ad60a18e569e47032c72b4f7f8182395a68acd151cad33fe0dc8e569b9f06cc72b52518372395a780cf5f1e013f867af8fe09faf3d7c7eb4beba3722faa8fcd1b91a3141261588eec9a1334248dc8e571c963462684cf5f1cae122c684904925d647e48978da31c96346481392511b9e45840958cfe9cc718543628fda9b9b37343895037a06e398a7edd0371fb54a661a18710a19f0d143884ecb868e1c42937c2ed0e214bae72b819d0e213e4e19787109e330cb43885335a66a1bfa6d2cda50e253d967b290b71e313e0e7f58f831f253de67f58f791f2537fe7f58dff1f25352e6a592eaa06340c497552e39fd64b8a721cfeb1c854b2e7f592caa5673fac9595185a30a1bea8e6ce57204e06e41c183810e024774695914d239a4c7c8fa92ab24dd36567f58e571ebe4a446ca8ecb25aa358c4bb8f9d219e3efc51690071b164a644bf8dc11236359c4bd8ded1efe3c8c9528f711f063e4c7be92b5256e288450f8cc903de36d47b092b9197e30c4665814319ba389466087010b323cd2927cccd23731c5472b8f5f23721c040d98713249e1bfc81392bf248a1c2c77383831b4a40941448cbb1d3e3a3c0af811f023604845e38e5309f6399c25951b9a3723fac92786ff206e36ac4c386b123ea4bdc895903125d64774813924514c61c2c56b89270d5e36b47b89217162a4d3486c8da31cfe1bec42d8a391ada330c8cd8f2b1c624a6c6a88ead248e4ccc1e283cb19ee24749968ca31f7a4a8c4c0897b191237047c18ded14423e4c7bf92e71df234fc7918ecb240a))) (q (q (ReplayFast.packedGroup 5 0x331c6a38ef897ff409c96f8502a25b409c96f8d2a9bc31c546f48e4b22d22c546f091dd225a25bc7b8912b20622ffc9288fab249e3b0c8dc919b0dfe249c7318507263241147ed8e01229a0c24188830f15ae261c792870b14c632746c58ef91902216c94b8cf9168623e46a38cc325aa246c4bf90d5198e4b4c5e28d631bfa3e0c7b98d5d12fa3e8c7df8ded1f324b8c9658f7d254a28b47ba8fa11fda293c87b8f1b244a3eb48bf85bf1ff13eae9758faa9bc31c543808bff1bc21bfc6848e190e1537866f087011ea23d841c18b1511f226bc5ff916106220c3c871812b02362f7c38589271de22b5c7f28de91c9646e490e8505090e12445a18dc917d242ec8938ef91b4a0a248bd8d4722164834663928f1f4e395a6f0cf510e022ffc70c870b1a121bfc1c18dc91bc2368c73f8e491efd3d465ff8ecb25d645a47a84bffa04e0e5c5ff8391212a1bfc6498f9325be1c5467f8cd31ef61c046c68c6b219e4a647f08ee91b2245249628e9f092232ec8858bef1fdd363667f8d8d2282442c68e84910a093dee96f8cff1ada3dec2488ecb1cbd334e5a18ef91a8e324c96f90270e2a33fc7c990950dfe2c54188870b124e334c5ff906122c22c346638b91225634ac6c091dd1ef6141c8a6849123ea4bac76592c92262346c9a68cbd1b163f848978fa51b462ec49478b8711f226b45cd885b1eaa1c2451c91bd16f92e468b48b431df2351c58a8b0d198e425437f8c930e2a33fc5c88ad71b0643ac3844b9199261c5467f885b1f26334c5c89061212a249c37f870121c6401447c89af072247d497b92c11e123a9c7658d849e131c5467f8701212a1bfc66983911d3e46ec08d848f078e378478490f91d1144be897853b1b4638c2649c71519261c0484a86ff07224a9c6e7834f1dd14a9e5a18ef91a8e418484a89270dfe324c38090e311f2334c9538de32062356448d8dfd12f626bc7b88cf912fe3de486a8e431efa3acc188870b1bd2409c7318ad7162a298c1c88bff1b1a3c946c2915b1dbe3b944768901122e358c4bb8f8710b64c148fa8cbd199e3a9c19c84e90a0a123c24892f3198e3fac9588ee9231e43d28adc70121c623e48188d59123637f44bd89af1ee233e44bf8f791efa37a41848987193a373c6408ded11da3ba48ad885b256624046088cc3254a4ba450f92d31f7e28ac87492b69cc7188c3789036a54f425437f8c930e023acc6f488f921c626bc58a8309124e2d0c1c88bff20c2409c95386151cc63f6c81b89871b3a322c3788c9d1b9e363477c8ad71dd243cc42d8eef1a8e301c6088cc7079a4c0c3848bc917a246146e54c93a12a1bfc188870b162a) (ReplayFast.packedGroup 4 0x1c5468a9169070612cc25a8f4f0922357c6578e5f1c5e330462486aa97d72fac3848fab0c4a1c546668d1522612fae5f586f91c963eac8ee91b91d492fae7d58ccd17d61bfc8138da31fae33fc38a4beb9c962faa813cccd1f5646e48ee90271bc2392c73d90450a0e34ac7ed8715263e36746518da719fe366c7954ccd9f5646e48ee90271bc2392c8228ccd206e1bfc69d8fd49f57409c38a91691f55409e8138f190dfe2e7c68c4f19973e3c646b692df0e2935b6813904516862f341c991dd0a0612446b6914d1a32249c69589871b0241847b8912b2062378458a90bb1cc63f6c38a8ef915ae367492890cd1a8e37a41468e61242a3204663885b0e16298c65d8fd72376354c47c91211ed6356486a8d651e3e24746ff89771ace3e744bd8d5d1bda3efc97192cb200e3df48c4918f21ee443c9768cad23a13c6681391dd0a0e4c7c69591f51bc23c6482290371fb61c546ce92511e4a3a7469d8193250e44dc7de4f198e2a4b7e96f91dd1e323e4c81392eb23ea3784765925117fe141c8a684911f4a3d7c8938da3168644b495591cd216a3a745f28d84a25b37a492892df23ba44b44c38f191f26409c58a8fe515ae4bac6f08d811a322ffc28386f90dfe249c6b684911ebe42ec6c588f91cda216c3848e7b225e26b4866917b2606)) (q (ReplayFast.packedGroup 2 0x392e7258beb0e0237848fc86150c3e1c548668ee71b9a0e0c5e68cff23ea32f267fc71519fe333c7538cbb06a236128fccbeb0e0247e437f8d150e1246e46f08fdb1b3a30c438a8ee71b9a0e0c5e692151b0a48347538f01022e04647248b8f1ce2394a68acbeb0e0247e437f91b90c4a0f347ed8d9d1862) (ReplayFast.packedGroup 1 0x1bec3898beb0e02392c6f090910e2a3d846e692eb197e3b2c90a509197d61c046f090910e29))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5002010000000000012102000010000100010002000000001080010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5002010000000000012102000010000100010002000000001080010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x5002010000000000012102000010000100010002000000001080010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 55, 60, 97, 112, 128, 148, 169, 176, 181, 184, 232, 241, 252, 254] 0x5002010000000000012102000010000100010002000000001080010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j15.mp hpred)
