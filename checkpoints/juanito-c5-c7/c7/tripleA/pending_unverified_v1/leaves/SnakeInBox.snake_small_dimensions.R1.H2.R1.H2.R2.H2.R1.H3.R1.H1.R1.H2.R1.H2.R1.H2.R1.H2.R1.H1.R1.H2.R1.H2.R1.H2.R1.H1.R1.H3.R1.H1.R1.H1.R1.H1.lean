import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1c237c6c8d1)) (.fork (leaf 0xf61ac3184b) (leaf 0x13b846))) (.fork (.fork (leaf 0x760d419823) (leaf 0xcf597242)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x12223c0880f)) (.fork (leaf 0x15623c4688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf85e925a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021f43d85d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe25bd24e)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xb65652c8)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10de14266)) (leaf 0x1e238468851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf21dc33857) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd95ab354)) (leaf 0x15229c44829))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1021f43c875)) (.fork (leaf 0x16a2744a893) (leaf 0x2b3))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x103e00260)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5602c)) (.fork (leaf 0x1021e430841) (leaf 0x15369f53c))) (.fork (.fork (leaf 0x105145) (leaf 0xeedd63aa)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x11e80c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xd219431825) (leaf 0x1378be)) (leaf 0x1c236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 1 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 11 6 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1d639c71863)) (.fork (leaf 0x1de1fc37867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea0d419815) (leaf 0xd4da2246)) (leaf 0x15a29442825))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x620b414825)) (.fork (leaf 0x12223c46889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xfcdf225c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23dc7a879)) (.fork (leaf 0xfe1ec3783f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x129822)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xbbd70238)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x113e2026a)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1f21e43a859) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12681c)) (leaf 0x1762ac5188b))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x119882)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x10960b414)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x790da1ac35061092)) (.fork (leaf 0x14e25c47887) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf3de03be)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc8589310)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11f63746c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 3 3 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 19 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 31 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xda1942682d) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xd259d244)) (leaf 0x16a2a452885))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2744888d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfadee25c)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x145683286))) (.fork (.fork (leaf 0x18210418821) (leaf 0xe5dc4250)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb8d6a2d2)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x110e1a268)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc3a869) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xdbdb024a)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1422744c895)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x106e06262)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x6604c)) (.fork (leaf 0x3105209411822042804) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xf15db256)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc458123c)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1388c0)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 9 6 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 3 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 2 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 5 6 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xf21d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x124898)) (leaf 0x15e2a453827))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x19a32c2684b)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xffdf825e)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1021fc3e879) (leaf 0x1468dc))) (.fork (.fork (leaf 0xca12422805) (leaf 0x12a824)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11d88a)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13683c)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdfdb836e)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x11a804)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1338b6)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x11221404805)) (.fork (leaf 0x15222442809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xf5de43c6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xcbd90240)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xd219424829) (leaf 0x12363f272)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 19 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 7 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1c2364688a1)) (.fork (leaf 0xfa1b43582d) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xd0d9a244)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3205c0a813)) (.fork (leaf 0x15a2744688b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf95eb3d4)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1021f43685d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xe45c124e)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xb7567236)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x134838)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1dc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12589a)) (leaf 0x3a0580a914c29044028))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x13a25446885)) (.fork (leaf 0x1aa2744c895) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x105603262)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x60040)) (.fork (leaf 0x18a23444885) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf05d9256)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xc2d7e23c)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xea19431845) (leaf 0x11b62f26e)) (leaf 0x1f236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 2 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 24 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1da394718c5)) (.fork (leaf 0xfa1e43a855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd5da4246)) (leaf 0x15229c51887))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1a625c4a893) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xfddf425e)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xe9dcc252)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xbcd722e2)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x114e2226a)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1e23bc5786f)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdedb636a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xb1d5c2b6)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10a60d418)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x2a04c02803)) (.fork (leaf 0x15224444885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf4de23c2)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc9d8c240)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12163b272)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 22 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 13 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 19 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1da1b42682d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10b133) (leaf 0x123816)) (leaf 0x16a2b452885))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19a2b446885) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xfbdf025c)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1141f7)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xe75c7250)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11c808)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1358ba)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23b45686d)) (.fork (leaf 0xf21dc34859) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xdcdb224a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c2374688cd)) (leaf 0x3283505a09c13025442014)) (.fork (.fork (leaf 0xb215424819) (leaf 0x108609264)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x7f07e)) (.fork (leaf 0x12e23c44887) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf25dd3b8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc6585308)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11e635468)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 21 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(low h 74 [76, 78, 66, 90, 106, 10] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 25 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 6 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 31 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ea1f43a835) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xd85a9350)) (leaf 0x15229c43827))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1b634c2d853)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x101dfc260)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x10ea1b)) (.fork (leaf 0x1021fc30841) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xecdd23a2)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbfd7823a)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x117e2826c)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe0dba372)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x248290320340580a012822) (leaf 0xb45612c0)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ce12266)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xb21240c809)) (.fork (leaf 0x1922a444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf75e725a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcd593242)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x125643274)) (leaf 0x1c237c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 11 4 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 4 4 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 13 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 50, 82] (by decide)),(prev h 1 2 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1c23746c8d1)) (.fork (leaf 0xd618c2582b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x122894)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15e23c1780f)) (.fork (leaf 0x15626c4788b) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf8dea25a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xe35bf24e)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11b806)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x10e615266)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1f63bc758e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd9dac356)) (leaf 0x3a05c0b015229844028))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x15229444885)) (.fork (leaf 0x13a2644a885) (leaf 0x2b7))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1318b2)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x5b036)) (.fork (leaf 0x14621441803) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12b8a6)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc1d7c23c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xda19431845) (leaf 0x11a62d26e)) (leaf 0x1f23846c899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 11 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1d638c51863)) (.fork (leaf 0x108a0f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd55a3246)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1a224447889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12f82e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f23d46c879)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1458da))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe8dca252)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xbc571238)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x10c15f) (leaf 0x11462126a)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1f22043c859) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xde5b524c)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xb0d5a2b2)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x109e0c416)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15226444887) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf45e13c0)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x120890)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11fe3846e)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 16 2 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 3 4 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 13 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 0 2 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 25 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 19 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1da1f43684d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x101133) (leaf 0xd2d9e244)) (leaf 0x16a2a452825))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc216410819)) (.fork (leaf 0x19a27446885) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfb5ef25c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x146685286))) (.fork (.fork (leaf 0x18220420821) (leaf 0xe65c5250)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb9d6c2d6)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x111e1c268)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1f21e43b875) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xdc5b124a)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x17e2ec5b8b3)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x132834)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xf3)) (.fork (leaf 0x3105208c11021441004) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xd212423845) (leaf 0xf1ddc256)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xc4d82302)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11de34466)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(inc h 9 7 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 2 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 31 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1de39c718a7)) (.fork (leaf 0xfa1d432835) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd7da8248)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1a62cc4d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1308b0)) (leaf 0x1ca35462885)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1021fc3e841) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xec5d1254)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbed7623a)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x116e2626c)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x400788ee1d034058070)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe05b9370)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xb3d60234)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10c611266)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x6a0940a805)) (.fork (leaf 0x1922a44c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12d8aa)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x121892)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13a8c4)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 17 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 1 1 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1c236450861)) (.fork (leaf 0xfa1b43284d) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd1d9c244)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x420740c815)) (.fork (leaf 0x13a24446885) (leaf 0x151872))) (.fork (.fork (leaf 0xa213424811) (leaf 0x12e8ac)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1288a0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb8569236)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10fe18268)) (leaf 0x1b634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xdb5af24a)) (leaf 0x2e0580a914c29044028))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2bf))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x105e04262)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xc3)) (.fork (leaf 0x18a25446885) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf0dda256)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xc3d8023c)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x11c63126e)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 12 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 5 5 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ea1f43c875) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd65a5246)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xa213424845)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea15429845) (leaf 0xfedf625e)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xeadce252)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbdd742e6)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x11562326a)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1131ef)) (.fork (leaf 0xfe1f43d85b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdf5b736c)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb2d5e2ba)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10ae0e41a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3205404805)) (.fork (leaf 0x19226444885) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xf55e33c4)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xcad8e240)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12263d272)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 10 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 13 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 0 6 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 19 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1d639471863)) (.fork (leaf 0x10616d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea0d419825) (leaf 0xd3da0246)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1422741081d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xfc5f125c)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1181f7)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xe7dc8250)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xbad6e238)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11361f26a)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3d83f0768ea1c83305606c)) (.fork (leaf 0x1f21e43b859) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdd5b324a)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6e8db)) (leaf 0x115195)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x108e0a412)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x670ae13c24045086)) (.fork (leaf 0x18e23c44887) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xf35df258)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc758730c)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11ee3646a)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 10 2 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 21 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 3 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 19 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 31 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1de3b4758e3)) (.fork (leaf 0xfe1e43b857) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xd8daa352)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ce38c33863)) (.fork (leaf 0x16a2644a893) (leaf 0x158900))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x102dfe260)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x42004)) (.fork (leaf 0x1021f43c841) (leaf 0x1478de))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xeddd4254)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc0d7a2f2)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x118e2a26c)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x10117b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x12789e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xb55632c4)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10d613266)) (leaf 0x1e234464851)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x11e22c0780b)) (.fork (leaf 0x117189) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf7de825a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xce595242)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x126645274)) (leaf 0x1151df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 11 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(inc h 17 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 1 4 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(bitC h 3 1 5 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 33 6 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1c237c688a1)) (.fork (leaf 0xf61ac3182b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x760d419813) (leaf 0x122814)) (leaf 0x15229451885))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13e23c0f80f)) (.fork (leaf 0x19623c45883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf85e93d0)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe2dbe24e)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb6d662ca)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10de14426)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3ac718ab)) (.fork (leaf 0xf21dc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd9dac248)) (leaf 0x3a05c0b015229044028))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1021fc3e87b)) (.fork (leaf 0x16a25449885) (leaf 0x2b5))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x131832)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x5a034)) (.fork (leaf 0x12621441803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12b826)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x11e88c)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x119e2c26e)) (leaf 0x1c236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 1 7 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 11 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 30 2 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ce38c51863)) (.fork (leaf 0x1de1fc3784f) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd4da2342)) (leaf 0x1ca2d452885))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x15229c14827)) (.fork (leaf 0x1a22444788d) (leaf 0x154878))) (.fork (.fork (leaf 0xb215429845) (leaf 0xfcdf23e2)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23dc6c879)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x14585a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1298a2)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xbbd702de)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x113e2043e)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1f22043c869) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x12689c)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb0559232)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xf216424819) (leaf 0x109e0c264)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15222443885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf45e1258)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x120810)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11fe38270)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 10 4 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 0 1 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x400708de1b034050060)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xd259d338)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13225c0c817)) (.fork (leaf 0x15a27446885) (leaf 0x152874))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xfadee3da)) (leaf 0x1171bf)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18220420831) (leaf 0xe5dc4386)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xb956b2d4)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11161b268)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc3a859) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xdbdb035e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23745089d)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x107607262)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x73)) (.fork (leaf 0x3105209411821441004) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf15db3b4)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xc4581300)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11de34270)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 21 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 15 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 2 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 18 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1de39c718c7)) (.fork (leaf 0xfa1d432855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd75a7248)) (leaf 0x16e2a453887))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1a626c49883) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1005f925e)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1021fc3e861) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x12a8a4)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xbe57523a)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x11662526c)) (leaf 0x1f23846c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x400788ec1d034058070)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe05b924c)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x11a884)) (leaf 0x13225444819)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10be10266)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x9a11406805)) (.fork (leaf 0x15226448889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x121812)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13a844)) (leaf 0x1c237c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 11 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 22 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 26 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c236468861)) (.fork (leaf 0xda1ac2682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xd159b244)) (leaf 0x15a2a452885))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a624c29813)) (.fork (leaf 0x19a2744688b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12e82c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1161f5)) (.fork (leaf 0xfa1d43685d) (leaf 0x143856))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x128820)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xb7d68236)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10f617268)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f63ac718cb)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdadae24a)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x16a2944a885)) (.fork (leaf 0x16a2644a885) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x105603404)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x43)) (.fork (leaf 0x18a25444885) (leaf 0x148860))) (.fork (.fork (leaf 0xae12423807) (leaf 0xf05d93b0)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xc357f2fc)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xea19431825) (leaf 0x11be3026e)) (leaf 0x1f236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 27 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 12 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 24 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 18 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1da394718a5)) (.fork (leaf 0xfa1e43a835) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd5da4346)) (leaf 0x15229c51827))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1021fc2083f)) (.fork (leaf 0x1a626c4a893) (leaf 0x15587a))) (.fork (.fork (leaf 0xba15429815) (leaf 0xfe5f525e)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xea5cd252)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xbd5732e4)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x114e22442)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0xfe1f43d86b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdf5b724c)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb255d2b8)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10ae0e264)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10a20c02803)) (.fork (leaf 0x15226444885) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf55e3258)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xca58d240)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x121e3c272)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 13 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1ce39471863)) (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x123896)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17626c1d81b)) (.fork (leaf 0x15a2344280d) (leaf 0x153876))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfbdf03de)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1161f7)) (.fork (leaf 0x1021fc3785f) (leaf 0x148689288))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xe75c738c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x11c888)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x112e1e26a)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1da394668ad)) (.fork (leaf 0x1f21e43b869) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xdcdb2362)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1e23b4688cd)) (leaf 0x3283505a09c13025449014)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x2702e03c04005006)) (.fork (leaf 0x14e23c44887) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x12c828)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc6d8630a)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11ee36270)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [13, 29, 77, 93] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 21 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 28 2 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(low h 74 [73, 76, 78, 90, 106, 10] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 6 4 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1e43b867) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd8daa248)) (leaf 0x1ce2a453827))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ca38c32863)) (.fork (leaf 0x13a2644a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1025fd260)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1161fb)) (.fork (leaf 0x1021f43c861) (leaf 0x14785e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xed5d3254)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xc057923a)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11862926c)) (leaf 0x1f23846c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x12781e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0xb4d622c2)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12422)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf75e73cc)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcdd94242)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x125e44274)) (leaf 0x3bc3f86f8da1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 17 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 4 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(prev h 1 3 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 33 5 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1c237468861)) (.fork (leaf 0xfa1b43584d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xd0599244)) (leaf 0x15a29451885))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19e23c2780f)) (.fork (leaf 0x13a23445885) (leaf 0x150870))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf8dea3d2)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23d45a875)) (.fork (leaf 0x1021f43a86d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe3dc024e)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x11b886)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10e615428)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12581a)) (leaf 0x3a05c0a914c29044028))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x19231444885)) (.fork (leaf 0x16a2744c895) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x104e02262)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x5d03a)) (.fork (leaf 0x12a23444885) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xefdd8256)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xc257d23c)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xda19431825) (leaf 0x11ae2e26e)) (leaf 0x1f23846c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 14 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 24 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 18 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 5 2 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfa1e43a865) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd55a3344)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x16a2cc1a833)) (.fork (leaf 0x340580a012223044010) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12f8ae)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe95cb252)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xbc5712e0)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x114621440)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1f21e434859) (leaf 0x140850))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdedb624c)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xb155b2b4)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10a60d264)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1201c02803)) (.fork (leaf 0x1922a444887) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf4de2258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc958b240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x139842)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 10 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 25 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 7 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1da1f43682d) (leaf 0x13c848))) (.fork (.fork (leaf 0x108133) (leaf 0xd2d9e33a)) (leaf 0x1ca2a452885))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14226410819)) (.fork (leaf 0x13a2344280d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfb5ef3dc)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x10d1f7)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x144858))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xe6dc6250)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xba56d2d8)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13583a)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1f22043c877) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xdc5b1360)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1c2364688c9)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1328b4)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7e07c)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14a864))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf1ddc3b6)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc5d84306)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11e635270)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 21 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(prev h 2 7 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 61 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 18 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 6 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd85a9248)) (leaf 0x16e2a453827))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1a62cc49883) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1015fb260)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1021fc3c841) (leaf 0x15069928c))) (.fork (.fork (leaf 0xca13422805) (leaf 0xecdd2254)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbf57723a)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x11762726c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x400788ee1d834058070)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xb4561234)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10c611420)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x11e21c07807)) (.fork (leaf 0x15226444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf6de625a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xccd92242)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x124e42274)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 23 2 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 26 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 20 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(inc h 8 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1c234450861)) (.fork (leaf 0xfa1b43282d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0xd1d9c336)) (leaf 0x15a2a452825))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1322540c815)) (.fork (leaf 0x15a2744888d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfa5ed25c)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x10210418821) (leaf 0xe55c3250)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xb85692d0)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x110619268)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x106a0b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xdb5af35c)) (leaf 0x3a05c0b015229852088))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2744a885) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x106605262)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x64048)) (.fork (leaf 0x18a29446885) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce12423807) (leaf 0xf0dda3b2)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xc3d802fe)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x138840)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 21 2 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 15 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(prev h 2 3 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 12 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 18 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd65a5348)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x19231c24847)) (.fork (leaf 0x1a626c4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xea15429815) (leaf 0xff5f725e)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14685c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xeb5cf252)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11d80a)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x115623444)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x114a27)) (.fork (leaf 0xfe1f43d83b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdfdb824c)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xb355f2bc)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x133836)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x9211404805)) (.fork (leaf 0x1922a444885) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf5de4258)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xcb58f240)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x122e3e272)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1ca38c51863)) (.fork (leaf 0x1de1fc3786b) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd45a1246)) (leaf 0x1ca2b452885))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c628c31823)) (.fork (leaf 0x15a2744680d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xfc5f13e0)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xe7dc838e)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xbb56f238)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11361f43c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x10e1ed)) (.fork (leaf 0x1f21e43a869) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xdd5b3364)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x119802)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xc216424819) (leaf 0x10960b264)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x18e23c43883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xf3de0258)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc7d8830e)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x11f637270)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 21 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 3 2 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 28 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 31 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63b4758e3)) (.fork (leaf 0xfe1e43b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd95ab248)) (leaf 0x15229c52829))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1d638c35863)) (.fork (leaf 0x13a25449885) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1035ff260)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x4e01c)) (.fork (leaf 0x1021f430841) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x102145) (leaf 0xee5d5254)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc157b2f4)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13783e)) (leaf 0x1f23846c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x102a03) (leaf 0x142854))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe1dbc24e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb5d642c6)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10d613424)) (leaf 0x1e238468891)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0xba1340e80d)) (.fork (leaf 0x13623c4688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf7de83ce)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xced96242)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x126e46274)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 17 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 14 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 1 5 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x355c7928f291aa63cb450889a1145226dc52089cb144a277450689ed13f93cce7998f2513fd3cce7998d5713dd3cce7978f3313bd3cbe7958f2f139d3cae7958efb13713cae7938f2b134d3c9e7988f2713193cc64c28ef9130d3cb67968a309e6b3cd47928d571e663cbc77d8f2b148629145188f291452354c50889ff13de277c4e789b9134a3cb64cc88fb1335354e5188a03121e2812794ca311432244c50d4f359e6a3cbc7998f251aae3bec7938a2d145e286450d8f291372273c4ef89ef13fe28445098a0313fa27b44ee89cb136e354c4c689a1018226626a9c9851aa6261a794cf2b1e4e26944d3899b131a389c4c34f359e6a3c946ab8f331e5e3bec7958f271e46285450b8a0313fe27bc4ef89cd139e27044dc89a5134e26644c7801d12e225da797cefb1e5e26ea77dc9af1df626c279acf251e6a2802792c9f31e0a27d279acd571e6a27c26abc9e31dfa279279acf331e6a2782799cf331e5e27444e989c1137626bc6ab89b09e6b3cd479989d49e6b3cd479289be9e6b3cd479489ac9e6b3cd479689969e6b3cd479889829e6b35346a5896e9e673c9479789bc9e4b3ca479289aa9e533cb479489949e5b3cc479689809e63352c6a4896c9e5f3c9479589a89e4b3ca479289929e533cb4794897e9e5b35246a3896a9e573c9479389909e4b3ca4792897c9e53351c6a289689e4f3c94791897a9e4b35146a189669e47350c6a089649e3f3c7c6884f219a1e3c7e4698d0c9e2b3c545f84f1d9e2a2fba78dcf1517d93c6678a8bea9e2f2fa478ac8cb17cd3c4e004893f00153c46004893d00153c3e004893b00153c360028939000d3c2e0028937000d3c260028935000d3c1e004891f00153c16002890b000d3c0e000890700053c06000890500053bfe000890300053bf6000890100053bee00088fd00053be600088f700053bde46a88cd11c93bd646988cb11c53bce46688d511c13bc646588d311bd3bbe426800a9ddb212c0054eeb9092002a774c84700153b9e422800a9dcb210c0054ee39082002a770c83f00153b7e41e800a9dbb20e40054edb906e002a76cc83500153b5e419800a9dab20c40054ed3905a002a768c82b00153b3e414800a9d9b209c0054ecb801620940044ec98016208c0044ec7801620840044ec58016207c0044ec3801620740044ec18016206c0044ebf8fba001a75ec7db000d3aee3ec80069d731f5c0034eb78faa001a75ac7d3000d3ace3e880069d631f3c0034eaf8f9a001a756c7af000d3aae3d680069d531eac0034ea78f52001a752c7a7000d3a8e3d280069d431e8c0034e9f8f42001a74ec79d000d3a6e3cd80069d331e640034e978f2e001a74ac795000d3a4e3c980069d231e440034e8f8f1e001a746c0070f1a0012745c0070f160012744c0070f120012743c0070f0e0012742c0070f0a0012741c0070f060012740c76d000539fe3b580029cfb1da40014e7b8ece000a73cc765000539de3b180029ceb1a2c0014e738d12000a738c687000539be34280029cdb1a0c0014e6b8d02000a734c5fb0015399e2fc800a9ccb17dc0054e638bea002a730c5f30015397e2f8800a9cbb17bc0054e5b8ba6000a72cc5d10005395e2e780029cab17340014e538b96000a728c5c90005393e2e380029c9b14dc0034e4b8a6a001a724c533000d391e29880069c8b14bc0034e438a5a001a720c52b000d38fe29480069c7b14940014e3b8a46000a71cc521000538de28280029c6b140c0014e338a02000a718c4ff000538be27080029c5b137c0014e2b89ba000a714c4db0005389e26c80029c4b10140044e2388060022710c4010011387e1ff80089c3b0ff40044e1b87f6002270cc3f90011385e1fb80089c2b0fd40044e1387c60022708c3e10011383e1ef80089c1b0f740044e0b87b60022704c3d90011381e1eb80089c0b0f540044e0387a60022700c3d1001137fe1e680089bfb0f2c0044dfb879200226fcc3c7001137de1e280089beb0f0c0044df3878200226f8c3bf001137be1de80089bdb0eec0044deb80120ee40054de980120edc0054de780120ed40054de580120ecc0054de380120ec40054de186ee00126efc375000937761b980049bb70dc40024dd986de00126ebc36d000937561b580049ba70da40024dd186ce00126e7c343000937361a080049b970cfc0024dc9867a00126e3c33b0009371619c80049b870cdc0024dc1866a00126dfc333000936f619780049b770cb40024db9865600126dbc329000936d619380049b670c940024db1864600126d7c321000936b6002831f000d36ae002831d000d36a6002831b000d369e0028319000d36960028317000d368e0028315000d368618380009b3f0c140004d9d860600026cdc1e7000136660f280009b2f078c0004d95829600226c9c149001136460a380089b1f05140044d8d828600226c5c1410011362609f80089b0f04f40044d85824a00026c1c1230001360609080009aff047c0004d7d810a00126bdc083000935e604080049aef01fc0024d7580fa00126b9c07b000935c603c80049adf01dc0024d6d80ea00126b5c071000135a603780009acf01b40004d65800201ac0014d63800201a40014d61809e00026afc04d0001357602580009ab701240004d59808e00026abc0450001355602180009aa700b40004d518056) (ReplayFast.packedGroup 6 0x8c45e50a1919e1ca427787730e85427e45f87e90bca16ea7bfc8d1119e1cac7bf5093a126324284ed093191d42468488ce2a137424c6495099a126325284bd09119c9425645f87e30b2216fa849cc8b1e163232848ccdf1e2233827bcc27704f23de2847c8c504f20902811c6592045420e46282792105423613c88c504f209dc13f88c70d1a1b6281cd0391951422e81c8ca6a11340e46555087a07232b2842c6fd0e06231446c9083887e0902840c22d118541fe45f85bb0b7e3a747208ef2a0fb11b4248507b91ae0df4259846d092d41e645f906d1de6161c2de50778bd2178407350759e163bc2839cf0f079d41c645f85950fca16fa823c8d7114e411c24984b311b141be37a88c6a0db15042aa8ef2a0d7092446250698fda235c1ca88d0a0cf3c242148330a0cb230433b867d1dca408a831c8c3085608b2830c7810ef6417e16f88cea0bb164c07d88c6a0b723242ef8718a0b3221c82bc48d11ad41562378490a0a723242f28718a0a30b74467504f8bca1fa43b98810a09b0b6c467504b86b20d3477850498dfa1c7a823c43911ad370e1aa83491de136fe46c8dbf1b8612aa822c49311ad410e4439041891e235a81fc67911813de646388c50d3a3de281ec6370316231281dc1b70816076281ccca31e1a329281bc5eb0e313f763318fdca06b0fb41e7503384f20a8a818c8c902720a5a817c8c11c2e388c0ee4e1d894e3874255502d8c261804815c87510e63b5476f8ef6a05322f404c8169003d409e3fc8ef2a04b1f943f58ef2a047194c77b50218d1a231c13b8f66a03f1a3435d501d9e8e152c2a381112037016c45e50198d1a1aea80bc8d71b724056214848ca01f3c3c429900ea027383477a5011806e13c445e500f8e6220ba806cea9201738fc77950099d523bca7eacfd5200f18d477b50059126231422688d8a00711bc2495001872e0e4c4088fff8ee623427fec09304593fee3bd88729ff313d43214ff7872a12327fac38b070e22fc28e88d09fe7186c3028ef69fe300cc7f7c09901b93fb630685ff1ded3fae460817103ad3fa623888d89fcf23040ee8fe5836206dc77a4fe38f8e1f143df80dd007a233a7f0cf4701261ada7efc4ad11b13f7633381b31dee3f6e7888ef49fb308c44614fd7895623627eac8c50c4e1a3c36d4fd3882e21644604fd1918618442a586b29f9f23140c282469f9b232409787189f9704c409a8fc98e3223227e3c2e1119d3f16443843911853f0e69f8d4e9e073c0c6324fc19e06318a7dfcf0318c13ef67818c5e9f773c0c62e4f019e022cca7dccf0116613ede7808b2e9f6b3c045964fb39e022caa7d8cf0116513cd679a8ac09e773cec5564faf9e762aaa7d6cf3b15513eae79d8aa69f533cec5524f379e6e2a1a7d3cf3715093e9679b8a829f473cdc5404fa19e6e29fa799cf3314e93e7e7998a729e5f3cbc52b4f9d9e5e2952795cf2b14453e6e7958a209e933d245044f999e92281a792cf2513f13e5e79289f69aaf355c4f44f959aae279a793cf2713b13d0e7a189c69f273d0c4e24efb9df626d27c8cefb13653cc6798898a9f1f3cc44c44f239e4625e27c6cf2312ed3e2e6a089629f13235445b4f8791aa22527c2c8d511113e0e46687369f03234c23d4f7f91960af27bec8cb05753dee46982129ef3234c1084f779196006274cce990fc23bca7bac81110263a644ae8ef29ee708d44614f71917a007c47380209edf1c7c4644f6d805222f27b5c68d1eca3da621f88c49ecf231c23781b1041e09aa7b2c68d0d323d8e12388c49ec3230c7afc6090d653d76461827904ee2314463868d0d713d6e312862f1ded3d6614e88c89eaf02d4049835101c53d56315863b1ded3d4e46782a906160b5a7a8c8cf0eee1e0446882a905ad3d3e3bb885710e53d360ac8f4b83de075a6a9c8c3012608c2781cc591e06316a780cb251e022c9a799cf2f14b63ccc6a94f45816e02e44628ef10ace3c247794f2f9e563cbc7a24f339e5e3ccc5154f2b9e923cac5054f2f9e563cbc5074f49940628147a3c097117e154c04e88bc9e8b289c51d8a3d1e522882795cf2b1e4a27ea795cf2b1aae27aa795cf271e56276a793cf431e4e27227a1c9c113863cf679e88bf0a2e147c45e806311813cf602f8067117a146c4604f359e763cd45574f3b95423c1c5514f359e6a3ccc7978a9d15163d0479d8a3f145228ac50c8a0d017e280a79dcf371e6a3c9c7958d571e5e3c9454e8f41153e2a1c79f8a7314b23cec4e489db1e7a27ac4fd8a0e9e832a34545891714613cfe5468a8b14c224745314f3d9e4e3cac6ab8f25151a2a2c52c8a5b148e292451d8a271e7627244ed89eb13f6282c5018a050202166c45f4f3b9492291c5468a8b1382270c081859d117d3cd679b8f3515113cde53d8eff14f93cd679a8f2f1e6629dc53c8a6114c63cdc5068a2b1aa6296479cca47123229226a9cd53147d3cde5318a61140624445024f339e5e3ccc5094f2f9e5e3c944fe4f2f9e5e355c4f64f2f9e563cbc4ee4f359e4e3cd2795cf271e56272a793cf271df626da793cf271e623c8c4d089a31332266c4c5897712e223c44b94f359e6a3cac7978f331e4a355c52f8d53147e29745248a47139627744f689fd142628ac5068a0f140628144fd89eb13b627244e089c3020a168c45f4d539e663c9c77d8f2b1e5e)) (q (ReplayFast.packedGroup 6 0x37401988bca493184430488bd1182016c7f552478c2222f2922c4ef09f222f404880dca487191472e8642a44b230c35d8e430d65397e4608f370cf2397c912520591863d1c2a292050459490627984e511b948fe79e80650b7548f685b88c2a4773b6477b523984f223628a4d0f90b7e22f479e9148a46f3cf42899149117948d604f8ef0a467076c4605231888211a2917ce4b1de548b640a922b8b7616fc75c906ca453398477b52278c22182430a88bd1182016c0ec52259dd63bda911c68f0d6d488646c921f88de231a723ce451c8e41ba90ec8c10c16144c79b521b825a486604980dca42f418c6c48fd8a42b3cf479b52138d1a1af2908cd751de145263bb9149241f0aa4468520d8b0e1644779520b8c2e403a904c5470c261a3435f520782aa07646c98024a4070804901520582d222f2901c153230d480679e85130a3a440c45e4f9f8c1e18248404f3385c60b9c46d4f8d9baa378408c4f2388da12aa794c6bd11853d0645e801f11d2009279bc67711813bee46086530cf53d0e2f285e9052d3cfe07a8ef09e5b3cb451b4f359e6a3cee79d8f3f1e563d247928d571e4e3d0c77d8f31133e266479b8a9915163e6c0638a189e7f3cfc7978f3715323d0451b4f3f9e6e2a6c7d38a991e7e29ba796cf2d1e523e6c51c4f2d9e5a3cc44cf8efb1e863c9c6ab8f251e923ca450f4f319e623c8c7c5896112be3e344b888eb12e53cde79b8f331f3a29245238f9f14c2246453151ff91b22f048b18bbea3fb31fc7848c80a3f7235c8fd88bf195e0e5c65851fb996241a465751f999ae3c3c66c51f799da3c4c67751f591ae34b47f48d2aa397472c46b51f383f208c28e1c065238547c67e2848ca3df13bc3088642a3db40147eb51eb97e61cac5fa51e9815a02c446d51e78c12190a8f2c089013646228f1c6d91189478646385970d2e41ba8efc4ef1179477688c88c0a3b70a6c46451d9812222f28ebcf0d1de54756349820d1189474e35e88c2a3a334e469d51cfa17a231285cc1592172230a8e6cd1b200a34728e5cd131f8a34528e4c68d22e9471e13588c6a38b35ec77851af812646ba8e1c41303b5470616788daa37f231c140820d04d546f60c081891de944861889120a377103c77a51b9918608b47b9843703fa3bc28dbc0a5066146d65618637158946ce31988dca3630d7c8d7c03d01b946b626888bca35709dc46c4fc785b223bc7e351a98596236a8d3cefb1e85466645f805b233146965f9873317e9468e6008c03058e0b4c46d51a18e5222f28cfc1f91ee546762af85611de5466e02e9199814243d28cbc6670372231a8b0c75b11a145a68b49160a32b235c1be848ca327182c2778642a1db45ec8768642a32310ac46b518f8ef620428c6c8d105f623cc180518b83f223128c4c39907363bc28c3c233118542de30890b6a30b1c7c39181330545460e09c9181a2ba370c8bfd13b016a037a8bec8c301163f628bdc4f50c8545e607680f11de145de42b877710ed45d646286fd0db545ce0c2817f1de945c642c916f8922235a89dd11f01ba242489d516d83f2083435e516b918607e4119516985061c0c463516791a23abc75a8760a2cb1f843f98814a2c709fc14288c922c31c24462515f80ca04428aec0a90112039a8adc0f720ba3bc274fc8151d3e20428acc8c5223a091c058818311b5455e45f8113121a04528aac8bd09ae251c26951538066022407051519fa621ca8a7c8bf00ba044a8a6c8c5041a091a8a5c8511ded45263bb8781228f0bdc4684f5f9ebe230a8a2c1911de9450e2e288bea283016c1c58110a27f3f4c209910b10e5427e79e805b00c2427c468513d811244ee04d8ef0a2734014457513785f2234289ad005087e22ba899c11b117d374e468912f0ef6233c15482f71ba60bf2898c2a9119d44be3be830f119d444e6d79112a25b36e46eb8d6f1de144ae2f288bea253231488e8699041a231a893c7cb114d44961cd8fd6a24743047ef51218ef2234288fc0df11da038a88ec2451189446e4628d711ada091288cc6090ced445e3468693222b09a44635015a02a235a7a5c8c102b63d2a889c8d1056a0bda888cf3d00ba443e85a88d0a21b0e5c1c583931022442e3bb88d0a21305a40b688bd220f13ac321510587161232881c8d10616440615482f6a1ff363477a50fd91b209e421f8fd6a1f71ee43d88ef2a1f322fc2e089490b7d43de46081d703be363470d8ef4a1eb044445f50f3812a021c77850f1918a1a3438786daa1df3d1c2b8901101b943b601b80dca1d70b5c46750e9917e17044a685c4a1cf12f414b50e588261242871c42b085a1aca870c2431189437e46b84132161437646388bf0b1616fc71986f0a1b716042c588dca1b322fc8368ef30b0e1702803c627200d435e284850f11b9435646b842b0925434e38c88c8a1a317a42f2829ca19f3d1c04c86bca19b235c2158494a197235c25a846f219312544998492a18f3d1c113861d0d79431625a90c384ee0a72860c86710c23bda85fc8c5050a42a285cc159217142f613f827720de42ee34688c6a173056c0af88bd216f153c359504fa15a370c825904f119d42d646088570ced3f564628fd50db542ce11488870d6542c646b837f20f942be2a786110d7942b63e590ab86ca233a854c2411189429e45e88f32145429624b88d6a147) (ReplayFast.packedGroup 6 0x3c5293dcbe31e293c765f08f1ca4d32f7c78e4f1b97ba3c6a84ecbdb1e353c665ec8f189e2f2f5c78c4f959f2a3c5a849cbd31e2d3e567ca8bd4a4ff2ebc93f509b975a49fa940cbab250142665d49280a5072e9c941508b974a4a0a94dcba325354a765d0929aa07340e494e5295973a4a727cacf95252940e67ca8b9ea50b2e1c9425089970a4a12943cb83250d421e5c09286a5132dfc944529196fa4a22950cb7b25414a8e5bc92a0a3f747ec951529f96ea4a8a7cacf95253d47ee5bb8f959f2a2d6293acb5d1f2b3e545a352739f2a2d2a780cb211e0142465918f009f732c7c7dc5097963a3ee27dbcb1b1f6d4a3e58c8fb69f6b2c5c7da4fb3962a3ed2937d26f1f654aa65888fb29f2b3e54954526f96263e567ca8af6a3ef2bec7cacf9515b949b65708f959f2a2b1a8e5cacb1f2b3e5455a4fab9f2a2ae27d7ca971f5d3eb654a8faca4cb49947d54fa995223eaa7cacf951f5149967ca8a929f4f29c47d351cd94de3e9a7d2ca6d1f493e8e5358fa4a34f469c7d14fa194ce3e8a7cacf951f41469e5348f959f2a292a796cf95149d3cae7958f2c9f373e6c7964f9594663e5450e4f319e62469a7e1cd3d1f853e3e4af8f8ea4c725847c74f1f9e3e498a790cf2123993c7e78f92649e433c848e55271a4e249b28fcd1f923ed49c6938926ea3f347e49475271a4e2425a8fcd1f9212149c666a9270a3f3334c8fc5277a4ee49ca93cd27924e947f68fe91faa5274a4c9485277a4ee421a93cd279211147f68fe9038a5274a4c8455277a4ee328293cd279193d47f68fe8c9ca5274a4c64d5277a4ee426293cd279213547f68fe9092a5274a4c84e527798fa49da93ccc7b24f147f663c91fca52731dc949527fa4fe49a2940d28124f54a0e941927ca5374a6c94b529da53a47fa94ad29517364a6294fcb73253d3c06780926a9f733ee49454fb79f6e4a327dacfb525493ece7d992a6a5534aa45878fb09f532a3c7d44fa194ca3e82793cf271e913e567ca8f989e4f3c9c7924f959f2a3e5a793cf271aad3e567ca89d71f2626747c84f8f9f1e3e2c4ba537386b6231495c83511de207f422c911ca6e33f1446b5185a30a4c0a916d22d117d40061c59000a59f4b3c46052bb89ea4aea8dbcf09236d48162a39204a497151c925536f84ee2362922c4f52489441688288d6a2130564884511180b6444285bd0b7118542be85788c2a1cf439c46450359e1e40d29b6d049119140de81b88c8a07740ec4605019a032230a7a8c77b1ea14dae7a3855aa6d33d1c2ac4f8d9f1a22fa9b3c23111854d9638f88c8a18b431446450a7a14e3db270ece1d11b14d8e78683789df33be4017536184da231a9afc267118d4d7611f88c4a6b7129c46c53598df2231a9abc71d11914d5633d88c0a6a719e446053518e4223229a7c71b11913bfe77f85d4a69b1bbc463534b8de2231a9a4c6f3118d4d1e17e88d0a68b0764460534385b2233a9a0c5c1117d4cfe01288bca67b008445e533b8dee231a99cc6b711854cde36e88c4a66b1b6c46253338dae2312998c6bb11854cbe35c88c2a65b16f445f532b8ebe2342994cf0d0fbd4c9e78385fca64b3c1429c4f4581563d12991cf1110754c867858344a63f12a446c531d84ca231a98dc4a511b14c6625788d8a62f1d7446853158ec22342989c749119d4c46787882ea61f08bc4614f87a00a3e1a77ecefd00e54c360ee88c0a6170a64464530983be2302983c1d711814c1615088c8a6070a7c4645301852e232297fc29d11914bf624a88d6a5f719f446052f98b7e22fa97bc5bb117d4bd62e188bea5e7135445e52f1822a22fa977c6b511854bb635988c2a5d7045c45f52e9823222fa973c2fb11a14b967848330a5c70bfc46852e1822622fa96fc02711794b7600f88bca5b73bf429352d98e8e233a96bc745119d4b563a188cea4533bac9144fdd837a3f72969c1ff0d3a2312968c8c71cc2398c37b52cf82d2075a966c8c12466075c0db81b11be63bd2965c1ef0c854b2645f839322ad4b1e46485e50e394b1644188ae9cdf39bc43188dca5871d6446852c181324afe01a80dca57b12d446c52bba02213bc8ae88bca57302a405a8ef0a56f3c243cf52b58ef621ca914ced924514ace803864aa56316ec8a18e8f1d6648ba957c8c30a8e3d82956cf1107c94aae34691289e633cc44cf52a9966a2cda953cb3516714a9659a8b3aa5472e245c652a197122e3a94fcb8917154a765d88bb4a5372ec45db529997622eca8ffd1ff17894a5e8ff8bc6a52b47fc5e151fda3fa3212949d1fd190547ee8fd8cb4a52347ec65951f9a3f2336a947cce719d147de8fb8cf0a397472c68b51cda39a347a8fad1f51a5d4a3659a8b3ca5172cd459f528997122e42943cb8917254a165c48b94a5072ec45dc528197622eea93fcbb1177949f68ff8bc8a4f747fc5e55279a3fa321a93bd1fd191149d68fd8cb6a4e747ec65c5271a3f23372937cce719d549b68fb8cf2a4d72cd45a05269a3fe2f32933d1f51a613cee79d8abea4cb472c68c5263a39a348279acf3515b1498632e86551ded497e0a781631de9497620f84211de9496e6e883a11de1496646d8dc91b9e108c2525257807a00fc3a152559182019420981d6a4a745e413452519f8a10ac453524f917e0e040788116a49b230c11690631f8a229a925cf470a9e))) (q (q (ReplayFast.packedGroup 6 0x524e29f85511de5514e3018e610cc2197ca298648a6c70e749b1549191a23ccca44892d226d3fbea2f8645117a40447f750099d724022a47c7292585523687c92f9117a3cf47a5548b8ee61efc408548991a24b9c8a382a51e65521e77892b903fa4472a42c7b30f764832a41c1ff03f24d2aa40c1ff03f241ba799c0b1015a3ccc95c547f99fe497467e547da47e153c45e547b917e3bcc906853f2285449e0719471224e233aa3cc8d928ef09dc46354758f7e463aa39c091248e4bb2a38c0e311f2039aa37c0b5069a038aa36c7b311523a9c40b5469918622fc3dd87b328d151ae04c81691ee551a6779906d265e392c9a054678a2a4bd2a32d20d118e3bcc0fc85892229518e2ca85891de551867f08091248d517e32589450c89517645e803505520184814545b918e0804a2cc1b1238d51362bf944ca8af3ecc5a65305a60a24ac98054558b06163446e545389c62372a28cbf305562fd2a27caf503722bcaa26c58511b9512e3bf8872a8930aa403092dca88f23248b184b925fd51167a392f6a887230c34786012661510604c88bca87f3ae477951b38c5a46caa1ec62d0c66436a8bac8c5118e4e64346922922e950ee775866510fa1dbc46e514d9eca45344635439917e45e4975501da03a151c45f5437854e41caa1ac6670cc63bdaa19c61502da230aa18cf3720ca50be76688a6a85b0a94972542b8f8a44327e3cfc7119d50a646180932499509e45f85130a8a4bdaa12c7711021508e986825d230d508645f850b25ea16142c68ef29b8341446e090eaa83f00e47a9541d91b2458c9ad4f759d523dd2a0dd1292833458c46c541795ea498457954159186231423b81f922d63dcc21a843722e641ac7b194139ada373c778541185223f22a07c8bf0fca3ae497a540d917e48348a1540b81aa4202a04c42311b5501e3bb8f26a037151c2a5901b117d50165a191d51689500e67f90c119f948863809220a8032b140c38ac2a7ff231c0d8820926c14ede21993b6a3830b148e053df918206d49ef53fd817a02ec7785121a24221ca9fdc77110263a0443f53f9a07a45129fbc1911c0e384c32284f726854fd67e29056a7e723440309100a75b4d5477d93aca7e3220c45353ef91523b7432553ed949203cc52353eb98060b4460053e9a23a384483553e7902e25644095101a20223429dcd3b910f540267229008a7cb105482b53e3830a497a9f0ce0520bd4f7e0299344a7bb45cc85453dba00e19129ecd19d1122478a9ebcd8f20254e7679e939ca7ab233c27693d38e524b529e8c1fb1ee54f3e0fd9186a79b4e947b753cb91061c9c98853c9a05622ca9e3c84f1ded46b679e806500b646b29e2d17311894f0e77b86950ca64cea8d6d1ad0e5223429e0c51921694efe6e7906aa77b13ac32153bb87e20fac77a500f9106403a9dcc95b10e94ede15692e4a76b40ac45453b38eea23429c9c8cf0f92233c39484ed27254ec681588aea75f35ec6b9935ca75b196477b5399918e3fa49d29398a757231c7ee933aa75336cc77853a784463d8a7c9cc2f0e9630b26abcc11181a355c6128c21187630dc8ff929718e231bc7c99293199e49c29d2c6fd24414e8e43d8ed511514e8679e867126894e7e23588d8a73b19c4983539b8dfe48829ccc68d26754e5e23788d8a72b00e445e53938eea4b529c8c8c5266e1a34910538f811a028c7784f2790263a9c7ba51a78a2223727ddcfbb18d5499660d8c34a397306c618526f97ee301278ccbf718114a5694a8f18a1274a5484952a196b64a8294fcb5b253d4aa69548b48a4db49b457c527395be2be293acadf15fd40e655b8ac89f532adc5674fa19f423ea27cacf95207247ee8fd927524e649bc8fbd1f724db49b47d5cfab239548b674f922c9f573eac9328f2d234d3cc67988f269f373cc47cd4f2b9e623caa7c5cf311f153e567988f94a0733cc481c51fb9e6247ea93acf3124e949ce7989272a4df3cc493751f79e6247da936cf3124d9472e79891ca9f573cc47d552659e6249928d3cf31234d3cb67988f2ca71b1c5444e538b8e2a1ce29c4c7ff0ff94e1e3ff855ca70b21bc4365383850e0e929c0c42503ed4dfe212801aa6fb10940be537b889e0b029bcc44f02f54dde45c8896a6eb11fc23e4f2f88fe0852795cf2b1e5d3e2e7958a509f373e6c7c54f279e4e29327c5cf2714a53cb67938f2ca5174a2c69b5267a4ce34d27c8d28b1a693c7e6828f1ea54f340c78f5271a4e233ea93bd277254d49ae93592a69f2749dc6634f0398823c0a94ccc412531355e61f92989f2f30546144f25982630a293fcc1518553c5678a8bfea4f749ec5ff5285a50a49fa844d08924fd426e942909a9f33422484d4f4996a62daa8e6cb5316d93c065848f00a1232c248484f359e6a2bc27d3cf3515dd3e767ce8fa69e5f3cbc8e64f279e4e28d27c7c9711f1d3ec64b98f8ea4c725c4931528d92e6498a8fcd1f919f149e693c928ca54f49e46645293a4f2330a8fed1fd25254a968fe8cbea51b47f46625293a5263302793cf27143d3cae7938f2aa4cf34a4933528b9a4e499a8facd2523e93c7e6858f1e9e433424790527199a249c293bcc7524ed49ae63992769e07315c781529998aa3c0a7e0cc531f8147fe6288fc09f7f313c7df5297989a3efa7decc4b1f7949f66248fbc9f77311c7dd4f1597ca) (ReplayFast.packedGroup 6 0x3f8c45355c3ab5a569477b54898126563446081ef2912570c80895c51eae46443219503046e07f4ac188d6ab8b563446081ef01265224ae190112b8a4b2c92195031da2420435788d727620e4c4ad88d0ab8703740738daf2b8557169b88db7114e42b407195c3a5720e0446b54899ef23df4a44919120ad52267bc958d1182024c7be9057225f07bc0f881eb1efa4dc4ad688a7215a038c06e901125963b449d8895b0ef623444678065225e5222ae0c03d06be03a29feca1927fa286aadfc8d71fd24bf2880d10111a156f60ab8236ab772fcc1598bf4a4a7494c46354b991824194a5c92faab73533c7b1502f8ad640ba880c05d220156de46b839320ad56d6054911cab67070446355b1a9e222f2ad7c6fd0e4556b69b892432022037485695ab88c2229aad4c0dd01ce3714ad3cd771de156962158fc524a222bc8568edd1fdd568e0b195a187e250daacfc0a1210156766b9911cab3713dc2759599917a565e15492dca7a3054c9e850339eaa192a7bcc8d7096a23627c0d137125a4b9aac1c38107223bc2979c7530e9e4bcaac6d58d2b06235c7be87c52602494479753758bd62042797c8d720ae17ac8864f7d9fa6235a817c8c52afe4cdc34d9478ab07235c25a88d8ab27540c30192551dee213c4684e4d9c92393483753d5919e1dcc9ea558dab1a564c46b958310ae23441c993e524a250a60498fe2ab1b564c151957f11ae3f4cac1809311825634a68815911a222f4986895b10a650a4a77842b20c64334467823720ae3fa481782550e52249c6c8838107224ceca8c88c71fba41cc7be82bf1e5e4dd47c08f791aee3f8c92b80e6a853024c7f188c102b24c34151957f0126229c92888a928522214354823725fa44141268fe91032231c99d906f11b24024a1a90331dba4e42acad2d30d1a3dcaac9c8d7096a2362ac8c8c720464ceaac7d0ad01b95636460815924a9562e7048f62ab13192c3219007202253944625587aa064202ac1c09311ae560c42b885111a20e4cac393e508563f1492888af215a03747f790111dba3fb43215587896a2362ac2c60b117955c61c988d0a93f55d482b558391ae024c460841729a222f4ac18ecd1da2527c32155838126235c4609583054655c420b94d1117a5614a4e88c4aae355fc7728ee1109e46acab8558591ae560c81988d8ab0712d446c549fa02253c4a4f80dcab034ae4ab95571a69223441c99570aaff458c46c557d9dca401aabdd13725ce1e0449688cf2af313bc96a55778556233aabac38107224ae2ab9d47101c61f1c850557180ca53e28afc39322bd55be44788a8aadb144c30c8f36aad73a9c846551987de5462ab4c81512ae205aab3d2f71c824be2ab2c8c100c24b3aab1d2290c9555860e89080aabf22fc289854f25ed3a8e7498ea32419557692e8fdeaab7517446855598e624c42903c8bd240e2302aabc3e708d1521e46283a1073e521aaaac68d1fa94f3e0a993cea8b3231c1049458aa9f22fc28a954eaaa7029c77855518c124acaaa7d49325ed55360db91c6aa970ac481a5529882254a2aa4c8c9205a236425b953d25fe51de8789476aa8f300c4978c00aa8b2fcc15c8bf4aa87022c7b98d7701c55506906932caa7f02640b49080a8834044277944101b954f646484b72a7709e497f553984e24bfa7a2cf8b1492291c2ca8f44aa6f246c13755359492164c5235457a53a2bf4a2b92a2aa672b14a678ac2a8af515c5af52db89d24b6aa98caf51fba2bca81dd345207606c477a552f997632f4a96c3a1073e3bc2a95cedd1ded54a61f6842f02d650daa93ca19016e286a7a2ca311f363d1450c4efd80763bf2a92cc2f126230b2a91c3ed1de93d165188f9b1f16286c523905d1e89498e93184c31f1d548646181612101523e4688519291d547e5f9872f17e954769a1892d2099546e6178c2d05da0b9446d551987d23bd2a8bc8c302b24202a77c03d29dd4f0e9e188c6aa2b111488e5513958a3d54561551184f22312a87ced521e1543660182cd1801542e3c0877b2912233aa84d2c1119d3d162b18f44aa0f498c2628f8eaa0b45e4a7b5503a866183c46055018b7243d2a7fcfdb24c153f670094fb9c3e3bd2a7cd0f512320472a7bd13311fe4baaa7ac363119d53ce30488c0a9e313bc80888cf29df0d8c06e54ed9b9a3bc2a75c6130c023bdaa74cef70c024aca77ec30d1df9539e0558ef0a48f404401a92470c85539695c80e6a9c730bc1758c2ca9c3141c46e5497a572038a730ce611cca525aa6fca190ac6286aa6ed2b9211d536e783925ca9b3231495c911d29af112c77854c78b2a531aa6ad0eb1c0a3bd2a47c8d10ee6523aa69c1fd22f95346460805b259d533e7aa8f1327f1533695c88c4a997377c97154c98c3222f2a63d15b0b1253167858ef2a95b05940b094ad1e6d530e44788aea9831cb495b54bf807a412c06e54bda09646baa5dc60b28823e7aa5cd261118e07e48e34e199c324b8aa5bcf3d03a63cdaa5ac64b24524d52a59cfed0c9552c605c8ef0a95752ac97c54af917e3d1c04c92f7295b144c45e54ab8cd64d2aa54cf552299529e457864b111e3fb2a52d15b2229528e803888f2669475e2b391d71de1528604990f4a93f42b4453549da00e517aa4dcc2f05d230b2a4cc3592859525e9a593270c52436a9c6c713271a3e1aa4acfdd2689)) (q (ReplayFast.packedGroup 6 0x333c78f8ccd23f15856462868d266d584e9fc8ac2ac2339ac9aa53b388264ecab07c05b117a18448d6560d870e104c7ab560ba00e191ab04c42b11ad540e7a395030d5a4202b03c8c50dfa231ab02cf470a8e3f62b01c8c72c031bf4462843f11b146ee20491baabff1ab47b955fd80c222f27bad02525f138fe71f8f751025404e6c69012abef425445f949328f61f9c97b55eba5f2559caf555c7ab8e2062afdc035257203a29c9c45f114d3ebe01a917e9e03236446b846b1fbe385497e4f95813203a26abc8d708d6101c8524deda61237b4983549581ba40443214f45918605a4acf551faa3e3d12a14d429292a355a93cd49524f147f6a4a91fca47348e4a8f8f94a3f748e4a8f91faa3ef547c91c91f69f5748e4a8f8faa9f4f3e9c78050919f4e4242798d51f1e613e6ea8f8f9a9e5b547c7964fa9a4723ea2795cf2b1f5d3e2ea8f8f8aa4d752549355277a92a49da81cd239207149c6a149270a3f350a48fc5293a92a4a4a952d495254949b6a8f923924d94e3e91c8abaaba748e455e4f3b9e762b5aacfd59f118537b670d8d911de93f4e46b845f08c60e2c82291051c2e3f4c6f695d3117a04c4233887322420ebc3bd8dd9119e0f9c77a8035117a1ddc468805d0ef6233c15490611b8e4e3c96e8d8b25bd574e22f84632ba60fcc46788d7220a1dec7e98872aba7574c46193930262117c233846311ae44141c58fd3208a57ec27894f101be57dc89083aeabf7184432155f98f7e4282afbcdc91bb243caae9d3930126117c098846701ba118cae983f3119e3f8c3bd92570e5223441c488d727ca21caae9c0932ba6561e3089586aba704c404980dd2022190aafac6110c854e4e9c984eb2bea574c460845f0c864424308809321014e4eafa95d311820fcc0f78159119e4e4c46880652bee4c1aae9d19108be118c1f988cf2726234446b838927ca1dec43955f5abea46441f9939311a20e24461919108c6152c30c83f3119e574c7be8ffaabeb117c23188c12bea0fcc467939311a20e2482b95f788323feaafac8c309d6184432155f39c8a3acc77955f191861a3485755ef9e8e153c84055eda00a115c45455eb90223a7c40a87bb287d57a68b188d8abcf3f4c2099354abcb3f147f49044abc7235c9b89059232a0e147785579919e1ca4abc55e190e63b449d855dfa02200cc32255dd882e21eaaedd57f21e24cdc8378ead2419576645f920d2681575e46080611e9557563db88911159574e461905925d93d5e7ab88d6aba3195c32888dcab9f01741c990f4aae33cf428c957121e957368028fdeab97145497b50139c3e404a817c8c30856461a7f5c6091fd545d62a786110d7d55268d99332ab63231c9a489552695572679e851d260d5636159872b119d57162358ef4ab8f3ad49954f71a67a3dc4ac9cd5b11b54c861659320ab2b565434688c2ab4b05340ae8ef49f3b54948e54fff87263ffa79cd009102d3cd67a386b12a2d4b4e10292d3118d3e9e79d8fa715b63cd4561892315893caea8f8f2b14c6298479c8f9caa4b310ca928c44a92b325c3e38c98a85333dc7be8cf49e773cec91ccab12a062acaa8fc99b2a3e233c27c8998aa3f266c02089989e6b2b5479a4f9d9f163e72a28d4512a3e233a897d4d111ae215c4688f7d225e56dc91c94d111ae215c4688f7d225e56dc42a8851285144be46b84b511b1570e21a95a2a853024ca1495c2aa033cf4a80519189d6182c32154d1a9a23df47bc919111ae0e5c7abc42b20ad4646a6891911efa3de446b83971eae415aa68c8d7096a2362a98d44f2a62231aa95d2430c8a54ac45751919efa3de48c894d111ae0e5c82b9429a8524942a68d19101263df44608f7911ae0e5c8f8905722de10ac21a8fe929a244bc92888af2b5a42b406e8fef11b2404423792cb292a3b44032948911a144be46094d111ae3de47be9191072e415c2158093225e2312a68c8d71ef23df48c8839720ae024ca6888bd24a2569485680dd2022190c7689592a323235c25a88d89ef33de47be9191118a571c42b885110aa235c46895b71f8a10acae294a6a4731f1492855c581263f8c92854a7a00e529aae3cf7d1ef2571cadf95c71efa3de4ae2923911a1571eae3958d118207bc8c888c51efa3de4ae495b111ae4bf4adb910911a2213c4ad8853200e517c32588bd0142418caa485eb274a1c8aad8c8c51efa024cad89081046e235c97e95b711a2213c4ad885327724acc8038601244e5524815825d22e956c6a8181692b62190aae4c8c123222314ac681ef1efa3de4ae488d720ae56dca1588d10bd61f14427895b10a63d644549007205640bc32255c9a3222314ac681ef1efa3de404988d720ae56dc1c0839111a2213c4299589200e540c7f79081215a1abc45355c7ab1a23040f79191118a3df47bc95c511a2019446b842b1f8a10d41c9916f114e22bc46c846f1eae525646388c1012642b4a7c80dd1fde404436386cd0c864d34a818ed129295716ac688c103de4644462884f12b6214c46b842b1f8a52749d888bd01425714ad6558383f63bd2adac1fd2b6948e646b8fe9072645baa44c84f24764ee27abd3710f8a229a8c8d1911ef23d5ca448f7911ae50ac2f592391eb13d5e7be9056a32352248c895c5a6e21f1445354899efa3de4049948910ae214442a88d711a256dc2158fc52b86) (q (ReplayFast.packedGroup 6 0x5b1645f88d72b6e0e4cb6290f4aae74dc4b5588c9242a17ac2f288bf0126235cb4e86af2d92415caf4839111923dbc9d288c5257255cc07396a511795b2e4478fd4ad933df4b5651ada35a2312abec46d11b15b1e70396a99b1e3bd2b62cf7d2cc952f606e80e70152370a8d6c56723c5485690a88d8ad7313bc3215495a77a5252af4c8bf11ae0e049758de12085468601991a0a42b5aac46485eb0bca5a7446b88bf012612c44a188c90d5e3dbc90a848907260e441c088d11e9e1ddc439884f2bd222fc04988d711061ac435793712d72401444f9589118222fc04991ad02b21bf411b88c7297a080c4678ef11b8a5a948d0d1a124ad46b64608093118a4ae485f911d01ce51c410f90112d4a066446788bd235a4c1a90ac8d7208643d47be913f242952f645f91af06b200f40498dc528e2231c9279179297a35dc88a56b9812622a43df90ad119e491c06e56abad5604ec44288830d524dc4b5c8f7d2d8a56fc82b96a9117e5b1c97f91ab2afe2314463933b2afa576ab63c13b11ae5aaca9d88d8ad8b235c25a88d8a5cf377497356c3918a4ae4b2694711ae24472b60c359013e0e34a1656bfa98e09c49b055718a2655c2b5ec7bf215a233c01e80deaa7712d4a9d56b9ad56235cb5c957f2d795ae6b5588d72d725af609d92ff2d7712d446c56b9ad7223443bb8872ad73235c44288830d524dc4b5c88bf2d763fa4b5e95e512664bf2b5ec4b511b15aee43d936f118e4cec91488d904f2576ab5cc8d702761abc354809307265ae4209915f00ca410c2d0811d1fd2095c83756b9acca3cdcb5bc5af21e95ad63bb88729f1b235caf2904508de5642acdd59b119d5aaeb5580930bca22fab55d6ab11ae04ec2f288bf22be23447c6885729a13e3645f88d722be2344b56c77710e5441646b84bf220958b6448962ca7674ecc43956b388262342b55c8d70bd604ec35786a92d563cdc79e96b32d5a5ac445e96a501ce37142f288bf21ea44cc7c683912ca95ac6b5888c0ad67024c86788bf2ada22f2b56c6af11ae5aac79b88c102765ab445e96b1aada55c2b56c6af26e2235c2f596ab1e6e3cf4460813b2d5a4bf4822893311a2147445f913307220e04b5296af81ce3714b2a56ad91ae12d446c56ab9efa235c09d88d9096a41642f288bf2d535a7c7bc56a7a2ba412ab52c0332022190a78fc8bf20d25762730d35b263e1124ae2560ba2c24cac429884f0996582a72ece5d1cc155eeabd88d0aa171ddca85543b9dca50ea8a4d149117d47e68fc8f1e9e773cec57655d39e762baa795cf2b2ba55a8e3fa87f711b95a8631088bd02ea1874461569f872e235ab4ec12f117e179c09d88c8a7ef06149fb548990a6522281dd03b1181505623a9414aae355c445f54ad82b252b2aa1d54311854eb69d688c0a5634ac445f569ba426230ab36d66d11b15a0eb4188beacff59fc45f54c981265322b19d63311793ff67fe88c2a187430c46456998e322322ae7d5cf117d4f469e888c2a88313d4a2053cfa79e230aa57c093295d491e01e9246a407480c46154f189d653c2ab6d56d118151aea3588c2a2433df489053c1a7822302805c09f20154e4e9b89392ab871034ae154f7a9ee22fa9d0d43327414e76a19939ca01f188c8075507aa0e22f2b4bc555110a4adab4acdd525f95a4e71192fcad2347548e3568f918e09dc23791c6a78f214c9e3563fac7e45bab33cc1d183e599c60c568d86fa0e1495c568b9d4222baaaad555118959b6140966cad134c7c4949318ad0f357446d568588f23bd2813c7f3204d5a0e2a7851525ed5a060ad88bca3d755148f588d0acff177c2a392f6acfb17943f48810a1ef43dc6fa9306acf722fc2f092f6acf323242f5967791921bf49ab5675a1c240144585673919217ac7e454dba9b64302b38c8d922c63f5ab37cb4325a62d12a82d505117d371606e8dc501cd590646281f92c81402e1ad843125c94f769ee88c49b6303740738db11b8a595299ad33520164cdaa64c8c31e8e0244a6492ecacdb10fc7ef566ba8364cbab34d00508ba22b2b33cc172a8e49baacecd7b2b39599679e80651e6d598e0778f3e9f833f0493b8c6f2cc34a5c7df95251865597e44688a8acbb4fbc9d6537ba6f61072b2dc16102ea192ab2ccf37124a19fa8cdd19b117d507ea0f88cea84f22fc2ef9426acaf1dec4394f35a6e23cd2b2acd731de1594e5718ae515b6500481c56519da6397477b5335a66a3ab499b4e2ba5aa38ac989564f83de4c02708ce111c1a3f7ab26d2b92096037ab25c8bf21ea44cc1c89178ac93233c3c0905f0eee483ab10d01101bd46de218835307060ad48db515b9492291ca9a915b118d505ea0b96211fb5591e8fc8d00ac8b22f47d8801725194e3e50c80ab14353eb67d6938eac8704b409d92f8ac834ae488e563f9baa374487e563da0220372b1dc2b91179589e57a865b15e549de63892772526589ab1cc8bf0bc2509ab1bc5491de558d61018f72ac6700c4006933eac631a54794562f8f661eec779562da41a231aacfc8c302c2567ab15d17303f63d8aaa0c8bf29265502a28c8c30c32153c9765545aa8a514445e5629811e3bc2b13cccf24e158962f2930aac3b230cb0e8ef6ac472234459540596862d14a028699118d588657a8af32c3f196c0e288c6ac3b3fccb0dc695266158662099056ac2f) (ReplayFast.packedGroup 6 0x233c4608d6928be45d436388ae9ad351744684f4b9e961afc8ba860928ba2302747c7b32be63a3c83487bf119e04b4b4e88d11ad23d2c8a186bf22ea483430488bd1182018481d4d69a0d21efc46788d11e7a35a428988bd006a56626b4c8c511a223042099345260e386c1448d691b2e52449f490ff20d540ee46888c108264d149838d971ad20a2470d88c71c9640ec30893e9117a360415493f306123dc2b0ad71f11a25bf4112822904563f14b0a947d11921ecc096969d241223040f784132aca22f446081ef260e3cf47a59174a41323243d995f30f7e233c747812d2d3a487c8a1920911b157ce3f1906c9e971a9c958521f9e7a144c9cad3952b314826759920d2411473e13c91cea8fb10ac7e288a6ac2b5a74b8f88d12dfa23242158229086e08ac7e288a72c2a23040f784132aca51f49835615ad3a04b43df955f119e22f401c82a92b32429c79e92f70a8e04e485696f50f6635d4af5906d20c23c34a76507186fe45bab8fd71f2dfa10ac7e288a711921f14856921b248e1efc46755f5ad3a58b63bb88109c9744e4b8852099de61624463827708de4452b8fc42b2e3e4824b7e8225045210dc1158fc51c961ab435385470aaa153c3f4962d114e42b43d987bf20da233c78695f52572231446c88a70f6641b446490710a1614443bb88150fe21fbc8d9864aa0e34be483890952c2a487c88a562d917a232425f813925fe5c54abf88cf2d4a192c06e90ad115658b446c8edd25f254ec8628f3d118a231c83792dd1122189c86c88b50e564f1c98892b29c971fa4725562d919222ac46c953b218a58b2725d20921d25a0c45e8e4b1f8a10acb7e88c90272459cb8a88a72a571efc4674e4b88563f143bb8e9f102a229c4578eb90f763bcc72586bf0c02184c815571fae3e4824b7e842b045208ac7e2952b21d23d2c3f492f69d5b3ab4af94f4badfa23242158fc51e7a147428a88c1117a07bc7a5848728f24c0ab66c27711b1459e3e288a6a8f3229ca429478aa57232435696ff0a9e22f409c87e92a563cf428e92dd11823d2c3bb8f7d082651d474f8815119e41b41599166aa5723243f492f92c2a54ac98181ef2d9a3cdaa95c4b511b15856453948526de231ab16d62d11895c7e215822b1f8a3f8c4535209adfa10ac7e2920911925a74b8f964f1182147442b8f3726a6236430d953b218a23144639023111e22bab8fc4b511b14826b7e842b04563f1490488d8ab1f5a742ba90112b1d4826b4e88c92a76431425a96d3118a231c3469175117a5a7445394c3241242b406e92c12d4a233c3ba971ea413229c4578ea1118a231c34685d70bba48242b685750f7a5854a95920d0c6618b4a1d9358ae3f180430993c71dee5c7643c971b9dd63b9c99d5719918a41ac49490e0ae2f35cc88a4eef9dde4d62b8ac35f25815c4e3f5920cae2323147b1917327f2192aa0ccf6d11de4cf2afac0e128e200d4b4e968311795bf62158fc52dfa229a907cf3d2ae2147445e920f25b93e06ae38ef2adfb5bf44628f810856089421b822b1f8a1f143df87b30f76233cafa969d283244e47e49705223a0a5445f92b91e1a41b4a32934120d220148a8916e9df35a7409c8fc89acf3afc9ac56fdadfa233c2158fc50f7e229aaeecf7d22dd57d685695f49aff3cf40f04d9b90ae5342b7ed6fd0456366c3e287c72be9366e2158fc5114d5046834838b2cfd5bf6b7e88cf08563e041128229086e08ac21a8fc5114e5a74a0886fd0e455046a0c91c7222a357c463969d28223f2414a91390e463f7cb3888af2026366c6d086c30d9a35fc325945f0c12180430988bd11824304aee93b92aca23426bfd6551bb635fc1a787c52de935fe6bf91791de222fc6bc9175117a00e40d590a31eda0b546b38ef911b559566ed8dc92ca95c3e45786cd0c955bf62158fc50f7e229a7c0cf812d3a2364b7e93a50e455046b4e9410adfb2314236842b1f02506411284371f8a44e495c911ca8335064b7e51278d2e1afa7c0c485085610dc1158fc51f0255f489392b9118a4e94391970f119e57d406696af0bca4baaafac0dd258200f480895f511795c3e3df88a69f0310ac7e28f80a55b4704956570da2c62362b85c8c525724472b84c6092d495c1e01980dcae0b04b47e65703ad4218247b9570191ae11b41be9044adff153c01988bca6a35a741469350adfb5a741469356ab17404cac556fb8c86185ca67945eadf3224445456f78a3a4bdab7ac03d01c13e063e288a69c37234470d8e251f01469e28591a6a7673df49d9564fac9e2322b06d60d11ad5a7e460885526a9438e87188d6a0d341a4b4f88bea78b4e7c9d293c4ade712f486956e99e7a5ba2b78c8c10a3a42d2b03c20103f6581ab77d12d22295bb67be92fcadd74e9497e56e9a0d2043c97b56e7a0d25b967fa838b25ed5b8e7be88572dae23429b0d3611c464452b70d1c71bc24d82b6fcc192a8e305ab6ed17320d55b6e7be95b6accb599487a56d9adb2235ab6bd6d711ad5b6620996d7870e415ab6ac8d72bca24ccadf56d3ad3a1c5cb62d57f25fd375e6eb96a52d8a36bc06e56d186b656a2b67c73311795b3642b88c0aae74044b1095731ada0372b14c0a52c5155ce808962101ba373c91a56c5ad4a5aba90ac8c90276593ab55c6af26e25aac46492152d3a179445f80932d8a2344ab996c925f9))))) (q (q (q (ReplayFast.packedGroup 6 0x4242b99c61b2e63220c9764f2b9e565cbe546969d151556ee4618609203146968d295bb117941369038ef4a893512445e4edbae4a30446129299118650145aa942918762fe48ff8f1724ee4a7463792a3252e2d7c61b8b4d18423ecc6058afd18062bd45798edb2869470646782a907ce47047e3904d061200c446d572da00e48a47728878a28322fc0489140ae571efc4535729a6e24bf2b93c8c70d1a48348374d6782620e2c80e55c19976409c65e51058b32231a6fbcb0b289e2bf2aa3cc11184a309c60b9547181546c65b19290ac33586446b4fd1882656daa08cff5282151e67a39478aabb557446c563b8e5e58ea7e2c8c11efa101c79b851911a13d2e28996b18c3e3cdab92cc690f02319aa4cd39f038a471a9d4d11b275158ae1f788c52c5654627edd26103823f6a8c4c8c10c1255bc95988512759411e82388d8ae47192c73191d29b874c04151957f0e45411e82388d70972370c405880f100e04e43bd87810ee21ddc46788d106be0e1cb9183af23125264460841322de11bc2519721118d52661cd88d7070e0d7c25c88c302721824a4c93712032231c862846f0e4645bc8b8972526621c1c38295e70d8219342098f372d6238cc45e9241006a44eaa4cc8c30c120d7c09c90cb118e190c923868d23a65c942b980dca313235c1c3835f0972230c09c88c52312229c9b896d911825c9492380e929324ae28c4c1390972235c462835f118610fc8c484691fa622fc7a588bd2abe184491e854f1182104c7e24f4b870e0d7c15491e520ce57ea8c4c8c5087e09e41af813908524ae48c4911b248e03a2823cdc311ae04e4823877b119e0d7c189803d1e9643ac9b88dbb1fa21ddc4684fd1919e12e41c3941f075e22f48c48fd1236235b406f4f4b89723d2c46090471b86230c46b8df7071644126fbc80f100e557c45e80331ea1441682388d70972203c09c91050ef65c0482288cf08de11ac189803d118e0ebc875849d094637dcb90903b0eee0a944685047a08e370c46188d70972202c407880702724e4c45488a71e96220c44288c10ef6233c1af83130eee23441c390cb2e460ebc463839b2e4a5704a4c8ef125723c144628891111e1a347798d672afe5c82b92c39b23ca43ccaaf88bca08f411c6ecc3f32921411e1b084b90272411c234843f118a203c6ec877711a1376646b84b9070e432c82288c7093e5c827a5c7771e95411e46b84b9101e04e482388c103de439c151957f0e45411e46b842926e20d846e188c30972203c40381390ef61e043bb88cf11a2507c1c388bd075e3f44aaf9189010e53ba6e1cdc306be1dec4675505a56623127b8c773119d370e09c8dc311b23dc446b880b101e1dec3c08777119e2344b608387075e4624a829047118a09e405481fd1bb1411e46b8387208e11bcad788c6aa0b370c09c878111ae1ddc4688387075e23647b8880b25fe128c8235721a5fe1bf4391543b846e58547b94f7191b2370c09c83610f021ddc4688f7111ae0e1c97f90d51b03128c1d74f719ee223043bb88d10ef6233c3c0836111b2370c6c0813911ae10ac1c390d5075e1274234943b07e6582672588bca87750ecb048f710272370c46c83610f021ddc46897230ef6233c3b88d81101e5c541548035236e417c0748f512bf637341f988c50e4656bc38288c72e425412b91c37b07320ebab90c8c10e461c1ca5d8f370c86139486b4f719b863dc2a1dd43b0856235aa1dd43b0eee2342a1dcf7d1b865b5aa3cc547210155962038ef4a4133df4adf547daab6233a7b8d60d0eee23426ecd11d200a22a26e1c4bf11ad36066c084bf11ad360646b808b1b02370c04f8093117e026445e8f47101e201c09c92f70a2a23441c38781075e462446c4d819b02203c403813911ae0df43c087771bb223448b78413295e23026ecc37d1bb20ebc1af877b119d360625f88d6a1ff1454b5988c0a9231dec467503b918a4ae49ee4e199c32451aa16c359071e50b2b50d3531e6e3b4c8115433a8665a844605713917e4bdcb8990e8a24f18442a191269ad35aac3914e4b8c165252b60c4372d8137c646180992a41578e6039297184630da7e2c4c126e23f1474788c720f6578c6f88e4a9e975b6446855e389824dc47e2839b1d1e231c725849d1e521a3488d95e29c97130497e4df1a6e20d8424e846b08d23ca434686992556231495c838525ca37c4b884e8f88de4bf27e2c27904ee2314463868d1e515bf645f809121e954e6a9c88c8a1571f0c855547784f251daa09c0dd2826037aa2bc8c7172e589ca2b56f7917e1fa4b7b568791a2451c89b83092d0d5856b0a88bf2dfa23240968fc4ad97231476396ca9acf231c8118d672b2142b623b916e9f8b08ac7e287c50f7e233c856924701b93f162158fc5114d585611596151d1e1f1485680dd248e1efc4674e8f88563f144535615ac2a10ac7e288a6ae3f3fa4237906eac2b5854b4e971f11a25bf4464842b044a08a421b822b086a3f1409687bf0f66233c7478e4b2abe22f415487c5027242b401a90a72b32038479e8d7525ee57ac8368f0d1de237348304e4b9d1e2344460841311921efc46787b3025a5a74a2e854f0c221eec91f91752bb24d1498388c7036e0a24725864b0d8e22ba747c8c90f6657cc3df88cf025a5a744688e8f1e963cf46b48513117a00d4acc4d698f7e) (ReplayFast.packedGroup 6 0x571aa6fca19143602e4a6f52539c6a2312ad3d5a724a55e666e288c724a6493cad457838f7e5e0aaa6c4752a99470e8e188c0af27233c96b979326255e5e912962f114d5e567a3943312965122bc9c9472c764b72716d3892a5a1fea71ad471015252fa979c1c11de94cae7ff9790a5b31ca4ae392d91d4a3bcaa47c8bd20d20e4c1c0839120025e44a4788d1257217b439480e7265640449798e351cf64b6471688dcaf2341a41c58818accb0e4cb324d73a8e235cca5f51d786a20d6c8bc54df9432286ca6f938f23ad5e3ea978f052b81359e7d08d66af1b35f4778503f918e0a0481f578ba02a525ab8cc1fd2e315e2621482b506b64b92bc3d2a9253d359e84990391ace4a7a7d2cfa31f4a298cbc2d5351e6135e66bc88c0a52f4a5cba557819f4240e29abcf470a8e4d5c2a5978111ae234445e805d072604b487a57838ef63c9c4545781919217ac7e4577fa0464d2abbecf7d2ef74e8c9d6577991064062bbbc0391ea153162cc94c52cc55dd68499660a0cf0ad48335691ad22231abb9cddb2b3a3bc2bb2cdd910e5538e820894122dd37ae62288d11bd6538ca3f9764a4773b7c91d5771a5063eeabb7caf503662bca81fc8c7207e494a7d8d2731e2e4aa4bac929f181a424c7d84dfb9bf64b72bb6cf0f27f135e68118d78aed75ca4998503f84163bc271bce37207d585e94992a52c2d5da69af8d9122295d9e78b9759181a5d8a7dad75b1f663ed4585944f24e55d9693b92a69f63309cbb1528d917a4a347d8800f0026236abb1cf191846599cbb0cc3d2ec14f6646293d91de55d867818fc0aebf591c790575d9e1e3bd26c6cd8d1b1e471a93ed27d2ead3d268458fbba13a5d3a7d6caf5286a2bcaa2bcfb32eb5407684e8f172e9e407276dcf311f41586e300961aae87376c6f096709f973c5cbac501daeb249daa1fc0eb226544168828a46ae8b49d47d9975b16be4a8c941909d2e9e49dcbac8f1720374a7494d8b97253e513c6b3d27325515066a0c88bc9b774d5436f9330acc33c646119667186e5984619974b24fa4a4cbab8ccf254a333468391f8a6af151c7a393571b7604c446b838b1ace43d44608f3d10ae44626ddcdbb119245a47b7540784f2231475c9406a6af4d5c79e901b1182215c88cd11911814d5e3bb8dbb0a8e153429e8f4711b2458c9ab827704f2231c462868d2e8a5a742b7856921ea44cc8f1906910323a9c7798599280f3adc85e574584ee231c13c88c50d1a458c3bb854d0a7a5d1474c87b50ac2501aba2c279118a5d1440a8e9f287e42f29abc8c90bd64d5aa03d40723c536ee7a385471b76235c1c5901d11823f2c87a88572e85407646b8dbb0716359c7e6901ca3d747ac76d5405a80a515ab33d1eb2ccd5cbeb978faca4735014b979238a3f75014b9791faa3ef5cbc8fb4fabae5e3eaab92d7251f753e86b978fa09e2b47ac78a526fa3d649ba935d72524d53c668f58f18a4db5cbc936527ba3d649ea954d4052551424684894051e914736a02909123995d6ea028b4caeb347ac5fc5757ae4a31b279dcf3b16093cae7958ad2aeab3cec5835753a80a2d3aba8d40516a15d3e8f58bfaae9b47ac5fe574bae4a31baba4d72518e15c867958ad0a0431dd443c5747a6e210ac9984dbb9b765d1c46b853d11b2250c3e29021280e22a2ba3d7472e41574e6108c07187a574aba3d01b1182215c3bb8872a0435a742f592feae8305440b38ef4ae433d1c2a3972121ea04b4ba04f7f86ae3dfaba0d69d1f915c866dd88d911ae11bc4639721118a5d040969678ae435c8409690209bcb21cc92194890c895d06834877711b25d0425b92ff0f8a4dd2ba0d0690eee23243e29374a04341a43bb88d92a7a1f149ba5721a0d21ddc46487c526e9441652493ed2209382621383ed0562103c0b790729beb12d446c53e78d563cda7bfc2af20cd5d0e79e901b23b936ee6dd88d72e863dfc6b38f4f11815d0e29e97431d321ed478588d720d236ec2f587770a9622f42a3854d1e8e4f9c7938e3f11b2409c7bf84b52bba45bc8228df51fae4c7c70a93712c2a38244568ef521fa10a44629721204256bcba08de4a043231402d902125c2478c8bc9602ae4350e4b9088c6ae875d0c46b97471ace3d3c46057479b761ddc3e29374ae8b205474f8eb71de55d0e6dd85eb1f913dfe2f590d29b7736ec46488d7096a23626ddc8c9025a4bfa9bdd615203137d68228df522dd37966f288bd26f636446ca935f020636ea9bdcde5117a44548e381031b2636ee99e8f6d11de0bcc6dd841b26f63dfaba0d4331bfa406477a973f9b0e36248e355e3917a0ac40b392dca79b4f344645235811648d2a14c61f0c0e3bda93bd725182230346138c3b23fe3c0c93b942918de5b7caf1573d8f7e229ab9dd169269d354e0fc8d52a29721548a557398f7e22c29dfd3bf1ec55cde3df88a6ae6b404c98d51a5a0220382b09d6131589551660395d3983a3f06b928fc0ac6358c44614fa78bca1c8a7e0cc391f813cfe4638203118e03b488a4d79918241944a793549e5b3cb47988f8f1492291c8ad8d791e7e22faa8ed51d119d59be811873f2ba1424679d90912cde231c7d39627161959be79d90911f4e513c5854f3b9e563cec568966f118a574ca008adaacdf3cac79d91b515a15016a02966f118547ae8f588cf2a8a46944685091960a)) (q (ReplayFast.packedGroup 6 0x49d47d9975b16be4a8c94e8f172eb230348488f9924f6304493f97452cc24a9c8498cff19fa4a7c43392a91f5a49ca6f6d307081e37b2aa2cc0d180e303c6138c212ec33074bb05263a4c622f29f5c77b10e537ae6088c25253251fc9538c0d1bd6308477a8c3d27d65512956d2ad1de95deebc092729f0b3e14ba65515816a54529b5c8d726d612d446c535d9fda4192a92c8c30c124bb271ac4b511b1369e6d3803d1c6a021cb264f03812a4ae2ad1c42f2b454a6694c8f032a4a30eabd0c8d1188a5e827c0c697118d4b2679e8519259223426d3cda51b4e0254a5f57999d6e205ab7cc77b10e540fe7a788d0a4b72bf4a2b558581720392855cecd115d3f6e3bd8874a6d723649b584b111ad475e8eb9132a6d74dac46c8d7911ae250c7ed90ab11823f3404995710c163cda855cd7911ae250c7ed88c11efa215c468839320824dc446096731f9a024c8558fe3114d5996a149064a157182c3219251202242ac06e4fdb91ae232446088c31ede1864b99916925da3ca49e0937111a20e4c8208f7d081a101c9aa86df118e3f6cb48536b918222f404890531f9a235cae78f4f11a14da6a3f8f072805542685587bf2a114e1e46186052c6135e66bc88d9096a235a7d8c8c7172e3eb494e8fb0aa0341a4a804f85a13249a274ec1591ff935e681b8d789acf3cc46b357ab9b465eaa728c8c302d64cae21a90809ee342ac1b18f71103135e646c8d79119212d446b4f359fca3cd477a543f824e50fa79ac479238d495e71393329af3235c46c84b11af2229c7a397051fc6495a6bccd7911b212d479a932b26e2354c4628e511d3a4dc47a397051f92414c7f1880910e621d47668edf1f0a5274445938726d139466bc88d9128612d42588f6f1f92414c728970526e23d1c9b596ad11a2457cae796652b0a23029b5ce9d26e223647be942f20823e141c98391111623449c393890eee4ee49b597911d163a347828e8124b61fea6bcc8d909624cac7a386b11af25c14b9b90ab119e491c06e532ba6563d1c46187bf119e491c855970501b94cae4618d7991ae2364af68f351e8e12c425a84b312864fc445388a926e23a7435597051ede3f24829924f22d239446bc932b248e40fc46296f90d9a192c327966511a25ab47a787771efa2304821979920d2150c26384cb1f0159961c99664a07f03741a68359207d4cae35588cf256a1dec7be887520863b7c76a8e7507264cac4688ea71e9e4284460979925664e369c687109af345a4b82924f0dfa23146bc92471c6a03741a6904b06b245e4054820b29ee4d744689033109e5ab26bcc8c52e0a493c46792b50ef63df443a90431dbe3b541c9839111a24ae46bc90a12ef622f4819805b26ba0984899577b81ce067485f5597806a565a975cdd11bb64baa79acf352ef6235c92bc8d9096a3f348558f471f92414c40492571182457c46890ef1bc9495e8558f471e9e23441c992571186466cb045257a15643bc8f3577b9e6a231c46c8f4711ae12c425a89431192229caf68fcd26e25dec460936d1ede3d3c829916911a20e4c92b88c327e218248f386a527de59743259431202221447aa8f3d098e3bdc9748f071cca4ebc46280e71ec602c47bd821726fa4dfc6ac8f6d25be37fc0bc4d599ab23ddabbdc8d911ae12d446484b1227e229c9b888c71f9a250c79a8f471ede414c37e915f118a23443bb8de5208240441c083912572039aadad5b511893cd646c8f4711ae12d47e68fe3118e235c46c84b1096a229c9b889431e6a23047a7905311a2495c46193f10d565dec46c88d7096a2f3c46384b11192250c2598f3511824db45b88b971616589c79d90972ea247347cc927b118a5004b908a312a4e3e94b978acd15d22c04947975316d2421c84c92692e9a229c9b890531e9e234492b8b5516c64a44845909d2e9e304493f88c30d564fc4bbe86a50726298c7b786ff0e0245a462296991f8647446918d331f2257b44548ccb1a0e3d1c42893850f021dec4018871119e306465e8cff1c6a51bca169101254e526c79691eb1f42594a9c2c8c11e9e23144638f4710ea40ac76a8f070ca6419479e92e9270a567479e8f47099a35ccabd8ddf1c695676462959d11a2236445e80331b8a039c056977325ba451c89b819702ce377c6ce8f6324ba3dec98d821927060e8abb9c8d9056a0adcbb99038a70b3b5446c8e811d4e3e1c44c889b270a4e24435849b0ff63adc75c934aa4af0e4c7a395032ccb41047be96649e6b23244539371227e41041c988d10eee3cd44618f6f24ae5e62bd5c351292d5ea621b9640af4f1f048c757a591a23114a8d92769f473e8cb9757a3a626251c96b57a1a93649dabcfc16324be45cc2248f629f4b3e6c7d2579da8663cda721ce411c864d62bcdd0ab0f7e5472ae3d04b2de95e5e1a680e0a91f3ffca47567581c6039c85581952ce957a64a190409d333b547c353d3a7a622f281cd25d26354f4e01e901127a6233a76dcedb20713aae57e945716bd35ce26684c725a95e1ebc39092af3322f40ad8f4726ae00cc02d92dd1f9216ac87a9133070236c292bc54f12964d5c7a392572f321204abe8d7325d5495e7a38fe311a2155c2a188cf0e5222a492b92d5262603742638eab1d323bcabccd169007a03741ac97990dfa231471a8f0d070257a482096152f2d3a664688e99075a) (q (ReplayFast.packedGroup 6 0x573ca4f88d0a33359e42f588c911865a748cc949f11a1466646b90b52cf2230c8c888c12d3a1784049915eacf35a7446188d7012659e445e91991192527c4688393233601742d785b11ef24ad4467945d2f3a565a8ccd679117a230c049969d216a235c2f295cf11a21ddc7a78de5118240448cc816900b64b741c08db1226559e646180932d3a235c7d9967911923d64b69949f11a20e4c89794f721023f647f4943325a609448c9957100ca53e483751939f665b6aa4fc7771b3621caa7bc8d71f660e4c822912f91ae5a7446188c926e210ac89788731012229ab3cc8c301265a7485a88d71f66517cb3c94f711a21ddcb568de51e2e3df42778627119e2314a3895ad293d53de2f2969d29ee457c6f088c10c16464c32188cf20225b04b57567991ae3eccb3c95dd11a25bb4b5655dd87264112b3cc5e5216a230c049969d11ae3ecc9b8843724a2202443988751dbe59e446895dd24160e04a4e9581118959e61c9915f22e2230285ac8d7216a231cb3c846f11b1571e7be9056acf359e4ae387c511ae4434acf8fb3208959e685a88c72b8e3eccb3c88d8ab3f230cae388d70f8a494274ed45b2ab959e6b4e85eb218542d685a8f4f2cf23a744605679ab8e1f14461925111ad42d6ae390b52cf204b485a959f2b5e3ecc98081a11f8a3ff2acfc8c311ae571c4688fc52b3e22f47d9839327ca5a742f592152f3e50cc0499570af3f3ff47e2c8c311ae571c3e29250a3fb30646088c2525323034a9791fca16b231485a88c91f8a09e446c56139b823bc27e2cfb31f8a42d40d09302a5c70564a5688c09f8b3f147fe4ddd9bba4b8a7e2c8d71186571c215937122cd55c646095711e6d49c646c92712ab942d64618fb311ae571c85a8fc52c2605640b088bd286617ac9e0872311b22344abf939f2db65e7c10d9674ac271f149284fc59ffa571c46187c524a2235a85ad5c70bd6230c46287c511ae3ecc88690b502b223048b88161117a058c0a794330e462364abf925109323f1492f887b08925572b3ac8c11e6e5c14ab850b5ab8e1f1446b88c301264932ae3d70511ae571c46390b52ce942b695c9575215942d646181591182024c0b088bd2ae250cc7d993c111a23cdc1c9917108de2362b3ac8c301263f8c46b90631ffa4dc445355c79186024c46b8fb32b8e2324096964f118259d4a198161117a55c48978f36aceb230c46b95c7119204b40498fe320c63ff49b888a6ab8f230c04988d72b8e04b47f1967511860564460812d0126058445e9571286642d4b33cf7d1e6d42d64618159118204b40498161117a55c4a198fb3216a23441c995b71eae4dc445356759186235c0498ffd26e2418cae3812d1fc6229aae3c8c30126571c7f1969d1f91571eae388c50dfa3dba9b6c46b25f9571e7e495c711ae5a742f2936ca0fb0e0483e536d918605644608161117a024cab894331f664f049b68f3711a23df4b6d839329ee45bc9b8842b086e08746f092b92ce938568b78e151fbd571e46188d7012649329e9c03327a559566ed96552b8d5986b308f90ae33231405497189e333c64b33566facde1cec81151fdaba647f2877cadb15fa49d487796132f01386e4688e1b081648ca84bc1ef212d5d3ea968816ae9b233c60c950d24de4992ba5d55d10f54d3e366934ea12f04b4151573b84e25cea7decef507ce10ec23454b3a00e52ca7ced27d1f3a3ef27dcd52d1e0a409ababc277054549c62248ef4a3fb3bc4a9797a0ab2f565c45e5725ae4a47f2935d26b24e13ef67de9756aeab5d547dc4f3b9e76425abacd755212d3cae7958ae89f533cac5735721ae422b9a7d0cfa11f514a5694a97589f7f3efcba54f1d9e3a5d3278dcf1b2e9d3ee67dc9750a12f425cba84fb79f6e5d4a947d28f2ea5582eb0588d0aefb104cbbe4f8da6e23e32b2ed65d1181576eaed88c69cbb398c72e52e98e464bfa79acf35118d398673088d8af3f5e7c46256a1ad422302b5ec7c52d79582690988c2aa131f14a844f7186c23dc2964c513259150fea1f88bea33f467c461561bac36230ab99d73311853f162048fc4ab17378cac550e3a1c6230ab65cec12d953a3e25a8e8eab0b54ec46450b3a86642ca827d43302ed4c3e7be885ca9c7538c46b5689ad122362a16c09528595b569b896d4a9a7534c461515fa2be22fa8f8d06923e15d6e42988729f673ecc46b84b111b13ece46180931f665d6c7e49705114e3f8c404958f261e490caf0530f9f92190cac788a6a1df2bd40de8af2aba7233c60c950d2ba5496e5af8ae324b53bfe77f91b29aa7185c3214fb391ae12d446c5547984a551c60c522fa0123ae49179332ae935a74096934eaeb75d6c46c88d7096a4d92badd75b26e2230cba48fb30dfa231c6a9916911b243bc808936b1d3a024c46b8943227e3cfc820838107220e4c77888d11e9e5ab4766884f293a401c45e816900b64c3c9a292d304b65c1489985e5209e4434072889f01724cca7d9d75b26e2230c462936b21de4044049970511b2534c7d988bd09de233c06e904b11ae4dc49b58943227e0e0482054e7a9ce0d34ac250efa6d64dc474e88c30126190ca1990809e2f5224b564e9d9d3a230abadc8d72e924dc49b588d9128617ac89f942b20813ece461816901424202ba4c8c911b212d446b51ffa3fe5d22934d2692e994276845909d2e9e) (ReplayFast.packedGroup 6 0x475e82b961928735b2446853a98eee59f26b3c8d10616359ab77c8c72a5a0e8410196ef26cd4e3673a8ed5271958de29d96369ffb21cc73c887aab3713d4acd5003a006235aa72c8d7274a4112b0fd5b32c3d43961c390e49eeb3dd445f554daa9a231a6b3c8d1070e4fca8adcf9b1f463ea4580928f16c64a448458fbb159a2b8c57e945716be4a8c94e8fcb181a3cec5b39087213249a4848909b24f6304493f95472532574cbb1915b1acd36c66d892fc9eeb48347ba4fc5ac5242029c1c87b1cf221cabdacd931ed9468647a8fd89fff101cb7888d09e973d2c46054c1a9824832975d29d20362e64bc29780a49f027c95c50a18856235aaffd4331e8e57fab35c8bd01325c0aa52d4a5118d523e260813905455ac6b5888c0a38b22fc7438e8b0a765762ac5c891116553fe289854522855dee8b4977aac3f587ca7f4e1f9c3e562c77a55b38cb656caaa3cc112a8d41361f3904ca4630f9c91857b7a8ba233a9edc61327b540e630693daa8f3177ca3c9340af47233c3bd97a2a0fb1a3446282791ed559ce9de88d72ce6414c7b78fc92e0a45a42ed907d20ae4bf481c8381072255d49d2939b11825edc3e3836308ba0d44467911d21e647140738f3d2e12523abdbd7b708d141f69de88d726e25854230842908aa41f446390ad01be038c7a3966b0d8a4cba83ec8d7277a1bf446c907d1e0659aca4b5039ae0a3dbc829967311ae40e4850937108c210a4a39924f25d6525a850c8d720ae56dc1c0957511a2369cb5e88cf21423ffc45e91a12f6940e6b828fc91ede414cb3988d720724dc4230842928e6493c9c192eb918e55f49758fc4a0735c14829967311ae415c97e83812aea40e446394e50c863ff4a7a9620a073235c7b793a522d25c1482996732c0240e49d4911d0f8e0d8c1a880d72af24712b63d6c722394ade39a92b6a64b1a5c992548f917a1864a47524f91ae51cc92797ab292e50e483491d6af6f11147bd4ffda77a3ff445e96a52f6b024407354e5a77a18449249227117a0724131809122655ece1ac88f9069a4ae4bd953a9a2d22314b008f0306b60d449d494e4af6743cc07357b190aa5be2bd7d3f922993c0e06e8f0301bd5eb67be8872a0733dbcb008468ad6f3cf4b5b53838bd6525a6efc38b1bbd488e3009222ab7b081cade57738dfa1c8a6efd0690726442c40a557ba4261a346b9d6ab0d7d56769b8961525d9594eb0a932e9db73b6c93951eba5724f72796c77510e5440657e978115c93d7e9b896151ebd5cee462973b2e2151be2f593a50e454bceb0f92f2ac1f50cc3089596a5b33d1c04992ecacd73d1c060966a9ee33b7c7aa52bf86c64afa8efc8c525723bc489495b52661475e9de87c706c20d8c8eb88cf1e7a016c03291df117a23442ab8f70a8e74ef47a3809328e53dc67b8877329e2150c96c51dfa77a016c8ef960ea70b4214835916d118d5deeb008fdea5434a8c9508b71255246d4bbd572f8d2223127d2d60125553dde3bb88149bff3c447f24d5982aa05bc77a537fa1e603729bec6012e453dee8799496a75f1e044395515aa2a2312732d7a7119d47268e488c4a78318649e057538c22438aba8c0351ea15e7e860941ca7cb18cc271864caf475e8c4674ffd8c2213bc3215579919e019402d88d12af222f27e2d6012ce1567e45e8dd7a266375c87a51d5a3aa231aac0d0b52b4d5bb63f98fd705022362aeec68d265d464e32286430c1a533aa80d3172a024c52a7bc63f266955e63ba9578aab3187caac512fa54e3e448e84db184ba4c327e1d0052c0222a28e8d1d11f855e766eb91329ef34974a0e575daeba50d28cdcb012ea9392e5668f2aa92b0e04ad6c46d208950666be9418a997365477a54a3918a3b1ca51521989ea190c30690070c8940fe77a8407207d5b6eb6d92f190ae2342b3ccde12cf24bc28e2d0f522660e041c891c4a29f41a482b5271a46207f42218ef11f670d5c234549f8e9a1d444085231869648c2b3ccf3d1e6d47ce8f988c2aa7754ec4645199ab2e23429c7ca1914364e3ca5853278c064c9a85acdc91b9e59c2945d1b30c9547d68fa928aa77b4ef4464812d277a232485a91991186235c3e296792856024ca4f8fb29eb316d479b4fb391a2230c9288fb31eb249347ec957f28664b4c88388bd00ba53e408e824f20de3fa482253bda16a466446188d70f8a4944b3c942b01263ecc9268fd9286644246c493bd0c8645ec32588c1117a139427988cf1e9e571c0b988d110e621ec02e82a90f021dc47398e1924e2453c90c88c704be411290cc8c10e464d5438095d09e8b233cb60904b1de20b2482f527191821c8c79b916921ae1c1c910927111894666b3c9199025a3f228ccd199117a230c049967911ae3ecca84910d24a249347ec8f4528662304b528f4f2b8e486407388d110e64ad46bb805d0f02233c08e82a92996412a8ccd679233204b47e45199a33223444619679293e3f228ccd0b511ae230c0498fb3233221ec95a88cf28e256b48408fd9286635dca4a904b2cea0e4c209957d093156b685a945f1db2235c1c988c301264944ad687c71c96525446094330c2e01942098f731dee48a4a7c811d268a4b4c12d8ee72695466685a96791186235c7d98f7d23321f1c92895b6a333230c0498e4b29a23f22b3cc8c311ae5a74b3c85eb0bc223248cc88bd0142)))) (q (q (ReplayFast.packedGroup 6 0x5986a979660ad475a8c40c50f1a6ae1afab04d3572c11567e2da959eb03b4ef4304981d21e15c6e46288c70d1a5c6caaa581d91ae607425a88d8aa032b0c81e8ac4b01f3b047639512afa33034be850f1a77a184445e90f10122607409688c100b6184c46b980f118e2314a1996c52a020e041c89823202200cc463868d2bbe4f6cb96981eb0473db46e2921101cd540646288c71182235cc0e90f1025a5b14a8098231fd24ef430888bd0122016cc07868d29f245bc7778f7d2aaa21e2c11d3bd0c2222f4048812d00b6235cc0788c7118a1a34c1196fd2b9e44cc1c888d12d8a41bc8f08599298a598c87d87251b8a404401a92d4b0474ef4308812d11ae231c462868d30465b1483785870b22168487d9000b04722f4048812d00b6231c9de868d29f25b148375097a27e4162878d81d025a540427a88c1301e231c46290f1212e1914b629822a1e34ef43098601301e231c462957f304640ac8785823a77a184c463868d200e5cb4c0fd33b2e363b8443c56c58dfa5b1298cd25d263154064679501303d60860f790e6aa034ef430880351179607e467981d1182235cc0788c7277a1844462868d286604b4c0f94a5117a016c048959725ba2344ac6884f10fa3ba4a80581f825a231437e957f11b212d497f581d918e4d9446253d3807a54ac9e9580fb01e235a885c3932215606e3bd88ceb01f1e049de877b0eee233c46883930c12603a90cd2191181397672e88c69d0f15047435213a426230a882ce852209606646485eb1f914d9646486fd26c9605e2f288bf01225a74ae788d6ac7b15c43e38f472c79605680884fa9f13235c7f48f889f07234445e82b91f055d5693a9754afbb2014bee4e4da6e2229a938c3e724e159e66ea96789cbb189472e554b838e552a743ce871c9953062c894c0b0273fdc46b53dba7b6190a7d2d1691f495d4e85097529c37386c4604ded9bda2302791cf2311b1439687288d6af0b5e1445e5223a446230aa4ad49511ad528e76094a2a8c351849de4fe19fc24ef2a62c59729894d468b49350ad6f5a74b5b555990b65562c08d3712b7d5eae6d497aaa03f407c4614e8f9d1e235ab34c7c72cd1492692493bca44f489c9de51059d124412c07c8c12fe6184445e56519db25942824d0491191555630994eb1daa5552a87ced92a1d60368da8e4ab01704e492550d3919217948694f53917a01449ca53e1a00a56d26fccf3d11a20c2c90085131bf222f415481571c323bd401a93e11ea55d760de975cb013443487a5807a77a22fc6f89517117a3d1c87f92f6b00b12d446c5803ad3a1f1c2bc80dcaffb230ca2f864b117a50ccbfe5105a20a5f4c45f58018c124acaaa5cfe50396552a9abc54726ad358e1f383ed1fc94d5e9ab88bea2034a449448b7116be46d48809456af4b3cec8e68fa11e562c049478b69213649ec5718afd28ae2d94943909924d23e5c92d8b5f253a4a247e5908b1f763034bd297d11ac6468cbb057ffac2a4ce2950c7bf231d496e7d0925b25415ff604c9080aff754b49ad57f9918a07e4a6c57f787da11a2bfad7d11832513c79d91cd16ce426c93d8f97119e4f8cbb0978123463cc452480f9148d5fce468841327e55a1646c925d11b24d6c98f843b2d095fc672d88dcac2f07e48354f9d919209e49814fbf8c1250cc81788d6a4cb49947df8f9d2c2d5d760d9975ca7c75f44bb1976121264a7c954927315ea2bcc0dd81af23453bbe777906ea6c3230c0fc946aae2f35dcb8b54a5ad9653aabc4c09b2f115e3646b95e9046e0e34bc654c7918e45a446293bd117e230c7a38099013e22f42899143298e52949b09115277e4f8ca0a56dda5725b72bf7d0690726557abf6c8bf0a3a5fae45f87e92bd552c66bb94b0afd3492c97657e7917e435c97b57e5a0d2415abf1d0a111855f8646b96152c3143febef851321fd5f7e79e8513260d456e8da8adb22b55f764049148afaf1eccbeb57db9fc65af46de92b8afb31a5c79457d7917e5214a848fe3117a3d1c28995f712a64cb2beacb572c2a2d52be9ca4928c6291a80ec8c9027212e486156359186022cb1a54c1a9265302aa7d54f11795e1615a809b25b949d67cd8fa3159a2b8c57e9275289e5e04bc288c69d57422c9418b972546513c7555761981e301c6129760aeab5c847cd8fa3159a2b8c581975516ce421c7db8b6325224a04934945716be4a8c94192eb20394b9615a809b25c95f466118c212dbe301a897cd0711b24da489756b3a0d21fa4b59916eaf9f0e7cb3857cd9d3e5762be4c7e72f91454e0549152af9722fc9a087e72f715f263dc918eaa43545ca9088c1284e22f2a52d169013e48d4abe94a4af8f0dfc24c57c591ae11cc97e8fff88123ffa992c08b2371391e8348fe920895afeb5f88c6ab5b235c25a95acaacb1034ab24e4d918e39347239324a8231bac97d5325a41a4c929e0d3c111814606b4095c8ad3300cc0ad81aaa0f7179483d88bd0a9e235cb739056a0f741ecb4e81392d3141ee019907b11ae4604a089056a97b3d1c2a394bcad03147428a968111815f0e30c8f289e470e6479157c1919207bc98157bf871a3bc2bdec46d2f770dfc85257b9917e3bcc3f195d8aecf4b4c8c34edb9f163e8c7d48b01251e2b345718afd28ae2d94948928916de2d8495495271db54a6e849929b2ecd57a646b95e920ad) (ReplayFast.packedGroup 6 0x230479b94b72c3e5adc87a92e90b6a4bb435f92d30dbe5a3c46c5255a4aa5ec446397b311a2432c46c57b38eee5d6a92ad2d911ae0a449de959d26ae495496590112c7a56ac06e52559182215479b94b710e616d488590f4af633c3c96c828b05224ef497097b12ee6231446c913524aa3c049ab97110d321afabd8c29125c217acc0180dd114e0d8c46785e52f6223040f78dd69e0723640968d79292b231c46b9555277a4b8492a9371292a3c0cbd990f3303a030c22592aaaf673c0cbd988cf277a039caba90591efa4ad292ad2d901ba039c3e388a708c20d6ca4a92b8a5c340440d386429af309e413b9554a9f353e446887771af240449e98de49af335e497094f911a21ddc46b88d92eb623142588f4f277221cc76f9255277a53ac308956f117a02447e68fe2a4ab235c9b5913f286612c4aaa88c5277a4954a4e94eb244e22f4788956f03923f9404887bf25ba0ac44674d79a9f223443bb975b118a35e4b5693b91dbe4aca6bcd4f911a2235caaa936b1af2233cb3b83eb07e244fc7a78f17259a3f9449093449af3555446b88d908de12c49b58d79277a5cdc3df93b3208660646cd5677acee3c5e97094f911a21ddc46b88d92eb6555478b970d277a2314824846f09624dac6bc913f2772569c34791172762042482155a780a6015cb8688d711b211bc9de97ff1ae657a4a15910d07220e040858109021a1f1c9af80e5035a569c05780b324b159de97094f911a21ddc46b88d92eb6310c9de88c520a6298caaa8f172e1a412469991d10962348c7c8846f2cee332c5e7936b1af245e489f8f4f277221cc76f951330325ffcaf4906907220e046b994751bbe2044a1587bb27da2d540498f3f02b246bca1f96f51de254b498393df0256373c05981e928124c6a9f6cb9916de5554a2788c527da3e2c7d1980d23362c04586928f16d2421c84c9269239a3e6493d8c191f2e2b349c78a311e625e045728afd28ae2d94948908b1f76551c94c978f2e1a2d7c951929d1f965f446068c3d23fe44bc87995a701c144be7c58fa3159a3cc4bc08ae515fa515c5af92a3253a3f2c60c8d072a1a574c603912f254e30740ae9073280630e493282b12a0e49bc9369786b0334b849de88c52aaa4dac46b88d929f223443bb975b227e3c5cb8684b108de1a3c88b93b130323f3407890430722041cb575179aaaa5c3446b88c5277a1f1c1a6835922f2455c88b8d9b9ae64432a7cc8c5277a235c46c84b12aaa4dac23784130726410caf496151e2e35e445786c3265d3c5e9708f6ea4ab235c92492550c9623443138f16acef235c25988d8a5c3235c25a88d89af73cf411b8d7d1af63db428992e0afff4dc4bff5555aaaa5a7446288c7025a59da757c8111d5e204ac0ecf470126474a6ebce43117a016c6eb5555aaaa235cc0e88c5118e53e46cd950f23c22344b628e44a3c34ef434691e12661543e9de937b2a1d3916462981d1b3653e4aaa8e4522bd390ea7886429c8b235c3bb93bd118e1a34998933b26b258547f48ebf208a39147418e42a2bf4ef446288c70d1a478c44895551b3653e4c0e9359277a231c346933b1c87236446b8777277a231c3468fe11fd23afc99886bf2c2a390c2d2950f1c8e48248228ef322be0e2c1c88e950aae3a6c45e92c3262a016ca4f8eed2f2244cc7278f891cf603bc71688ba9b3753e446293bd2aaa235cc0e88c70d1a4dc4442950f1fa223446cd86fd27324cec9ac8777208a3afc72291e31122227c779910d1c8255ea722d0091c8a58bcbc84d9ba9f22314c0e955526e2543c7e888d126e2543c9de8883118e366c959884f2d69366e6cd9300aa1f2304b6d9354a9f323149de955511ae6074463868d29f2543c80f88c12032408c8e9960926e2223c7a3957123925b6cad792291e6e5adc885887eaae33d1c46096db260255c479b94b72b3d407ea8788c5303a231c80f955526e23f44468972d11b13f467e888d6ae5b5cb446288c7303a5554a7c950f1ad2235c9de868d2386442c8ed91632d96408ca1a930122c65b2490997731ede4f4c98692332e523d1cc01827d04f605340ae8197034a015c029957908d6128424f92aca3b7476c37e9184a38755549de90591efa1ddc439572d918a231ca7c981d1ad2235c9de972d25663b943338eeb238621fc3bb88d09ad3366c9598ee51dd621eab96c6593001366e0f79048aa1f5554a8791e111a253e4462981d1b36593c32587772e59366eaaa950f23c223443bb88c5118e1bf47b78d9b10e5543e46b93bd2c2a53e44629555303a231c46096db2046223ca878d69012659d445e550fa77a555446392ff2a1e21ea6b4c0a1277a1bf4b848d692b5e600c45954f9918a4ef4aaa88d7303a231c346888329f2407cc0f86bf21e2024cad796152db616ac88896751e6e22f479e979d2d6d53e69de888311ae1a34a7c961527962304b6d86bf21e23d1c98095711e6e52dc45e85b52f3a5bf29e5d1e1279623428f0c8d7277a0e4cbf053cba77a220c8078853117a4f2c98880a100b605a446782b3006a4b72a7cd3bd11061a34998581f91824ef444188c5303a231c34686fd0d7e44442d58722a2234ef444188c5303a231c96c901f11ae457c468900f10a622f49e593112222233c1599247205135ce6b991d2aaab607446388c51af255549de957b2ced555646b84b511b1)) (q (ReplayFast.packedGroup 6 0xa4c148967f0a2622f46d48e17117e0a4414981ef2cfe144c79e8fa70ef6233c3bb88d10f02235c14582a9007248dc7be8fff2bce10344998dd3241e3d0443d8f471dd6567482293a52afa23148b993a7200a372c828906107e61f1c4544dcb9e8e1dec46780391b96383cb148ef11dea5ccc6d98f071ea244ec77b83f30f8a4e8a9d3d3a5274e51c26e9c8cf0072235c0b08193033e5d048288e0f1c163f7ca38d3a52afa4534a3891d2a46f1dec46780390eee234415485131e7a3e9c3c088d7246e374c1c694712b3a4bf49d2939f2bc637040c990c7033e5d0495d914c9b832314467803905523d0499f95a11de245cc6e093bf1b2a4eeaaf1c8c5119e00e415485131e7a487caf192b9033e5d049ee92bb9c1e4142a38cf4726ae51c496f567f91ae3cdcb3f93712b3a56ac9254da99b52230430492ba9c2345cc77a88c5274a3842a38d4711aea52fa95dcda90522230c46b88c10c1622f4a8492512975494e3bd88ceacff215c4688f7d11ae5b6cae396e325fa22fc834837f2cfe17947d3947525ee4e944678f4724a5385646c88d708d63852b2bc8c721962362b01d0cb118d606e1b1981aa63f236498f941d08de580a6d4c29105160a4c0f78da92cae231ca1988d725764c3c3bb975b1bca251445e94790c02230ca848099249951e64a288bd28f2578481588cf26e222a4b4a87c51f5e5eca987c8d703de0a4414582931b52595c89f88c72576234498792430c8a605ca3c88cf2a861dfc3b896c4aa8707bc148828b052636a4b2b8645248621cc43a95e11dbe5942a3cd72b0ef61efc76993b4b02f1794c0b88bf117a18449de56c591ae50cc97496c50e021bfc46c88c5216251e47d788bd0c22230c9de95432d8222fc77892b91e16112c85f95f70c725382a3cc8d70f8a459c9b891f11fa222fc90294790afa38bc86d530f91a2235c0f7829105160a4c6d49657227e231c95d9433128a22f4030981725d25b1437f88d9118a42c498787810ef638f43b888cf2fe6359c7d79069285651b4272959b238a22fc86d8f472f954c3e14988d111ae07bc148828b1b52595c89f88c7302e236485892e92d8a231495d887310ea19cc7688edf261e217c9bb8e9926e247c4b6c94751022233c3e28fae9d33229c45787b31d314aee3e388a711523b4c95d86110c021aac44288bd20561f1c453937111ae44fcbf291d70eee442c1d488d1302e51b4aec52bba6e21f1c46b9433118649348c38d711da64dc404c88bd0c0640aca16969591ae44fcb4a91d6a85b412cc0d5657918e50cc46b9657285a0d8c1a8835b119e1dec89f887310ea3b7c95d88c32a9e3d5c6ea90cca57753acb1f8ed91de24aec322542d91ae50b445f93bd0c2222f48a0809100b643d4834957507220e0488f95fb0bd63992a16c5e51ade235ca1688c3085611a4780943324aa22f44a288d7118610aca81902f03f64ef489f97e52c7e4d0497b954f290a133ca918dbf25a950b62f292e91ade235ca1986110c26180430488bd285a44fcb1f8f71223e3ebc95c88cf08525f94a3a4f7191ae44fcb1f88bd2fc6427c7b89344ac7f236446b846d2c7d3dc645e96c511ae3dc406280cf25724b746da90149ee34aac88e90851b223dc44678e09006a404c0748f952ef6446c04d932f273e3bc49b892311de950b6b6288d71e4650b4835911d210a363c89091e5119e3dc63bd84f51f8e21d47b88644a3cb236401a8d6701d24ee48f2979ea2434ecc8dd912127ed41ae46b80c52d1a4ae47bf90152766233aa16c8d7223e3ebcb4692b9119e4ecc80a5657918e2314aaa86fd1f4e22fabd9d555117e231c46286fd1f4d36fe3bd88ceaa9f230c91a90629adf58043915255918642849d0c09921015f8e9ab97e324095bee4a296faa5b35134b174fc78ef621ca6d4c8d911ae44fc46b846f1b5207bca19829305160a4474790cd22de10a421388c320d2184430986010c1222f47e392d91fca489c9d093452cfe018446888751bca448c860901108a64c7c6e89412a5b310ec89188749f8f22f47e380610eee23427e3c8bd084e11bc9a28fe508761e04230845f0ef63f1c7058fde9b53235c0f7943305260a2c1488da925b218443098601117a2364237913f1d1e5ca48b79139276236dc3bd9123119e4ee446890b100c23bc40449596a83335c4a0c52d991b2230c148828b052607bc6d4943325b2495446b846f277a22fc46188a7227222bc3e38ea11ade3bc478690df2a125acc2f2954f11a14b6646b8437227e3a3a6b7d3bd117e230c10195431ee6177c88d8d6f25d25b1488a4da991ae368c6d492d911864ef445f88d908de36fcbd99371227222bc8b38fa71fde1b34b2057b391ae236423792031d1e46ec7be840f088e5d2a96cc8d70c22184c30088bd11b211bc96c913f2e514b6645393b10f8e459c404911f216a4ba2a91d2312a45495646b937111b244fc7474e178526385c92a92d89c2f235c14882930eee2344885828b277a4dc44419059208a58647be8e17081a5adcbd993570bd651bc3e292e9118a55f48b99657119e50b495c906b22da231c842977caf670a4c3bb88d126e23c0c86588d8ad6f52d443d52d991ae0a449de92d92d6e56749ab95ab01ba1dec92388ceaf634b8406e95ab8f8e56aab5bd2d911ae0a44149877711a2442c14593bd20ae58647be95e7081a) (q (ReplayFast.packedGroup 6 0x53440488dd727521794468918f2b6e16dc87151d58d324752a54c0dd20ae4bf480b8dd52825553646388c503f25534b9d555186a210f423454a7a882190ab6dd6291de256f477a54cda192415c6ea93a52999402e15a838d201544ae049912b295d596604c88bca0e311cc83857afaf5e2312b3fd67f1b520a2c14888d72cb2215442896db26e2529c850974721c6230c7e186431e8e404406e84530c965544a5454a7adb64dc4b2c885110aa59fc6d4828b052256aca5391392066229c9788f630f8a0884bd856dbacb2215c468885110aa3df446b967f1b520a4c14582912b8e5b6c97e838d06fe22fc7d393a5118a52dc3219033257242a480288a90f8e1f14b1054b791ae0a4cb2c8f7d25fa5b6c42b88d12b8e0dfc1c6885110aa59fc6d4828b296d5bf674788d8a96f22fc7d393a5118a4ae481990a92ab35804463846f11b15966b2c95592cfe36a414982910c86192c71494b7277a22fc2f28fa71ce25bf48348dcf2ac2394c72d93412c7a205a6e7c77110fe4b167408814aac34ef445f97e721ae3d1cab08f36a96f59fc6d4864b0c8638a4a5b96592ab2235c1498291258a373cb5a8e3911a24324bf488bf0bca3e9c28985091ce2488445e88dd2a124fea962d67f1b52190c148888326224b1490d88b32f8a1afc7a39357099622f495f96beaf8b4014787967f1b52192ca5b965905260a2c96986c71e025c4290dcda92cfe220c9888643296e0a443e3963d0f8a54243d986bf117a4b84264921b117e179495852c591063c3cb3f8da90c96190ca5b965905260a2c14892c527e2459c89c97370f8e58f446786bf25c24b4c363921b01ba5c4446295b5117e027cbe2964ca96f59fc6d482911186190ca5b910d2e6658f49f8510dacfe36a432586431c52596446b82931b9e38e4b5a88d121925fa445f8fa70a1239c491088dd0ee221cabf4cfd12d6d52deb3f8da90c96230cb2c94b711ae0a4c14892e12fd222fc88685eb2782220c7818dcf2c96024445e851911a2432c46c564b9b8a592a886c8bf0c86230ca5b88d7221a4bb4a64963d3011443646b88a5110644348eb96b6afd30a441498da92cfe556432586431c52230cb2c85e51f4e39c4b7e906928ea233c1b192f1114a220c9fd88171b9e396c86b53c19b520a4497883632d7f4ad446756599b520a449b8965925da3f0c7a397b0acb34dc446b967f1b520a4485084372c2a4ef43219251117e192c8b388af2c7a54243d987bb0bca3e9c45e86cd2f62144cafb88c504425964b5f9142aab355649e09371114e202c43953c1aab259fc6d488d705260a2c14893c10f8e22a480297e911864ef445f910f06be4b841aa88cf2d7222f404c8fd91e4656a2bf4d3c10f8e5564b3f8da90c96235c14993f12fd14f06b3f8da90c96235c14982912782230c97888832fd3373c7fa97e920ad4f066d494b711ae0a449e088bf071652829e0c2911b5259fc9e088cf0526443c96088bd243a5b64964510f85220a4c6d4967f11ae190c3258e29051617ac9748e712dfa443c90296e6adfb235c82b904503aa48847fe90d71e6d5566b3f8291052636a446b94b70c860a2c1b09559220e45ec45e88cf2dfa177c9748fd3240202642b996e71efe4354a72957d2bf62312900c2911b5259fc1b088d7296e556488388bd2dfa45ec467864b11864bc444192009fa74dc485092f0aab336a41b0829125c203747a395592142438aaacd67f1b520d84a5b88d705260a44aac88bf2dfa3f4c45e919108d155666d4836105220a4c97080dd1e8e3f1c467955911864b0445e921d2c1a4b26439877711a15566b3f8da90c960a4c14892012e66220c96088bd243a5564b0688d0a403235cb3f8da91b9e3fd490097e983aa5ada6e7cda90cfe48a443d519191ae190c1b0919129e24b84b108dcf2fd2075479b921d221e4b2445f90451bc24dfabf4d195202e504ab7ec8bf07165bf2978cfc325da3d1cae7d2e101b94f06a208642a21f0e1c7fa910e9f87230c9ab92ecacff235c149967f1f864f0497e8f7d10e54f067e181ef1b520a4c14893c10bca573c46192512a123f8c45e94af0a2641a48b88f36ab9f4dc4ace8f4724963f8c23088a6a7834dc40f78da905260a4445f94c9278222f443995cf25e13f0e0f78da905223f0c9b8848510e62154bf488bf277a5324b0a8fe321ea4cc479e92fb1cce4f22bf4cfc326e236a414582911f4e4e94abe939f118a5fa4a6497db292e229abf4cfa7274a48841458da91f864dc414895ab10ea5fa485092512fae22bc3d9938cafd35fa446157d7afae49427e1c1ef1b520a4c1488fc3118a4e947d388bf2db621ca7e1cfc3117e55f4b7888d10bca21ccae39675071a4ae4b5e4fc3adb621cab3acf7d2dc65f944085497a77a231485090e30852109c9ab949708a640ea9e0d3bd278259d4468839322e15056b8b8ef0a88b3d1c9ab94eeacff1dec467877711a2235c0f78da905260a2c1488e17117e3e9cb3f88c32b86511445e9509282a4944864d0c911ad50564618161274a55f49cf9415118a231c9268fc3014a47aaa22c8c3117e179446b85131e6e3df442a9445273e588c92f8f1120ca231c23788d8a88b235c97e916f24a241a4a228fe2ac4722fc2898f3710aa3df497d88c31f4e17949d29415118e4194afb86e52fae588c8f890f8acff36a470b88bf03de) (ReplayFast.packedGroup 6 0x5e9aa10cf4726ae038ab30cecb1d8a4acc46252d984ee11bc88b5239ac12230a935c84f2565359e46884131acd37de9478df71f6d49e6ae888c09b9f230c8b588f523e553fea7f88bea69f401421f88a8ad77232413b84b52605603625f9030abdb4a3c7db8b0d2c4e2bf2a28d4511179516ea2d91baaba7574c7785423896a2362a33d467117d36c646b846f09624bf2a33c7e928cd480e46b913f24064ef45ab8b0d1732513c8b59187210258d498693071b62508c46281b70372096c8208a472bda2b6cbfe86350c6618b4313980d11525aec9a7580da0d251d460c8f3b239a2d9c84d8b6f210e426478a88c514c23e2c7d1980d16024a3c5b1929121163c747cb91b5159a2b8c57e945716be4a8c94e8f1b2a8e4a644678f471e7a4bd4a368099117a027c6658d3311ae1f143dd8a3129be3cc4bc0927325524a7c94a97d1187a373c4688c4506fe0bc48ff9235185a543461b8c07252e3074619927d24f2333c9359239102a1dc43bf945525b148e679d8b6716de421c84c88c51f163e8cc068b01251e2d8c948908b1e3a2b345718afd28ae2d7c951929d1e36551c3e28a311e625e0493992a9253e4a54be88c3d23fe30346918eb92c5e498c46c91d1247259826e7c777278e20546e78e55284157b68349475119e4ef48408f47260e3cf497a946d013222f48c3930d049a027c969916b118a508c01e93bb035618dcaf687bb2dde23443bb8815281e48bcb17889f1c92482c993902aaddf00f4bcd95a11c263f9aaf6d06928ea233c9d495ed102e234446c96ef2b425cd26d8cdb1230d5b46b6880dca8431ddca10851525b62372aa5d0052e714e8625a88d8ad1b2b948da97809e5f235c25e969d0f8e11847fb88109ed34aac3468f68a6c31a5c99752559e6e3b3483251fbac322342a6ed4dd118945de46193570d7137a646c84b72f62235cb4e88d9087612dc2378fdf1c0237a4461842b21aa11a4834917b8f8e45ea6f4c8d711b210ec25b846f1fbe382c7008de31bd255748bb88c1227e47ec2308e8ea2ef3f6c8bb88cf11a20d8c923951ca3f73f7c7058e011bc637a4aae93b910ea23443bd951d248e233a94dc7c52c595de6bbc88c29df723042ff8efa9e573cec7c58fa31e623e847958b01251e2da47d58ae515fa515c5b29287213249a48e6909b24f649cc9548b612512422c7dd8c1124fe551c92d929b1f5649cc954929f23f646d45b8538b9efa57a4834967a9f0707b413d9302a7af42a49eb911caf635ec41515815b02a3e0c9c584fc9b7b153c45e93571e8e5c2406e5211a0c24b7c6e69210a8df23240f79302ad175a2c4534e11a5ee4ac48f8932e9b1b45cc4629169274a36347085521885622fc83195212a2e5f944608f7d2959594e9b896529adf35cc9a0517ba91e606c408548f8982523c09c97b1acfe4bfab72d0692dc935ee0478d7a9e5b3d1c9ab92e101b956ae9b895aa9b5338e446e52c58ee24b1443a567facfe23040f78da90526235c3218f2d0af65ec48bd8d6f28de4bf26b7d67f118244fc46b517b9b5259fc46081ef11ae3cb4321857b2f6245ec4638d6f11b145ee148828b052636a4b3f88c103de192c79691070c8615cc2bb917b119e235c2bd88bd2f6236f492a88c525c21c8c9b090571e5e47c49a086e11e525a3488493a0ad1b221478f946d06be5a3486780e8a6c359fc460913f11ad35be46b967f118244fc7475255917a235c92a8d6f118a110c45e88c726c2552c391916d2ab2471a92ac36311ae3824462846907ce495446393611106533c8b68f62a4ab231446c8f012e224fe46ac8ef524aa07ec7b591d29b7b229c7e191090132495411b91d50d7d5ec69b892511f853cb614882932cfe23040f788d71b524b8479693712b5644fc32196212f6236f47e99139114e22bc325828b2e6e233ca3088c52d863c34b178ea1117e4ef47f090ad1f013a86148828b1e5a4dc47e9967f11825cdc46781ef22720a4c6d492e12f6236f446b864b115e56aca3096c31e1a231445387bb1d423d1c2f2957d25e25acca329473268151869b886cd0d8e51847d388be9e5b3f4c1498da92cfe230414892e111ae0a2c79688cf227e5a5497e8db90f8e0d6445490052d864e9446c846f292a36ba6dcc2932cfe23040f788d7227e4bf4b4a91d71e5a233c6d4829125c2192c14580dd1b72504cb6193a5248a21cc70b8fa7117d491631388d7227e4bf49d291d7291223441c98fa7117d36be7d388be9e5b3f4c1498da92cfe23040f7829125c2192c32188d72d724ecc45e905725fa41a46ea8f2d28ea36bc2f29245117d3cb6b6c918311a223147968fd18c4e52226d7c7c71b5e41a4b5c88bd07521dec9f5947510ea50bc2f28edf2b12024445f4fd3852636a4b3f88c103de0a44970864311ae0a2c7e98fd1119e5ae49d988bd29521f1c7e354a9a0ae4bf46ea88d7248a45fc45f88c5274a3e9a7e8cfd3052636a4b3f88c105224b8446b828b06c603747e888bf227e52a482b92fd202e3754b6193a51f4d3f461498da92cfe23040f7829125c20d8c06e8fd305164ef470b80911fa2025443997ad117a234442794a9201e5a5495996c29fa736a414884611fa53f1e46b88c106c20d8c467864b1f8e4ecca6888bf0bca463c83497e52d663d5c2138453118638549749747274a5ebaa68c64309de22f446b88c12766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53726c3d3bd29925554bb9937524065a044688fa72afe59fca198d8720d21f8c3f390b920865a2cb9e970f1de6233c912945d02d65534a3d88d91e7a144caf48e1b043a5c42821cd8720d24dc4af488d8a1735324abf920302b242e40ad8197118622f482190af274a45326c3d3bd29925dcc7d3957f26ea480caaa946d1b0e056485c815b032e230c45e888521f242bca31914d274a445a6c3d4c9277a5554b3e977326ea480c7d3968111a24524a3694332cfe190c3258e711c52361cab395eb25f21dc43bf94552c5e41fc4534d879c72361a8a4d3bd28ea233c9108e5b1ca6236440a881721f212d48a487bb117a0e3484f4d87a77a53249628f3d28ea233c46e90d70a0e38c491988bd2682361c01a816f1ea205a440a881110ea230c3dd854111b2409c25a8f78ad034ef4a648fa72cfe1ddc3f495eb102a4e74ae48e5b2d02190c3258e711c524b148d35203a77a5324bb995552cfe3e9c89f920311a21ddc9dc87e92bd6205473a8e81273a572472d91a72d0237ea901d4c9277a59fcaaa977326ea44fc89c9371200a22a43dd87b30f7e233c901967d2a3a383cbf1948511b212d48f895d921f23d1c45e944926da3562bf1d37522724dc446390cb11b1480e9de94c92022491c01e88c30c8650cca5d9503273a503490188c6a6eb2364a648fa72cfa12f49ba84692c02231c89f8e8ea6eb53249ba97e31e8e5dcc7d384bd2cfa55549b890a1084e10a422a90b7118622f42aa88d9213e11ac23693a529ba23149fc92b92bbe038284fd4c911b25accb3892a11f72233cba9d75110295fae3bb97eaa6eb44fca6488d91f4e4dd4b0084551d1e231a9bac4bd2cfa59fc9ba8469118642cc7af9753260e427c45e5773827212fcaaa87232afe5ec2b3ed4c90f8e5554391957f2cfa23449d484bf1e5f04e4bd8567dab5659f425f96d8acfb5324aaa967d1e5e1f1c45388a92ee6104c80295ab0e4655fc462918f1022205c46788d9096a0d64bd880d30192423ca168fb9283a59c470e93d71c1a11bc7289437118e4aac0b58d59215e22f2a16c8852f7a534ca165773882647c425a88d89e5f5324391957f0f8e12f41b097b127522344209981b1e5d59f6aaa967d11a2104cbb988c72b565bf2b3ec77729921f1cb3e87c72f5a4d94a7c88a6a6cb12fcaaa9729274a1c8aaaac5e5299155d63468fd8a9f3523cabf87230bca53229a8c8c708ea06dc9a8935ea3b3428411b560d89765832c10d82111914dd68508468a2174ef453054c9917e4ef69de88d89af31f1c3e280dca77b235c9de8d79096a04b4bd853bd91ae4ef446494c920d20e2c1c983810722442c9ba88d123b221cc6f2975b10ea3df480894f92aea250c7f4846f118e55549b28fcd01ba3f24b3987c70bb65e4445388a91d0222147538ed5205640b47dc8f872f16192c44d922927124d2c75c87faa9f323248ec88d729920e4c468910b071641a49ba838107225d6c439884f1bca40444868091010e22f4a4e95f92c9a2312abad3bd11ae5324885839311a247646f2901110e6213c7be8f4f11825d6caba88c52aaa53e4959949d25fa4924913903729d637f46ff55759192235ca64910b072623448ec8de520220e2c83493752aea57d446494c911ae55d4885839311a247646f29011071641a49ba80e6a3b3235ca64839311a2442c1c588c920d24dd49e991d908de369c82495752bea039a824d4c911ae2324885838b20d24dd41c988d127a647642378da710e6213c7be8f4f11825d6c829839107022314a7c9049200e4bf4b9495ab2e925b44a77952aae93232446b94c9221621cc7be838b20d24dd41c988d127a6476423794f925fa56ac46290491b4e0e441c0974922d2560407054ef918a4ef407294ef29ce4ec4b25868f266d369e46488d722160e2c8349375072623449e991d910e63df47a788c12eb60e049de8f47121a041c0498091117a1844afc8da7118a53e482492fd2e525ffc91191d527624f1c98e84271bfd476646b839311a20e04aaa8fcd2aea369c07395f923b1592e8b49580ada35b44b9488a6ada3231c46b96d101ba592cb57931d2b56073c97e55f5921a57d43e380e0af171804bc554c99f9a235ca6489432f564ef49b59043264e229a9b5c8d729924dac20996c911a15eae46b84b1299159ce464967308ce5eac7bd4dfb8c8638a43254dfd9bfa37eab56c03501c157e6afc88cea6eb1f149ba4ecf9d9e59baa64d4c91e7a5ab4a3951d788de4d7ab56cf7d11ae4ef48ee9439882650e2a64d4731efa4ef446b94c9208a5ab446491d7118218247e490532e0a3dbc9aa93cd0bb643d4b3c8f5922d235cc87991d50dbe21ec4398f0b2a2a4e3440488a8ad5b04b4b56528d9e7647347c58fa31f522c049478b69213649ec7988fa115c62bf4a2b8b65250e42649348f971e56496c880928d253a422c6b28fcb1f76468caa257318c265cc2b56d7b11af223627accf471eb243d2a64d47311ae3df4a6484132d5a2342a64d37111ae4ef4460860929923d7c79b85b521ea04b47e6573584e25ec2bc5ce630c9540de9de8609244e07244605473a8e604b47e65473a8e65ec46bc88d8a8e7415c8b793bd20b251cc46b93272b5640dc9e688a72afa5e2c46253278f8e4ef43e287bf119e491ca3980dc9c93220c4534fb3a7d65d947d988cea81f37a47f256ef8bd6) (ReplayFast.packedGroup 6 0x3d7c30496f111a2432c46c541f919e0aa41f9941f21d61e048a8981310214e16a64935728722304304957f0bbe479c32793850f8a15f29c2d35712261b2c4628187270937bea64967f20b5490691492410c9d46068c094c8afcb230c8c392fd2b7e4b4c128933aa6eb0e1421b9056afd74ef4bf54f67a0d23fa48b74fa7a77a532446395d9241a1a948375391a00e4e42a1cd4c928723e9a9ebc8c525724f5aa1cd4392afe3d9c9ba88c32fca4dc46f78437115e4014b639393096a2362b63d39f2afa4e9446292b92d8e42a29c9d4c92fca4dc49ba957f1ece230cb5c973d119e50e49c987bb22ce22bc802968b086e37bc38b913f2cfe5acca35821d0442374446c96711fbe3ee470088152fba231c7f38fe52e864d7abeed4c9277a5214bee4dd1a9924ef4bf28f67118655fc38b937528724e4c9b8968b2d6651ac110821d2e7a233c8b388af200a10dc6f7913f2cfe2364b388fdf1ba23f9c37e948529ba4be48098d7e9fcf40147ef8e012ce2231c74e82031fca59047f3887b26be1b3433996550c9551ae9de94c90f7651ac45e90f9290a518c88a57e5aafe4dd489f96b92fca410c7b38717287259fcc039680ad7312fc09c97b0afcb5f9425a88d8ad034ef438b913f2cfe4bdc9a0939d1ca638c432586431ce238a471c88dd2d0212fc9625681a77a1c5c97b93411c6244fcb3f939d0c96190c7148e711ca638e446e957f2f6204e49625807834a601a821cf6711861c5c7a395032102545c0b4864b0c8622f47388e2909d2131c82155199c5223729bad3bd1ece230c38b913f2cfe12f48509375273a540cbf292f6a6eb3d9c46190a126ea23149e784bd227e50e4866939f2a32192cb4093f91ca20fb446796b92cb15a067b388c3214250e489f84bd1eae116cabf97b10e2e42a41d5968111a20e34a6653759ece230c25e90a1227e4e9497e4f679ece12d446c4f67a9923d9c9ba957f28725dcc9b88def2c2a5674ae4968b115e4cc483691d50d86506c7869711118a4ae46db8e14aee7532489f93752ee623447b3957f2f6204e438b94391fee51b4a3a88cf259a3d1c2a7906d117a51747868129026e491c03082a92b324b7c0d2864b1c0e44e4998970f229a506c4628d51031a380e95c838d2d0d381eb949059273e4e941c68d59299a381c70190a8a59b4ef4a648f67227e4dd4bb988d12afe5ec409c871728ea233ca1c92c528da59fc9a092f71ca638c49669729110a4e7c9cd93a52bb2518c46293ff2776192c3218e291b514b36a6493bd247e4d0445788a722724bb435f948528ba1b0c8a688c72abe381c9664f67aafe523c89f84bd1ece5dcc4688ff71e6a231c72d88c526ea1c5cabf943908b651d446783ed1ac6553446c88c708de46fcbb54f359ece1c5c72d88c5097a55fcbd8977311a24dd489f94392cfe580479a939f263e3fdca479475119e0fb4b888ef523aa362298fc4bd0e2e55fc70083e7263e233c7fb83a728e93626a6481fb1b12364485795fd03c13cd67b384bd227e4bf27b3c45f2871396e25e93752afe50e49d286fd11b2396c6f784512e8e3f7c8ea8f671c023cd272dd3a5097a44fc97e55c9a6e2114489c5773a87244fc9ba9773096a2362bb9d4c90e2e55fcb3f9773129a57242858511034a192c3218e291e5e4ee473a92c50eee237472d8814aee71c5cabf8f2f29924ef4bb95375a9924ef438b957f227e59fca1986110c124e7445e930700c2234446c84b51e5e5dce3f487772459503e46c8277281d50e6a1c94c92ee64dd4b3e95551f4e5a044688d871c365f8483495e9119e480c45e80612bae5ddc01c939510e63d1c33995a126e2517497655a1a0d259fcad081aaabd35cdc9b895e911b1480ea64977326ea555470d967f1b0e5f8483492032d0223447d3967d007a06acad093712e7a48f4b0a951cab4356849e29040aa3b230cae190692cfe00f4a8e81ab1c2652fc92687c51b1d52fe46194bf096a2362a5fd4c92afe5ec4bf296b3017e08849d2911c9b1f55fc7b980dd1b1e0a54befce151de95f869de94c91c36361caaa977326ea5a044688fa72cfa59fca369475119e5f8445e97df21f24bdcafb8f47007a153c2a29493118e230c78685952b8658d4a5f9351035660146c657e1a77a51d446795d72eee57ac33a88729c3753246c395552ee6480cb4088d11f4e59f4b3f8e1b117a018498397e121723fac8f3864b1c5239c48a450b9a8ea233ca2e88c2afc3386caaa977326ea5a0446897e1118642e48f8973d2f6d42e625a88d8afc35dccb3f955526ea5a044688e1b117a01847f597e1096a2362bf0d4c920d247c4bf0968b2be64bb28a4d4c9277a59fcb4088d1117a01849838fa728ea4524467803528923d1c96297e69c3753249de937528be59fc6c397df1f4e555470d86cd11b222bc25a937123e257bc97b4e1ba9925dcc7d3937528be39c4b3f8d872fbe555470d8643217213a427190692085386ea6493bd118a59fc6c397df2aaa5dcc9ba92032d0223447d3957f0c22182c461930711b212d470d96fb1ec607e446395f72d1647c4a364e1ba992230c72884351e8e3fdc91f50b9a9925dcc7d3937528be39c4b3f8d872fbe5554901968111a255fc32184e909c642e4821d3bd299251b487c92f72bd6524c3b89454a173532446c84b5118a47c4bf290b11c2a48f421a843727f2)) (q (ReplayFast.packedGroup 6 0x435e86b94c8a12b4ef484a5077a0ee53226bfd0532991417682e94c8a0f34ef483c506da0da5322809c50729913f9628794c89fcf1434a6457dd8a125322700c511299159c628594c8a6834ef49a04dd18b065322812d02529914cb69de932cad67178ca6456c7929a5322a0fc51d29914e163f394c8a4831f8ca6457e78fd2532271bc51529913ab64a494c89d2f144ca6452718bba53229c9c5b329914ea62aa94c8a2e71764a6455db92a653228dec5e12991509e2f294c8a54316b4a6452ef8b525322870c95129913db62a094c8ad331544a644d938a7e532287bc545299137b62a794c8a6134ef407e53638b2653226aac58b2991428e2c094c8a5871674a644d838b465322711c595299153de2c694c89d7f163ca644f838b4e53226ecc59f29914e762cd94c8a8a31644a6455a58b0e53228a1d3bd22854be69de92f89bcf4ef497b52f5a77a4bd2932d1ff24c9378eae588d6aecf5d9c4615625a9925a74b1255cba992572c8349439097a07bc3f488d10826538c7f48de30856230c21393711bce51bcabf95a511b25aec13c846b118e231477a94510d1a06cc99d55a5ab4a11ac46c55cba87207bcae596bb11b1572eae58033273a3764b77539d9bc610ac46188c72b96056c9b89439097a07bca37957f273a236413c88c50d1a3e0c20995d728a2196c99d93591d7e53da7c1d4c9277a231c6f1842b11864e742148555287212f4a3798212d3a07bc818854111b23e0c7a395cb02b6388c01981371bce360c46892c3230248b2a7bd4c90856230c2aa94f72e8d4b0e9de94c911a23df4245848323765ed497c8f7522c24b0c2c98f0b2b1a428c96e8d55002a003477888db05de4d8a9ced3bd1bc610ac46195cb02b6388c0199371287207bc6f398212d3a4bdc79e939d11a24604b7b9309237637b487b8d93265e5a647b6868d08a202fc870539da77a50e4c10969d1bc610ac46192f726e212f40f7946f08264e74977868d118a09e446c55cba992378c21588c3117a153c71194332b39388ea6493bd28726084b4e8de30856230c2a781ef21fe4bda6f1d4c9277a50e425e81ef30425a748fd8de31186545c6f881591e8e22f487f92f69bc7378c20984bd287207bc8fd8de728de55fcc10969d219256fc71188bd02b60184aeb81e104aa231c32d933b0d1a231413c88d8add300cc6ec96ee9c4753249de90c92c32104c2a7955f1c46569487f92f69c47532471196e92465378e25e943923f66084b4e88d11bc64ef4a6495171be23d1cae588bc9bc7378c9509439097a23448fd8de730425a743dd87b311b253249de943928de55fc0f796bb04f2127c46388c525fa1a34906840923764d6497c95a503664c226f1d439097a07bc81888d10eee47ecc10969d10214a86a1c84bd03de40c4468877723f66084b4e92a107e6233c3df8810af6b3cf4bda9308a3f747eca644de7a99212f46f391fb287212f40f790311bce0fa4c10969d1bc64a8623492a129e9378e21d88d8a3f741a43f491faaabf4ef4aaf4de79bce22f4a64842b26e248f26f3c42b11860fa46f38de303de509c46391bd2bb623148b99698abb71a34b2951bda99210ac4619427118e056c1f48de71bc63c44a1c84bd28de55fc0f785552dfe06ac8de9173118a1a3499a97472bb622d4a755427a87207bcb5d88d8addf606c7a85309a9923cf428e9308a8a353240f0930d00c251429c5d3bd25ed575e20995d69b8750e49814defa992230442b851d1e6d556681c8642a4574ef491594c8aaeb4b4caba505ba87240c44085199a9923cf428e9198aeaf04e4b3f86fd118e236425c97569ab703847b68d5b23d13d7e3e28f5f1186235c92894c90bbe235c7af905b2872230439188c32ab237bc6e194bb27de441c32188a71152192c45e84e50ae639c43668099118a47cc463870124aa236486b84b527163ff282dd05b29915566a648f5f1186428446b905b28722304a5d94c9277a3d7c46190a111ae416c25e85df0e4645a4b5c95591eae41a4b7788cf25fa50e44609427117a4e944628dcf118e4ea446890351bde370c9c9864aaab353247af88c32142235c2ef8f7d20b61c8ca1c84bd22d22304b5c93a9256a234446790c9081a101c9d295592afa23149388fbf9f7e5c42938d27103f640faa7fd4c90a0e1424a90d45d1181370e9de94c91ebe230c2ef8dc320b61c8c8b488d72de65ec406a95209b8753249de8f5f1186177c45388a91b8605640b088c1117a1514275942729fe15f474b8eac9b8753242ef905b114e4dc47af88d911ae12d4a058dc29ebf235ca648f5f20b612d446c54f39f9250e4a794f5fa992177c7af94391f913d7e7af860911814e6ea1c96751181488636f88c7219623627afd4c9277a3d7c82d85df0e4650e44609167110a220cb7888d126ae56748649221273638dc7be96e32fce47c427293410f8a3ce42be4e37a9924d5c2ef8e3726aa21ec7fe9240afcf4ef4a1c88c12dae43248f89221258a5f9a81ac2a9081a05cc81a5499a932231a71bd4c9277a23042848e3722854e2e9de94c92dc6571c9c59069284a435a7afd4c926ae177c7e494390e4623043048f5f2de223449c284f509d615ec80888cf117a0d8ca0f864b2d8e231cb00846907da4e4ea6486fd118a5804abf8def0bbe370c78080cb27f24212b63d4c90bbe3f249ab94391182) (ReplayFast.packedGroup 6 0x408c9a5920d1d4e5ae440b91fb1f0649526facfc92b922362867d0cf118e5aac91f8fc90d624dc4ae488d8a06b235c9b89034a19f5aac91f8d6f11ae221444186b10d524dc48678df5208a40d6b6a8e4711a2507c6f3504591ae3f2425a88d89beb235c7e48df51152235c3db8f1f241a4114837846f11b1433e7e49371219e572446c4df5896a2362867c8d71f92433c6fa9034a19f41bcac8888d241940d69b88e472bca5764b72946cadaf43244684d6f9ade5b5c81a96ab247e3f2435486af219e5ae446b50cf9d2e22f48678361027255fcb52900501ba03a411d891323c535be6b793ab2d561ac435788d71bce47c47be8f36adaf35bc9d596ab0d621abcb6b8de711ae47c47be8f36adaf48fca0f88d11ade40d49d586af26e25b5c86a834708d2220c7be887b2eca52d286ac8d7247e507c4688d6f206a4dc4b5596d70d625b9486a8407081a3df474b88bd1e7a46dc467877b10e546de46891b706ba0c2c15484691bba0f9cb6d50359ade4eacb55923f0d621abc9b896f711a240d49a0914320d23cf474b90d511ae22f48f88f7d20521e043bd88cf055237749aa978d10f6220c01a9229296a596cbb28fb31af6584abc6d6ab247e1ac481a88d7228635bc9b888d9087610f4bc65029ad561ac481a934111ae35bc8f88f7d10e540d66b793ab206a3e0c46b91f11efa4462729c8c70c86192c7148e532ba24cea6eec8d106fe377281ac8a5247e5aac35896f711a235bc46b93712192557c6f38811295e22f479e94753036233cba890352b2e0f9c0ab8ef508d623626b7d6ab2de6235a9d5d6ab27565bcc46b53abad5648fc35893712dee47ec4688de72abe19d4a2e92b5119d48fe46b88c1247e4eac46896ab287235bc8149233301a522a919d02911825aac9d588d11ade5a0c45e8169247e4dc435486af219e08dc0f792331ff24c1c9d996a5027246549ba95a8a0535aac9d588d11ade5a0c45e88c10d62379c79e923f2872233c01a90292b1a5064c0692cf1efa1ddc98a88111d3e205475a8e9321b2231cb5d88d8a833233cb5593ab11a235bcb4188bd0d62379c79e88c1006a40a41578169247e4dc435486af219e08dca0c81ef246638e4983813906be0df4074864b277257ec7788ed92cc237349e3964910e54c1eb5593ab11a248fc6b79683117a23040b493710d521abc86782370d62379c70096711e7a43a43bb88111d3e205474995d91caa231c962913f260d48ce25f828f0eee54244084e39a27e415a6b7d3ab2fce234291fd6ab1f914a6ebf3929aa757235c46096ab275650e47e453ab919223049d5923f260651bc35886a90d5e230420991f11ade5aac6f38e3130224eac9b890592e524b2cb6c837f071a38e4962864b1c52394c91988171caa23748d98e6b0c62231499d92b92c2d48cea4288c708de2362729ce531ce2237291fc8c9096a2362983c8c1043e07e498388c503de4a2a9d5d3ab096a23629d5d3ab1182104cb5586b10d521abc9b891f11ade379c91f930703de236413b8279118e23143218e390c9650f4b6c92c4a7574eac13b88d8a75723042099371275656fc25a88d8a75723040b488bd02b2089cabf84132d561abc9b893ab23e248cc14494f1110a3e9cb6c946ca9e353c432153ab896a2362919c8c102d6104cb5586b10d5247c491f923311064eaab75d6eb11ad5e3679e941f1d2e234445e90c908d611b4b14978d1dea56f48058ef0af1b22f4b148173081a0adcbc6933ca8b7231c46c827708de3a3c6f4945aab93432cb7b88d0aee752144545659896a09e4bd856819186461c7ec81d111ea487445e580791864dc4a649767117a074490e4e119d2e22f2a64d3710d525d9c96991a0a51b509c391510ba2164a326decdbd29913cae8858f2aa77b4ef47084d6fa77a35ba8add4c92216456ab46d10b2d19519e9de9466a58f4b1ca64525ba216496a87fd0ff299137e66fc94c8a1a7434ca645101a2164402bd2d10b2f495fd688597f4b017602ca6457eda77a5fb2829d0532991518ea3194c8ac6f58dca644fff9ffe53228e2d3bd23895f26be494c89e973d2ca644e879d0e53227bad3bd1ee95d56a64910b2ea95f369de97cca97b52f4a6452eba992442c9754edba2163b6a93ad4c9221649d2bdcd3bd2f715f4ebe994c8a9835304a64507ba0f65322971d2e3299143be88590eea087414ca645781a2165e027d0d10b1f413e8e8858fa2ae4f5c9ca64521fa43e5322b7bd3bd2ded469e8d394c8adff5bfca6455f3abe65322b89d3bd2e2559ee9de967aad2f5a5ca644f1fa77a3c7ab41d3bd2d055bc6b7894c8abd74ef4af55639a77a58e2b02d605299155069de9540abef4ef4afb4f439e865322af7d5ef299157c6af894c8abb34ef4aec52f7a77a4bda8bad17529913a8e75194c8aa3f547ca645535aa6a5322a56d4ad299152ae9de94aaaacf4ef4ab3556daada532272ece5d29915156a2a94c8a8f74ef4a3d548da77a5232a06d3bd2819524ea4994c8a87b50f4a64544da89a5322a42d485299151a69de9468a3ef442c8fb4faba2163eaa936d10b24d94ac69de92b0a55f4abca64521da43a5322916d3bd245948f691e94c8a40b4814a64524ba4965322906d20d299148fe91f94c8acab3d0ca6450f9a77a43e285bd0b72991434686894c8a1d34ef487450d9a77a436286ed3bd21b9))) (q (q (ReplayFast.packedGroup 6 0x4eec4398f510f8e229ab9ec8c1264a55b48cc91dc9c93476499296ab11824774a0f88d11c9237d4b9e88ce9c932304992956d23ba507c7f2860923b25aacb5b88731c92190c988864b1ebe1d047148e9130294c9646188c1243a22f404c9325118e509c82197ed2b5e45a446c88c511ae12d4b2c94ad26e210d421b957d26a63cdc32c86e52e063fb4b2181fb1e2244d483497deaafb3d7c460921d117a4764b9e88cf006a509c46c9043096a56bc46297ed22d202648cc8157114e1f1c07092b9226a55f4ba554ad91824c9446388c32fda1bfc38094ad243a22f404c908129763cdcb2d86431c523ff486b53259186487445e93252e22373c462975711ad5c4690e88bd23b250cc9aa817326e20874bf688d722d21b9cbab9499115e4014b8853259186026446b918b91865d5c8c58f72a95b230ca5688c52eae235aa56d043295a4c9446b54ad9186230490e88bd013252b48ec969d0e463f24840919f26e2231cb9e88cf23324d4c3728e4d2c8620144395325acb223626d6c46b22dd36ae4618dab1b5a4c92a3dce9728f55fb6a138722a9e722443d988a8aeaf5d5ca138d7f28722304a7988d10eee5fb2a79d1d929e63d2c46787bf114d3d2ea7991d92e7a3d7cb608f4b117a00d404c91d91afe509c46c84b50e461bf4a1c88c129e64ebc45387c701c25054786962f2e1e50cc30685ff23324ec44029566a75f4764a7993af0f8e229a9d7d5c31ebe5b047a588bd055200d404c91d91afe509c46c84b52872230439193a50dfa53cc070941506fe4ebc45793a50dfa45a480295cd1ffe47b29d7d05f22e24eba7a5d1d91afe509c46c84b52872230439193a50dfa53cc7af88a7115e1f1c3df888f0d9a233ca2f96c1007a3d2c7be9171216241a4a0a912b01c13d2e4608e971e96397c43d4fffa2d2382c6e38fff2e864d7cbb494fa9fff48d4a0a96f4a9e75d5c9b894271afe1c8ca1c93a511b2230425a90c911a21ddcbf65757a84e35fcbab8722ade748344634d57a84e355c46091d9118618246ab88c123b2230c7e4872322d25bccbd88129026e53cc7be8f37283e23449aa956d117a3ffc9b884832b3a5d1c6dd93932d22231ca8a917b038606fcb7c91c09fff53cc6ab88c11efa3cdca0f88d1081a3ffc6f488c523b2230cab688bd2de64324abe90672c02231c23788d8ac0323049aa872322d2476446196011b76196484293dd110640ca6f4d4f31efa355c460872322d247644618fc92de656bc9d288c71bd25bc479b9355283e5b5ca8ac8c7084e5d1c9799690ade3476430488c2a9e7476446194f31aae1c8c8b48f5f23b2230c7e496f32de22344a8a91d326625d1c7a38ded117a5eec7d288c520ce47c48bd96a501c13e9639193a525f9419e05a9066af7755f4bdd55159aae5bc4468872323b2230cb799515118e1bf47d294e51189419e95c913d06b60e3483354e5a9ca477c95c55159aae5bc4468872322d23d7c8ec88c31f925bcc37194e523be5054a8a93a50d824bf4a71959d20d23d1c8bd80e120225bfc3265415a2d24ae446293a5216a50528efc38d202954568ec88c31ebe355c460872322d25bc446891d50dc65394a8a846f11b144b61b196acaa2b545446296f325fa538c88a937108525fbc89691df25723bc445e845322a603848088642a9cb55f41bf94e2add737b445e4d57a872509c7e450a1a84e48b2ab1d56310f54766a1391d91182235ca1c8fc8a3b3476446b94272de5476646c88d723b2509c39191692142355caa896eb20d25394462843f08d256d43e3835b30363bc4409957d2f9d5bae6ab8f4f11a2235c8ec94270e464284a5796eb2c0e11a4a3a94f4ac0f509c850843b087e23149d296072aca1262b75cd571e9e2344850955111ae509c3919169214224cc1bf838d2dd63bc4462843f2b69355ea138d5720d252bc7fd4d579e9e2344a13872322d24284b0c94e51aae400c46288c7087e1c0437f962b2976571c321864b1e6e4e0c71490d69ff747647a788d111ae509c39191691ebe42847fd8f7d2dd65ef46d888c526e6231ca3a88cf2d820fcc1f692b901c2421480891929ff73d3c46894270e4642847fd88cf07ce0fb4b0395c521913a1e7869492a3b3235ca138d7f0e4645a4b5c5607a142485caaf88bd02ae581c8ec566d91b211bcb364fe99fd2235a6f9cf3d119e036c06a80d921d6417c8cc92df1c0a37cc6c58ef4a51b231c4429371251a2284391930320623a1c46c827928ee42344628e2f1d521a342b2881710264cec8fd877f0ee249e26b7c89111b2231413c8f2ea51b22a44428e872a224a349814e879f4e3a1c9208ef2aa232244a8888d8ad575aac7e488d71ade12d446c4d6f9ade48fc35786b12d56235c7e496e52dee23449b89045110a220cb3388c72b922362b33d77d23e251b4aec5045a47e5aac35896f711a23f2446b888511061aa435793710f661efc4679045206a4324b338e97117a02648cc817302ae2364ae4846b118e3bd49068f112efd41167e484b511b15b96b55923f1f92235c3589371097e5b9482b8f7d208e21ca867c7c5219e35bc4545667a6e2379c8fd966723e13ce67c18f389beb3a5c45e809902c2487a867c8d72d563f2446c84b526e21abc35896ab247e35bc4418885219e227c6fa88c72afe235c3549035208a223478f95c7274541164638fc926e2) (ReplayFast.packedGroup 6 0x1eccb1795f3212a4b1486b56dd91824fbc45490651e4e1dc486b55139ebe28c4a1388c1264a2154428951316165b745aa9675119e35e485988c72a6a56bc7c588c516e23e8ca939405159a39d2b3ac8c121a6509c99288d71aae1efc3bd97371c6a4dc4b3a50b3adba230ca1388d71aae42cc7a38ded1eda22f4b838d792f063064b294d799182434c99288d71aae35e446c885711a2432c9b888a6aca735e4b6e8b551616594c46190b31bda22f40b388c1264a21540a894171e762d9c7a388d71aae3d7ca13970719964ea47b695c1007a42448698d231462215c46888512a2634cc6838f7d118e2e5ca9a95af21363e2c4628b7111b247447d19527210e12d47c88e4b21322c0478a928f16c64a448458f1d1e363e5c6f59295253e4aa49369645114e06949b888a92f7a3c9c8258f509af3594cb6e88c3216637b445e815102ce3db47a38f5f007a23048699427264a235c391916910ae234442a88511efa1f1c6bc962f01c20a5478694cd26e2505446395af2c3a231446c8f11257244d477a838d1c295056b6e88c32ca650cc99288c111ae434c7af94271aae00f48598f471af2215c4688f7d0f8e03843918295299a4dc499891d51eda58bc7868ded117a05440b391690dc650541c6916f274a11d477a91391f9d42ceb2994332dba230ca1390b325da474c442940d0f665fb495888c6a81b4c9446088d71aae5b7446194332166434c42a8851281a3df4b2f8ef72c62231c74788d8aca7235c6ab96531c9a594cbdd8f472dba230c46090d3264a235c6ab885510a23df4a06965f1dee3fccb1888c71d1e2362a06c8c121a6509c992885711a2235c7be940d0cde379c95e9812a81b5b74461942725da474c44297ed2562231ab29d7bb1e8e5b7446193251182235ca1387b30f76594ca06866f23a64ac446397ed8d2e5ee2958d0d3264a3df474788d8a81b230499288d7284e230c3d996530f76434c7be940d118e3a3c46c5653ab3a594c33792b0af773d7c01e94272dba230c46090d3264a235c6ab872322d2215c4688f7d243e5eec9b897ed117a429c7a9939505525c1c02a8fa50f8e1ecc6bc80e1052a04a49de906d2be63c3484a90a1118e50543c08f5120c20e34219918d115e0fac8b78d9f200a4e9423a94cb22b13e969b888a6af772364460932510ae234490f8f5f007a509cb6e88c321a6235c6ab8f7d219612d446397bb1f4a4254462907b23ba229c7fb888528da41e2b6ed6dd26e25aac9308df111794986460932510ae234446b8d5724c23f6c4678df510aa2144a1395c3118e57dcb3287b3115139d65728f312f014986b6e96ab26e249846f888bca4c34c9446088d72eae2314b6e96ab26e2509c930916b118e215c4688e75119e37d4afb87b311824c9446b975710aa214446296dd2d564dc4a13926122d6231c6ab96651151498699288c110aa235c6ab942710ae234473a88cf1bea21440b088bd2b86231cafb96650f6622a273ad3251182215442888d72eae2314b6e96ab26e2355c3df8e7524c250cc0b08e691daa22a2ae1c8d72eae23140fc95c29cd34bec77b90651cd2231c8aa81f91e8e3f62930d3251182235c6ab87bf10aa2144bab88c52dba5aac9b8942722d6231c9309665115149866f888bc9ceb2304a1387231cea4c9443896dd2d56214442a88d71aae45a4bab926110ae234479e8e971bea22f404c816125ba5e4c8c582b91cfe231c715870121ad5b76460932510a2215446b8d57284e1c8c8b4975724c2231442b88d12dba07e446387010dfe4f9c45e809902c250a479e921f25ba233c15c8fdb0f7e1dec71593131cfe435aa14c8c1264a214446b9757118a5b740fc94291fda5ce499288c111ae355ca1396dd10aa3b24bab88c503f2231c81588a7100a521497c5429918e509c460932510aa235c6ab872325f61b9432992f92e7240ac40288a6ae73235c6ab88aea7cf230474b95f72cca4f9ab6ec8c1264a235cbab88c5284e1c8c8b4885510a25b7445e8e972e72599446395c3119e3f6c76a88d9285211bca5c566591823a5cafb888d2cc95b7604c81611ee6585411b573991824c9442b88d111ae355cb9c88cf1bea509cae188c72bee4f9e3d988b0ab872304992885711a237d446b96c12b865d5ca13872322d221549f396dd238e587c97d94330c3257fc8c58de7270a531ab6ec8c508ea11dcb6e5261918a230401e8033119e22f47ed87bf1d2e5e8c76b8ef728524bec83292611cd2231c8aa81f91e8e5bfc9b396e126e2552cbd454cda99a0e3482b53e78dce1ba497d95ff22855cf6aaf88bcafdb230c30c8ded25d94c9646093250c125fb4a138fc9264a5cf49f388d126e239249aa96b72442474abb2c77b119e00d4bb296eead6f23049aa8f37284e4c94b9e888327ce2344ab696b71e8e509c7e4888326e222f401993eb11ae233c6ab919902a2580c3e38fe310e60a547a890c9273e4eeab01d3a311b2408cb0151dd8f8e038495c838d20ad595e7e4965d2cad4f9e460941f27ce5bdab9ed3252e7a477472488c11ec24bbc748872322d2235c3048dbb26aa4cc48ea88c729325adc89c8f0f2e1e5ceab9ece912e7a1efc453573dae7a3a466ab88d6ae0f0d7c77c8f5f2e0d5cf64608e492e7a3d1ca92573d919e5fb48b488d7264a55b445e80391c925cf4a19815126aa36ec99891d52932)) (q (ReplayFast.packedGroup 6 0x5a74ac288d8a84f2324a138fc8ad07215cb5a5161a87209c498152c7896a23628b4d45126593ebe7d78fc91f5e509c4644faf91ae50e409c958511b14ce667e947f10c2219c787840f29d63bdcb94978b26713aae7558faf119245a49634faf9d5609e446c56a7806a5a9c7d74eab91ae3aac93888c89d573aac79791611d564344b418e891d1a409497c8eb91eed5a0e3ab96b49d57235c75584b511b13aae46494271f914386a2890e0ad2f5ec44645161a2c23a2474690252d2e5a74755968311793aae7448e8d204a5a5cb4e8eab291604e47e44eab919e00d47558bd11192306446796972d3a3dd446b91611ab62d54460937b18863e4c7448e8d204a3a14ae091051e1a5a0c93b81f103de07ac56d9177118e2e5c92e93571462460ca938129199657b488587772d6a2dc457a8af32eb6213c95994351fba1aac70494c2a2ef236425a82791d123a348128f0d08de45dc8c18777227e20548b297292dda43f489c51779d123a348128e8526ae43a492e946326be44540e5820d2e5245da93bc8d711b2232425a827926053aaeb4b88d72d3a50e47e455eda12244147c58fa315b63ea4bac8b67213649ec7988fa128022c0caf68b63250e4264934927f1d1a3a14ae092911d5649dab4bc8d72d2e50e46fc52779f765d5493b8ac51586603c7e58191253a496c57a975d15e537e6a138fc8ad2f2364ac288d6a6535154994525d9d0a3a24aec53d19c6e37b49964d5b91823a24746902524e22364a9d969d2d0622f40b488c91df209e43bb84b528de3e740f581f12d5657ac89f9135253658b49dc91651bca3cf49a287c726b6404404c84231ab5458646b92711192458446c81392a756006c0088c2a2c323648b08f7511ae230c93888c911823a2474690252a765a749c58e37117a026472893d124b9449646c82792249458646b927122c25a74ac288d8a2c3235c93888c91eea23047a38e5127a2458492ecebd0eee23649dc916504f249747305161a4e2232446c81392a753af625a88d89eeb3dd475e8e891d1a40948b0525b95b6496aa00cae315ca2b6ca0097809eeb507c7448e8d204a4be4a13969d11ae561446c50e1a83e3a2474690251d0a43847ba537b9e9e2c328b0d41f10ae1ddc8b050e1a1c24cb2bbad273251e2d8c94892811d5649a47dd9547187647fc92d901b25523f2c94f8c0d2ee9408630490210c121a34806957f20de096446b943926025a7496b88d121924dc49bd50219fd2235ca1c93012d3a4b5c46896d526f64322ab5c68d2dba5a6a806c8d7201a4c0c9928dc31f914036a139302a87350e49925407a752501c806956b20d949c67af9324abab4dc48f895ef25ed5f0e6f697c2ad4b3b243029254a7e32d5cb558b54a17b55fc13b90bd20de53244614ef99df24fc446b56cb95c62c0a9f8d3f12c2a12fc89f9056a7e360347af84bf070e23449f888c502725ae4b27957f11b24074463868d2d965a9486795d50c025c6ca5292710aee4f1c43c8eef0c8a1dbca1e56a5ad562314463868d22ea22f404c96cb27de3fbcb8a80dd0c4e233cb5293c72e364082aeac8c5118e1a34b6590692d564d5caea90cf1bce3c7c300971b0f7a5a5c9e38df8a7e3236409c9658b01b60347af88d9027254f486294472e364ee4b0688d09bf31d5443c580da7de3d7cb558139301a37e4b9188c7203a23626fccf5f02722314ac288d8ae471a3479686be9df3235c4609615097e5b8c304956d117a3cdc79e8ef91bde23449f79723119e37e401a80992b315c8e4609615097e5b8c3bd88729d673acc8a153ef91ae4fbc77c88c10c125c8c1b087c727e256ac84b8f7d1e6e4d549d1941f2046234446390cb11b13be646083871fea2344bf6c8572231425ead5972311ae12fc82b53efae46235c25f93ef0752425a9dac77727694fbe1b087c7114d5c8e46494271f915b76b5586beadbf411c43950a79e8e4d5c06e4d719afa35c4853511fa0ce0d8409c911ea5134a449448b6f16be549c93a94569f2f1844883527fa4fe3e5cb6f8c0e9eb709e47975131a2622342a6bd3a91eda409cb178816a07340e432151459e8e0264b67ce11228555de7a38f9f240a3cdab1dd63b2aed3dd6a0f8f74ab1b5634b67524f81ba493c06f5501958a2b0ca809144a5af507cbf392f89d9f233c96a8ecf25ad5c66463969b204619fc6c195b0a55f4dc421592aeaa6746d4a995735ad3a5cd2acdcf3d283e566c46850cf8d1a433c8785609ac12230a8d8c8bd00c24cfa7dbcf9b1f462b3493a8ae316063aac7db91b0ad5b22f404d82b525bd554e0599552aeaf32f465d839f11b16006b1491b89ebf509ca1c8fc8a73712e479757378cc2199477b54fd9b2253f2a99d5331189544eb4188d0a64b4c9446b94271aae3f24a8988cf0f7e1decb9b8e3526e24e6aa89d3251182235ca8994271f923d7c42b88d110aa21447be98012eae5b0446288d9096a42c495c96ad20665c64a6b94dcad5b182ca5d88bd2b560264b56566b8c1659aac00d3251182235c6ab9513284e1c8c8b4885510a2230c304980120663d6c46396dd266244e48a656dda84e4c947e48f7d26e23a3c46c4f5b9182509c99288d71aae544c4288855118618243258f5b0e461c04b6e972325da474c77b888527de1eccbf656dd91825b741af8ef91b795b767b688c10c12192c8f38e292dba) (q (ReplayFast.packedGroup 6 0x2362957c8d728724abcb4e8eb1ab0a2362957c8d9284e2344463827111ae5ae495787bf119e0aa47868eb129aa1f1c8bf8129026e4904a1c8e851d1211bcb5d93b71e8e52bc89e8eb326823cf4a318eb9222a4d7c40a820d1b2e1e04794905f28660b2c1619593267d4ede467942711a2235c78688c704e25ae475880e125720e349db84b508de49047af8e851d125cfc91692f90f02518c875911526be53f411c8fdeae7f233ca1388d111ae3c3446382712d723ac407092b9071a4edc25a846f24823a147468f3d23325cfc70c90272dda5a2411c823d1c3e5a3a957c8c704e2235cb5c9241255e236423784b5102e5bb480288a89d6349047af91bd0f8a4d2475c88169d673acc6f354d5ae123d7a70cce190f02205270cd05f1c3253529a4d357237a4d02957d2af269223246ab88d6a55f231c95788d708de2362871d56d11794abe7af942711a2235c864937108561824957923d11794abe7af942711a23c3421592af21c611847a390672e1203827afcf5f11ad4d2625b88d8ad9f230495090692b8e5b3a7afc8d911863d7c9a488c71d624c94464953d2d3a09e48dc88bd0856509c4688f0d1d0a3a2474680992736419c6f8906328664904bdc9475119e4fa4896514fa29e45a29a4c8d911863d7c7589325119210aca1390cb11a1589e8348387231d3ac64618f5f264a3ac446388d92c4e5a74464827103f2509c46881372482432c46b96bb08de5a3c21a91151b2e388c9a08f471ee65cfc9a481a1209e07cc9bc81f4a693230c7af932511923ac446381f911b2589cb4e82712736490446b846f222a388c9a08f47284e23448658f0d269147ce3df877b10313ac675888d8a543230c7ec91871e8e23d4708932cad9f23044618fd9230e50ccb6792a11e6d3ac67af93251192589c09c88c31ebe4c947588f0d2c4e5a749208e891d0a3a34bdc8f4728a243e445e91f326934dc446b843728ea459c4678035257203843e388a6ac4f54ec46b4eb191ae3d7c99288c9096a2e5c7588f5b11863d7c99288c12c4e54ecb4e91b928a25b3c7468e851d125ee446188bd02c250cc9a493e98ae6190a9a4c8c31ebe4c94a9d952719962f445ab8b0b220a22f40b08adb02e6055ca3f8d331a46509c4688e8d1d0a57047868a3126920e3495c93e9006a0384825964523a23cac7c88d07254d4fa6920969d119e1efc8c75349a482230c7af93252a765a74a1388d126925b0446787bf231d4d26461815702e6509c4688f5f264a232425a8dad1dea11249208161286654ec13c8f0d25724d240fe93e9049618dc3254dad880e36b29a4cef1269200d4bcb5349ad3a233c3df918ea373514492090f8ad9f3d1c47a96ce9d63230c7af93252a765a744609451228a3ac478688c31ebe4c9446490812372112c21a93711ee607ec969953b04f212d4460969d2692509cba5848508d6120c77a8f1120463d6cb4e88c128a22344920909521f252ac79e8669117a4c44b1d92dd228e00d43c088cf0f7e2042ba5c8c128a2557492094ab10f53ac64618f5f264a232413c84b5118254ecb4e934928a2509c4688f0d1d0a3a247f48eb12192576497c84351e8e19ac7b991b903f6112cba55349972e230c7af9325119251445ab942711a244147868e851d123a349a48fe91d623adc46b8d33096a54ec864969d086e10d4aec90f925f24ff47a38f3d2bce44944678c192b2e22f446096271a464c945e88b0b1f163e8ca19816102ae3cec7988a310ae6190a79dcf3b16ce424484d927b15b63ea4580928f16c64a1c84c926924fe332c8e88f912b823e8492d910125064a747dd8fcb1a0e37aa892c8d71ebe4c94a9d969d2ad1579e7af93251192235c25a942711a23c341c3916f2bce50cc8dc844b22494d264618f5f264a230446494512692520c46b84b52da63aac8a28f729d57230c7af9325119209e446b84b5118251449a496d32696520cad88f0d28664bec74b88bd11ea53247ec84371d564904a3a9167119e00d495c94d92b6a038480287c711593aae99288c9096a09e47974f5f9ebe232475588d7096a23627afcf5f11ad3aaea1388d11d565b649208eab1186509c46888d724e22364a9d8f9d2d3a51d44678faf204936ae6f58f9123a1409646192711192231c8b581f9038e5a3ab06ce9722d13aae46193711d56235c21b924122ce58348128f0d2572230c93888c9284e23440ac921503de36aca3a8ef1119e0d34a2e96f521ff43fc7a3938aa04b235c93890251f3a2362812ceab26e2235c9389167204a4694a9d88d8a34b230ca1388d10f7e233ca2e937111ae49c44648f0d086e4ae414488af0f8e10d4802945f0daa42a488e94cf044246946a950259d564dc4453560d91ae49c44648f5b11b13aae75588d89f5f51447d74eab9d564f3cb064eab918610ac46b4fafa1f25172b06c8c323b254f4b4e843f284e234446b960d2192586423590691f5e3bd4a3a88cf07ce0d8c2344fafa84e2344b0c90692d07230c8ec88c92a7a5a74a9488cf027251d2a13c8d7284e5a0c4608faf1d563a2474690250eee3ddc75e9165102a3ae43f887ef11b209e4a1c946f1a0e58b43e391d10eee522cbad88cf1a664ee46ad92a71f22348c21f935b29b6109cbfb4d5b99fa4da4a0188691eea4be430091a70c52192a7bac8c31ca23d1c04c946711793ddea1388d72872) (ReplayFast.packedGroup 6 0x5722797d4392b0a3cbc46786091182184445e8279096a3accb4e8035273623442098dc328ba5e5405f9135269e59b49b888852f7a4ecc7afcf0b227959b6459932f0d9244a289ac609118209e430888bd1e5e233c01a939b11a2370c05f84132f2a5174b4e8eb30f661eecb1793b3226a4cbc3489128a73718244608279096a4e6cb4e86010c263accbf387772c5a3a7c836913f277240ac86087bb276622bcb3697cd118d4ece25a937123e23a3c86c88c69e5f182446086010c2609e425a8f2f0ef643449d9887520565f248608f5f087e4d6c3df881310223ee483490149ebf1efc4544f2f84f212d47974eb39d66235c6ab8f5f2d3a5a9c46c4f5f9ebe54e4463945128b2233c75988d71aae2324a1388d11e1a3a147449241255e43e445e911f28e954e6a2c88cf1d66235c6ab88c9097a09c4a9c969d2d72490446c9569087e11bcb7654599d660d8ca2c90431182235ca1388d108263d7c7428e891d1a4904b758eb128661844b079345117a3d1c6b397b92682231c75c8d632ea53ac6a2c8eb311ae355c46484bd208623047af8e851d123a347589011006a22f46f697b9118e4b2c8b04eb1a8b23acc46b8d5711923d7c7868e851d123a34758948f027209c4a5e97b9118d3ac69208eb306c6516446b8d5711923d7c7428e891d1a3ac488297b92682231ca31827122da445423788d8a20b3acc46b8f5f284e23447868f471bda038483388bc9d634904a2c8f5f26ae4d0475c87c5102d370ea1986112891516675988d71aae5a74b5388d89d6735fc46b8f5f1d0a3a24a1c8eb3248251649578dc3119e51d4b4e8eb0a55f4d5c8de95d89b87370c7af90431182491ca2c945103d607c492088d728724abc88292ab1c065a74ac288d89c07509c4688f0d25720a9482188c111ae104c7af96eb21f2380cb5652ab9d0a3a2407080df1e8e5a74aec52af9d66370c7af942711a2410c460945928a207bc92088d72872104c78687c72b56412c45480a9200a4abc96388d925fa56fc13c958525564344069971f2696437496296eb102e2044b078e6d0fe21dfc96595190c954abea1392af11a1516646b88c728b24b1cb9a5105815a04a406f545991ae410c46088c704e223642379459284e23447af8eb31b8650e4ac28129096a4744a939105255e1f145188f310f8e4904a3a88cf248e3064a278b991a0e07bc56d81eb03e2332c5e88d2308262c347c58fa31d1a3a14ae08f0d1a66432c8b78f912faa58541c697a525724a9c0708cff1e8e4ce2957c8a711b24dc48654dc391b2235c82188c1096a09e46e14eb391b2235c25f8f5aadd73cf403096eb1d655a9e46484b704f25a5a821d0432d4e04e4b5392af119e1efcb4e877b1d5d4abe7af88d7255e5a9cb4e94511d0a3a2474692412f724d24b068f47117a00d4b3496ab2c2a4b943e38363114d487e7428e891d1a5ee484a8f47243d380ea1388d11e1a02c470156a7a55e51447af8f0d24824d24b0688bd2d4e233c46b8f5f255e4904b0688bd28a24d24a1388d11e1a1efcb3496ab0132229c833970901cd58366f6960cacd3236482184b504f23cbcb3496571d2e22f40198f3d2ef2410c13c84b51ebe18249579451284e23447868e851d123a3492093492e323ca4bdc91d52d3a58948ae81a12f0a5362b8ccf5f255e514492093492cd2595c74b88bd00663cf482182790c12509c4688f0d1e8e5c6497280e126e24ae499891352f0a065c7b25719a84e2344b3496571d2e3cf47a392ef2482410c13c84b50f8e5c640d09597231e233ab34d04304f212d4a1c92af28a24904b219696acaf410c13c84b51e5e3d7c3049043284e2344b2b966926624dc486556699d124abc7428f5f1d1a410c13c84b521a25ee47a38e97117a5c24237945124824d2479e942711a23c348ea86a52cd203849729067257244d46fe88a7071a0ad4bc296ad2dda1efc6c58e18acaf3d7c957945124824d2474b88bd1e7a5de482182790c12509c4688f0d2e12595c78788832662192c89a91d52f5e44748a69669080e419c95c80b1015a06348bf88a7071a0ad4b5681370f7e5a1c46756579ebe3a5c45e9709255e514492093491e7a5de48218279096a1824a1388d11e1a3a147448e8d2cae5ee46b9969d2c4a47548ae917f29b21f1c1c6809b056a0d6cb5690772efa4d3c8899137229a35ac6ce8d5d1b3247a2b2bcf5f1d2e22f4b8492af28a249049a48f3d2ef2410c13c86091e8e595c8ea86a52cd24b9432591351bfa533c8a65669aef2410c13c942711a23c343e39669223a419c4535657a5de3d1c7af8e97117a5c24957945124824d24821942711a23c34998937125ca1f1c40b8eb729564d2c33686592cae40cc8339082ae3350e49815779a08609e425a8f5f0c1250e49579451284e2344add97792d364dc48658f2f24825c64a1897dd1fca4bbc92092af1ebe57c445e86092d363d1cadd937124725c2497287c7102e1fc43f791b30c9550c6b219696ae334abc7af95f1117a1824b4d8f472b764dc4346923904f212d4a1c9451284e2344786946f2dfe4b943e39719212a41dc833956f28615c669779718a5cb509c4688f0d01c24ae41c692e4ae3349043e38811102e3adca5597192eca55ba957d0431ebe4abc45e8ded1d2e3acc46b969d2872561446c52af9ebe4abc6f68e971d665a7446b94392b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x608489f9017248e4132b98c8c311ae355cc1097310c86490c322861324755cc646188d71aae232487384bd30425a5c8168f2d0c965cc4461937d247540b631e902d28ee23627aec45f1186235c6ab98211eba405e32192430c8a184c30888bd24761decba888cea47721cc91d88749ebb230c46b93711aae232425e96972022429c7ae88d89adb230c98288d71aae6084464913f097a5a5cabf929b0eee5ad46f2975b109e4044b1080dd214e35b480b939126e23d7446c5391a5fa415c6ea92b91de2231405c9390a60b4c1446088d70976555c4648361027240c4b5c94212db2234446c96a7218a231446391bb11865294796969aa94b55fcb8d93b8a3774c144609557119246ec09c88d92d4e2314a1088d70976378cb6c88d106c23fbc31a8627278e5ad2a10c8d92aae232446b842b11864dc4b5c957f097604e481883612d4e43147ae88c727523cb4a1086a1294a3bbc9068d6f235946eeaab88c90272235caab88c9237610ac461935726e212ecb4b8f5d11b146ee98288c1240a4c1446095571192235c09c96b92afe46ec27588bd24e260348ce51bba60a2304aab88c91bc6235c25d96d911a2411c6f255579aae235a8cec8d7097650e4b4b919d1eba23628cec8c311ae12eca1c96971142220c442919d2a7a23628ced439118a23648469477218a15848ce9007118e22d4b9353cf91824f3caab88c123765a4c82b8f3d20d24e2aaabc4432aad5a4e46091bb1dea5a4c9a250e9a68243a483488d10826415a883c617220d49c6461842b2a7d4c1646b9305118649c4464842b09765b8c8238872a88f21ec73c8872a3c74c0c7ce957f23c54686461842b234240bab6fceb3118956e6462845b07da56e2982c8d7260a355c464937109765b8cb6f530591ae4c146ab88c8a60b04e477c83611b7a549296bced528ed4fbe1b093eeae030d849f7c7c7114e4fbc4619271119212cc9b896e32e024b5c4628915218a4c14bd89447118e5a04c0394a320a65a847c6921d1fea3b4c44088bd2bca42f4ad2945127b202641aa92e12b513e3625993712dc6414cb508ff51f194b5e25992711eb62322741c85510e5556e25f943903de40c2b66d6cd2f6159563e288b2ad633a5c42a96b0a1a73a5c86954dfaa4e537c4625637a4e2232425e842b21915776aee88c2a1a74194303902322964d4a829d05321a62324b1b96552ab656fc74192d7201a55fcbc490312a2252bc87c8817201223647538279118a5cacaba91e2aa235444926555ba5ae434c46490532c6e4034abf96552f1222f40b4955b0ef640c404c928d231e5f2440988d111ae4934030841328763a9c0f08f6725a6483432d86faaab7434c464978920a658dcb2a88cf2062517494688d0a5af434c82988c92c6e5954bc487bf0f66521446795bf25ae556a946d41f2fd558de86988c911ae12d446c5789af12434c46490532c6e434c46488d7096a2362bc4c8c311ae434c4649053118a5e24810928d2caa521420988d12fce1ddc82d5789a1a6232446b84b511b14a3646190d31192414c80690212caa5214add957f2e52604412c928cac6f403413c88d8a1a7235ca1c90d2a1c34384b1b9788a0a7414cb3f885510a207bc7a788d12f6e51ec46b92b3118a596446c567facfe07bc7a788d12f6e5acc8b9887310f61dc4965864b1c5239cc86b95d10cfd5ede339860b0c124ad4bdb88c2acff59fc46b92f1118607440ea81d31e9e23447d39095227a3d1c831513d91ae450c9c5948520d2229c25e8f569f4f3d3c46892f111863a5c33a92b528ba233ab3fd2f12cfe51ec0e881d526e23e9c8fd92ff210255fc7a397e50cda4e2a7d3c8d7096a2362adfce972bed4bc646b92f1096a2362978c1d525e2235c8f8955f117a5ca482c8dd526e256fc44281ef23ce59fca3d81d103a64bfcabf82591f4e3c2c89e955f20224b746da982326ae566c97b52f1a8f6235c97895992c2a56ec462965911b14bc671a88d6ab331824a3d959927de3be4978559983de479c0e881d31e9e47ec468955f28ea233c80895991e8e5174a92547b83a2074cb4e947b28de230c82981ef051e0a24304864b22623d8499890b72b76489445e88c502725c2475992dd20da3d3cb17968b1166234479396ef200a0adc22f8f012f5d44c6b4e905303de479c14781d103aa074c82c90692abe22f480892dd02723d3ca3a9130a8df51eca379052a8f73d1cb4e96f711a20754a3d88c31f92235c1479525110a5ca482c97ef1baa3c7c7af88bca8f73d1cb4e96f711a202648a294af117a3e0cafb88d71e1649c491a88c9051e437c46c546f82723d3c468828f2d3a07440e9946f28f6565c8fd925111ad565ea3a8817119e565c74b95f72abe3a9cb959080a8df4904a28909528ea43e48cc88ceae575d3c46b524da3f65d3c46b547bad3a1efc3d9947aa0c7418c926972b2d1651ee3dd88cf28f6565ab6ec6092db9545e4618f472a2e10dc0ac8f73287207bcb5d84b528de09e4abf95cb118e23147a3959522ce229cb9595ab0f765214467803d2dea4c340d58637266e4cd478694b0a61b2314a6188c707d644fc986975d26b14a6e8de929aa26b5f9cb164df5a83e37d4468574fa6e210ac4584f2388da3c8cba78fd6af13507cb8950c1af921efc7ed877b2c4e204c860935b2f123ee29cdc77b0f7e40ac45455c9a6e2) (ReplayFast.packedGroup 6 0x49c445e536fb042476446484bd2d2e4dbc98283632c4260848ec88c9097a44fc87381f103d65a5c5868d0715b64e1c5ab909117a2332c4638b972a6a3e2c7d18fa92eb22d9c84d927b2416234462296c12a523b34769888127ea441c95a8e4325c2537c1bf8a311a66433460c9235249e3cc4a868b6f1e4a421c7c294a6aa53608490588d12a5244fc9688fdd22124b2a7eec8c73042476446484bd2c42517c89f98112d2e55fc21593872ece3f747898f3d0efe1dc4aea917311b25a9c46294a3236650f4b9b934ca5a3476446484bd06fe3d5a905d82123b2232425e945f260a44fcb4b842b270e4a6c3bb975b1e2643347ab8dd525955886c1091d9161a588490592d111a25ad4427949d118a5a9c46c52d1961a4b444639621241660848ec88c9097a5a5cabf9305085647ecab996b322e65e9c46787bf27d61dec27791f32f46482443a8ed71d4a39f476f8ef72982514c301934d1cc61922bd3d82123b2232425e913f2f4e0dfc7ab57a7b042476446484bd227e3d5cc1091d917a24b445cb8b0d118e588490595292a6654d4bd38a3115b64c14a988edb21163eec9c38b571f163e8c7d4975916ce2c049478b63250e426493495472d824e3c798925b253a3f2cbe88c3d2ae6424484d927b24fe4a6446484bd227e5a5c2158d071996517c9658fdd2a9e0bd4178950d188a30b460391ff186e4a5c789877b1006306465e8c1d1f824a4c6198ccf24fa4a9466691f91a66499c8664f13aafe21d491497e4aae75e9c58692d12c42482c982982123b2232425e913f085647ecb4b938728ea233ca94905706fe4b2caf78fdd1e7a4bda965c3633042476446484bd21ce10aca1981532596390c9709573246a493c23488c52a463c4ca4e4fdd918e55fc9a28fdd2fc95e9e98296213042476446484bd085647ec9c387c5237a481488497a709d62044b2a945f119e15f4c0d86d12a524f3c4625621a70e49c445e520bb04247645e8938716ae42449688b9715b6231ca9a8f8b1f463ea4bac8b67213649ec46484bd227e10ac883920b0c2e28c44688c451a66586486691df06fe4e3c7988fa115c62c0c9478b63250e4264934927f2c4248d47215621b04247644649387097a5a5c87381f103d6341c9828b5717a2332c1a894a7a20e4e3c518861715b6354c97094a72c42493c4678c191b0a554c6e488c516de5434a8d8cbb236a3edc607975524ea5e047dd8c2528ae302c61d8b5f184247fc9518c3720364a5c7e59293180e333c60e8c3324fa4a9466691f924cf23648e884a124ce33f4baf52d1b042476446484bd218623629c3d82123b223249c396ab11ae4bfc215930525a223048fd913f24961f1cc0d88b3272e21d44398819118e3b5476f94eb11b25a9ca03956b1189492e982982123b223249c396ab11ae4c0492592d1118210ac8fd8f97227e4bfc6de88c727a222cc7f7947d118a189cb918613294a3894815547db0424764b5388d89f2f46f494d8f972f4e51f29e8d82123b223249c388d708561f14a8487bf290a22f446793d11bda1844721924720ae2344ab5809f01160dfcb2688c49b7b608446b91d911924e1c96888c1227e10ac9cb52d1b0424764464938725fe18249688dbd26de231a6dec8d71b7a55ac462953b11b14b46c1091d91192235c9258f4f11a258dc7f493870c12192c97f957f30363b64b6692d0a49760848ec88c9270e235c97f957f0856378c460924b0f8e0d8cc0d88cf1d063f6c9f5885124124c94b6693c2a64b5aac76a88b2a49723049259325118a429c463868d2db9429e86188d8a64b235ca9d88d8aecb5d9445e5821b0424c944649387214e231c46b90c511b14e1e25e88d6a14f429c461982111824e1cb9993251192235c6b686092b3a5a6c8e988c523aa4bb498588d9087e41f4234819b0c963b64adc9252a5db09e446c50a7b042230c6b688c11bda429cb8488bc9adb4c143e388c330422304304981b1ada4bb445995bb244a3c9c46295db1d662064753906c9adb35b4c0d98211182230c3048def11a24c14230846508ba235c3e393251192228444191511bda511445e88cf1d9e204471f88d927264234b5290c09d9f233c46096b322e64bbc97d90651e6e195c767966f0c82139c7379322a2a34544461969b23a6475446288d904f25ef41ad970a9adb606cc1093050f8e35b446088c30c12190c3258e290c4e18949be961b2d4a23147b693a92fba3f949c98eb32d463bca6b6c8c330422304304864b1db321cc43a8ed92295608646188d71aae2324c1084bd2d2e35b4a7a86010c26606c91d902d0c8953d646188d71aae232425e913f1ada11849cb88c729ea4cc434688c52a7a2362a7ac8c311ae355cc1088c90c9612f4b4b913f1ada11849cb957f11066044968981b24754e5e46b939725f947be8f794f49adb230c46b8d5721ce6084464913f097a5a5c6b688d11eba5cc47128f2d0c86405c27591df25fa415cb108dd525722314b4d91ab118d405e6b6973111ae355c87388c9097a1dec467878111a244fcb4b81f103d622f403082a91c1200d49a38f5120c20f9c6cf90171c42356477a91b12c66481c00888db20a609d4463501791ae355c46484bd1eba44fc97e4e2591ae1dec467878111a244fca1986090c2222f403082a91c124d149a38e25202e40448268f50a02f235c45e8e091aae)) (q (ReplayFast.packedGroup 6 0x378c46c98212d3a1ddcbf38811102a3a7c45288a30f765f3491196b52eb6213ca4492b31e5e48bc9a057cda60a2304bf398212d3a235c6ab88c90eee20443dd842b2f9a516a70ad5a31182235c9828d571192378c46c98212d3a23147598f2f0c96385446887772fce5ad4b168e9f29122294836978b0d7d47be6f6945c9c2b385446b88d90962568c46093051aae23246f188c5087e09e479798212d3a51d446791ef0c963accb1f91df2f5e40f40c88ef51e023874a6b959ca3df109c1f68e0908d247bc45e57af918a10fca6e4e15ab46230446b8d571192378c46c88c51e5e12c413c864b087e41a48fd8e15084e5ebcba355a391b2568cbf388d1270a490483488d70962355c4648e8b1eae5cbc7fb905923be45bc8588455084e11ac23788c72b76231413c8f2f207653749fc864aae5f3df4b9793eb119d5cbe46b93052b465f9c46884131efa23648349241270a5cbc7458d57119212c4c10969d2c32117c23084550852120c7df88c704ee3f5cab68fb9117a5d444094fbf91ae2364ad1961908aa5f9c46884131efa3d5c8349241270a3a2c7df8f29272644627dfc8d72fce2344206840720d249049c28e8b1aae23248ea868d118a09e47df561991ae5f9c468840d080e41a492093851d16355c46490cb118e58648ea868d118a09e421f8fbeac33235cbf388d108263df47ab906924824e147458f2927264462794c6091e513d5e8349241270a5f9c4688e8b11ae355c46484b108563d5cb0c90031b5a56b47be840d118e384446788d7246a3c2c779906d0d2e5b72708cf7d27d548d691a842b09620d8cb608ef11c2211a421d8ef52b7a438a708c3e71dea4464ade8e109d17235c6ab88c90962230c2158f57200636b4ad68f7d081a231c7458ef31e1656941b19235242e3ef2ad2cf7d119e1dec4394e8bb0425a747458f052b4a56fc45e93eb119e235c461842b09626084b4e91452016485c77895232aa15cbe83488d709622014b9788c31eae3df4439572f91ae355c46492412c5e20143d988a520d212c483692251eae3df44395225a44a4cbc797972eab47236446b98212d3a568c461955f117a1824b8488a50f8a1efca3495252662355c7e488cf1e1a3acc7a391d5025204dc89688c52032231cb47846f2d7609dc96c81cd1b2e5c5c6af8e232c864c248cc80ff03424e040f95709ab46230cc10969d2abe22f4b8495a311862364c10969d1f924c1440b88111cee557c45e88d72dd212c430496372b924ea47b690272daa231c2378f511fad5b56ad188c311b26084b4e8fc9260a205c4088e772abe22f446b96e909621824b1b95c927523db481396d508de3d447eb56d5a0a6568c46198212d3a182498288172abe22f440896e91cee5b5497c92fb0c8639546aa86ed0dd638f472956d5a0a62364ad188c330425a747e49305102e204473b955f117a235cb7484b10c1258dcae4941f11a25b5499895bb1ed22314054843f20ce369479156d5a83e23446c18fe52fba6084b4e86a52daa479c32594ab20de38a4b0897f0ab93230c30498212d3a3d849a08de71e52572472a97dd1fca479c32588c71c5241f431888dcac6f230c13b8279280e231cb4d88c49e736084b4e9305110a3ce2878c60921e1568e46c95a3119e4c14c10969d11ae10ac25896372ca24a34468846b08da4764464828922f65b04bb288c5087e4ae423494dd223a0fb41f396a8aecb235c98298212d3a10ac25896372ca211bc463928d11a25b048ec88c929760a248bd94af258a11ac2368fe92aea5d946d8843f257211a41f983ed07ce192c77a863703f6092abb2c8c710e62044a4294aa9b63231cc10969d11ae10aca57957521ba52ec3bf93370e161c3446e91b30c9e192c2718db12ec94cde463906f2676428ca1e95d10c9e389c99b563791ae476421584b130425a7498293032d763e74abf88c7118a4a3446896371fd2127c96294af29760d8caba846921ba41bc1f990a3290a190c7298e3d1021568ec10969d260a51d26d8c8d7085612c4c10969d260a3df497e8f571b6211b423588c728ea215c46788d107e6568c1c6836308d2401421d843d24be3bd4778921f040e3c14817962f2d5622ca7a8c45b08ba3d42c10d8212c42235c8ec88c9097a5ec2b10d82123b22324b108de311823d3c468938726de54a4463536fa3b2232446b9637097a094414b81a1205d54a6c1091d9119255fcb108de3270e235c25e842b1182235c98081a12ece37c445e96b12a514a8696986eb25415886b1088c1270e60848ec88c9260a235c25e842b25fe55fcb288fe926de3f647cf92d304a2231c837933b2146521432886532342528c321914b0c9638a479b90d725864fea8d0d82123b2235ca9d88d8a6df5884460982123b2232446b84bd0856594497f938726de40bc8d09433117a3a5c90594112356231aa08d4112d9d482eb1088c13042476446488d7270e12f421592ff2ca24dbc8d088bd2afe482c46396b12a53434c46c953b2945482ec1091d91192235c25e91ab25fd4dbe969936eaca343247a788d0a6df55fc46088d71fd20944463933b0cb2026445e96b1293a2364a9d88c4ac434e1cc1091d9119258848298f4f118e234446b9637097a439cb4b81d104a240bab10c8d7270e58849b788cf27d61dec43a8edf24e222f4a2f84ef2ca2190a9b7d38726de) (q (ReplayFast.packedGroup 6 0x52c646095a3114e4dc4a5896d91cb152c6b6c91fb102139663c088c128ba568c45393712bde22a489a91fb0efe1dc49c5881729fe396446b93ef11823cf4840809f230e401420997c7268a3d34a58945f2486354c76e86d11c5e3bdc46e9197304239c4bf290a8a40b4fbc46095a31e5e230c20993712a7e22f48fd91bd0f8a481427588a927163cf47a6910928164d14bd886432d9a1914abf8ed3118e3b74a1a97e4a20723441c39102af43568c6915757aeae5e82b70d3ef118e07e413896e0a9e73accb1755dba0a65ac48695541aa82576cafb4f2fa8724fbc46b88d9096a3cbca7988c51d6609e493581f103d644fca3687bb0f6658bc83695852d3a04a482c91390d7e475434b91292d1e231c05881b508de236c7ef8da11fad41669f7937120b23a3c78f88c6a8db50e49f78eb311ae12d44539371110a47c474795851eb6231cb4e946ca4d750e49f788d929e6231413c88d7096a4c0aa79d43927de3cbc46b88d9096a53cc46897e70eee49ac9818277118e55ac81894071e862052935d3ef0eee07bcb5a975b24d553cea1c93ef29e63cbc46b88d9096a104c9da9727114e4dc4442981121964c149815727a8724fbc46b8413096a1eec3df88cf260655fc13b88c72e4e1a34ab5981123dd4ed69f788d708263cbc46c81ef0c964ed43df88cf21ba22bc36386bf23df47bc99850dda7de236446b84131e5e07bc32593b50f76189ca7984b526e2220c8f89811219648ec46397270efe20243b8868d0e1a437494553b5a7de53cc46b84b51152229c3669371110a604486597269e5f4fbc46b88d9096a4744a1986010c2618443048f2f117a2c344628b6f236a53cc9da88d10826575c03093452736233c154803528ba5e547a097852ade53ac8cb8af52502229c9b888853022432cb7995b0a503364c56d97212eb22d545b39087239a4a1493d8b01251e2d8c948928124d249fc46b939b119e359c6658d0729e6500c69187c50f7628c4a8f97d329be3e8c7988fb724b63eec9758fcb23fa4a9c6998f90aadf4fbc46b8f2f118a53cc30984b51d8e55bc31a888f29864f6c3dd937123e21a8cc0890cb1faa4ccc4638e571c4e3a8caec934b265a2024b598e331cde21d29dac6130c024ed49f787772fce235c46c8f2f118a53cc3dd92712d3a04e440a93b927de49c4b4e8f2f0c0212d491793c710e548be46286351daa530c91793710d5643a2938d3ef0c26180425a93b924e25ec491d92d6a4e318049e38872a60b55fcb934efda7de04dc02c81f11df9364ea1c8bd0a7df50e4464573da0d243e26bfd069070e51b6a3690d8a873235ca1c8d7eaeef1f1c40297772e79602eaad980b27de230270ac15902c22304a48d5bf11795b2e9409268a50f3ea4bac8b67210e4a1c5b88b63236a4a3c56696caaea35d44a4852b78f764e1444092b6a5cf37d446757c791a25f1c1bf92e6b04318e431888dcab47235cad188c130423df420996b511a13ade46397271d6e4362c10c8d72b46230446c84b130425a7470a88c3085647ec6c9938b260a234471b927111794c1698298212d3a568c46088d711b212c470a88c3085647ec6ab88c91bc6231413c9475119e3e74812843f1b264e2c79e8d912d064d04a42881729a65b04a438f231cc238749eb4de3ab46230446b93051aae23246f18e15118610acc10969d11b212c48fd8d93271654fc45e93411caa5214a2d4e559fce404c40b94251caa46cca2f4d91918623040a991871b224d126c9d5a311824c1446b88d909623854461842b23f6355c4648de330425a747a395031fb242049698169117a3ab4b4c8d932bd61ddc4689475119e5b0483a94f7118941d6ad188c111ae236425888c3085647ec6ab88c930425a747598279087e534cb178ef31e4641d2a7bd69d23f657ac4618169117a43e446487710efe53dcb178ef3102e22443fb8ea91166478cc088289038e192c8d9943d1d7e475c86e54f7a1f257aca7b8dd10ee21dfc8d997fc9c2b568c46088d7260a236425898212d3a3854be68f4726ae37b445e97eb2b1651d44678363006a44b4b1688a528d23c34a2188150f021ddcbf988d1071a01841549210a8874c14ad188c12f9a608446b88d90962355c4648de31c2a562cb1688a52d3a5faca348eb328861ecc4518ded117a51d44678e09006a4ea47b68f471002501c813922b0fe21fbc79e887310ea3b7c9ed8dc311a25d6c9e39489256621943509257234d370e45e88c10552370c90393312d0a42eab16cded117a4c14c10969d28ea233c01a836327523db47a388d71aae232446c84b12c5a205c40888d1280e409cba88f5128920f9c70e8d58ab173db492091f12be658bcac557ebaf9a3854ad188c111ae2364258842b23f61ab47b688d7260a355c4648de330425a74a3a88cf23de23443bb97eb2c5a205470096712c5e1fc43f7928aaf9b3854ad188c111ae355c46488d909625f344688de7085647eca2d98212d3a5aac982868d22ea51d4a2e88ce9bcf385446b88d90962379c83491f122de11bcaee88c69bcf385446b93051aae232446c98212d3a379c9a08e31265e5214aee90a30d1a5a6c40b881111423ce47978e771c765522997d5a31182235c9828d571192236425898212d3a231c23782772e524cbc85b94752d2222f44678e09281d5f3670a95a31182235c9828d571192) (ReplayFast.packedGroup 6 0x3fb48c38f1103f65204ab28dd911a2438478588d92b5a6002abbd5772cf644fcb5288c11efa487445e8efb24aa2314b94941f2fba3f944688ec322e221cc43d8e791daa3bdc7f6969f21e2373c95090cf21461bb476392e31ca53b1e89f8f7d243a22f4b94809921013b0e460921d117a3b0c7639423275a50cc30497671b9e56428b8d13f1182507c468840d080e4954462972922e250cc3048fed230e3c44ac151719efa21cc43d8e79227e2304a0f88d12d4a487445e9255118a5ca49aa90f11b9e4a8486790a30dda3f94bee917125ce394a867d0cf20dd43c6b5590f10dd64d22abbd13f11823df492a88c52e5255dc6c19605283e52044688fe921925ddc46c50cf9fd24322969d2d30dd65b3aa11cfe92191450eb6986e52285597eabf96cf25a6094c8375255a4aa44fcb5288c11efa597c468921d117a508c2039729013252ecaba90cf1e6e4d546f88fe50cb2486481c88cf0aee15cc2bd82a91fe6582ca2390352afe2364bec93369fe74bfc6f9878110e5495689f96a511823df490e88bd24aa4d5432c8ff325c6596caac86d50af658227f9d13f2d4a3df492a9729243a22f486780992101495689f88c12e5252eab2fd13f11825ca4a5d8deead4b23644639729227e23047a790cb11a15ef6b5587c52c155ca69b88f738f8a582a6b8cd711ee536ae1c695c6aeeb4a7c84953ef9f22456c953564f9f224742a1cd4392c9d489691293ee9d7b3af49f7555baab64fba7a6cf4d27dd3d6e7ad93eead2f50e4b4b4d939b265dd2bd0d7a11b55408681093eeaa2f545c9f756bba8725aea77ccef927dd38d671a93eea60750e498155d7abae4fbab5cd6b927dd508ea1193eea7434e849f7515b9b26456aa6ed4dd27dd4f8e6c993e2afeb364cbfa4f9da8723e7280ed43920395f06a1c97c0aeab364cbaa55adab5a4fbaa9dd4392a753f2e6c98fcaa13b364c84e4fb19b263ec2ba2cd932e89411e82393ee9d1f3a3c9f7568fad1e4fba90ad43924295b4eb6993eeac87590c9f74f439e864fbaa46d48d27dd3e46bd08f90a127364c84950cba1964fba868d0d127dd4316a1c90c4ae8309cc9f7556d84f64fbabecc27727dd4c5e0f593ee9f4704dc9f7527b82524fba81fc13927dd5da613893ee9c1709d49f74dc784fa4fbab1ac27927dd5dde25a93eea60350e4980526583de4fba97fd43925fd5d868d18f259b26302c6108c07183a30e48488f991e4a2b6c94392a91f0a4a7caa39761212630f49379264a687230c9778f60a1d72244b045651a8724fbcb288139218a23628b8c7c92c1159469f794392ca223040f796bb11b15946b2891711e9e23428b8c8d927de11bc25a91712c155946a1c93ef2ca21e043e3895710121ecc467803d11b209dcb5d846f096a1ddc4689171034206a487593432eee5d4415382a52c6a22f4adf95a323da57346e38e0b1de242c46ed9769207d45c69b890c8aca350e4b28969d218a2362b28d65127de2044bf388d12c164dc486588d8aca34fbc3dd88d904ee11bc25a90d110e659448b893711b6e41a440a8fb91fae4014ad15055a7de235c25a9054ab47568c4575609ab4622a2797d5a31161582ead188a69d5b3ab4b05577790125dda6f9ce971be55ed671b97b4a1a7434c460553faa7e230a9e9c77727a5406680c88c2a1cf439c79756b1ad622302867d0cf2c11466674b9198a56f5a6495b51f5af4247d2942cd93250a49ea84dcd93213649ea844cd93211249ea7cccd931f3249ea7cdcf9b1f453e2e7c58fa2ad97364cb654f859b263e12bb8cd932ee13d266c98f48ad8f4dc49779080a1cf50e4873531591a24c54b639316afdb2304a0f97eca3ab4fbc46b968f23aa4cc28e7d1cf27dd40663049018a5df568c9778f2f11814bbe46c860927de5aac97797d92ada5d04b9488d7096a414c44295a326e2215c46897bd2d4a3bccb2f92551fe6452c34a96312726360ca558fe91afe4292b52d3ef2f7a5d04b9492ef20a6235c44195a31d665144462868d2ad65a948c492c720464954c05934b27265e62bded3ef11ae12d4ba093712ada215c46897bd10a25ca497788832d561f1c9d18e891d665144462868d2c1255ac95997c31e8e5bfc45e980301c21efc84a88cf2be63cf433582a929564b7c9ac8fe91aea429485a97beafb33db4bec53a38f6658bc83697d8aadb4bbc82988832b463cdc9d693552ada21cc9d193eb1012227c46795632ee60694bbb574191ae4bbc82988832b463df479b93ad26aa55b4a0f8f1110e64e8c45e88d1113e558c20397412ee7568cbb987bf100a20249a088cf1e8e4662b94d3ef25de414c9b886091d1e432c7be88d1283e3cda977d3ef2b464dc4463860911b23a3c8658f7d11a2507c7978f36ad4b568c44788a89fe72144b55914b1fe65a949779630a58f4b1cb94860927de35cc9ce88d92da65c7a963d2c727dd5976a9f88c2a2cf568c8b388812cb94cae0b9932aad67055c0fd943aaa43192ca2f94bb2a4142aead190aaa18750e49f795a31e5e4dc4a9f88bd21a2485413c88c528be189c86188a9101242ae91d90ab10e5430ea1c93ef2d3a430c90a95a31e5e434413c88c5118e4dc4a9f88bd28be189cb599173113e50bc823880323e550bead1923b285e21ca8f9d3ef04f223148fd91f31032233c3bb877111a250f48d994ff26595b660ac94330c85)))) (q (q (ReplayFast.packedGroup 6 0x1f1c6d588d92eee3cdc7a788d11efa42c486893032b7e38548a281a92c525bd46e6979aa413452c6f894851e6e3df48298f4f11a2235c46c977724123fdcb2f964325fd37c68a5905311ae2364bbb8df12f92404401e80330346571cb5888bca02337c4be490112a0a52ec3215505a4a2235a6f8d11d11ae022c6f892511e6e215442894bb29a654126f8d11d22963d3c46888d711b25ddcae390c91be2420423588bd24be3c44aed57c9a23a36ac46c88d72eee3cdc7a788d11efa42c48a590531de23c2cbe495c7297637c445e8e972b7e576c97d969d2da64b4ca9d55c7a4a2235abe4c8d724a236acbe4911d1e6e21547be914b20a63d3c46888d711b25ddca5d95c71fee4bec83292d31b8a3d1ca5791432d3a54ea6e2c8d911ae5ddc79b8f4f11a23df48588dab1de23dcc6e2904b2d3a589c4674dab9e6e3d3c46888d911ae5ddc21b8daaaf93235c7b98e97117a026479b866b11b25ddc80e8f4f11a23df4858885522963bc47858dc52d3a412c46794752f921dec9f5924123e23d9c7c18ef31e5e4d2c34f902aa097236446b97771e6e3d3c4688f7d216221544288f732096038495c88c5200e4944a904f3791ae3cdc92888d71e6e10d47a788d1256a233c8a59053243a22f41548f73006a0264b60887311b25ddc3e39509290a2014ba880e120c2590c7028dcd1e7a466496f81571aea3bd4ab290711de13cde7a788d1256a233c8a59053243a22f415488d71ee600d404c88730f022364bbb94bb21923cdc235846d1e7a3d5496f815702e63bd47a28d7d1aea45f407087c72239452e7a788d111b2231c865914b10f6235c463965127d6233cba78eb3118a3b2446c846f2fb25ddc9b884352b464014ae6955d22463a7421082010c1a50028a5c8d7118e59449f588cf2e9e3acc4628ec911b211bcbbb8f7d22964bf4447968fa6e2568a9f5c8d911ae5ddcbec90d11e9e23443df93eb2c4e3df482a574fae9e231c7a788d12ff3236446b925121955d3e46b8f4f11a25b0446388d92eee58bc782974f1efa44fc499840d2ff25a3c9b89002aff3236446b88c708de5f64bbb88c52ff207e4b70966b222a4d546ed92f308923f5ab47cf7d10f63d3c46888d7081a44fc463965111b211bcbec97771d92568c802955d22460804306968f2b664d52ba7d62f1e0a1f1c46b8f4f11a25b0446c9777118e5f6486896512e9e41a41bf97f91de23b2476c9566a8034d54979968e9db33d3c46888d71ee63a5c45e94af006a0aa48cc80e12cb637348308ed8ae9f415446c53e1a7c25d3ab46d68d280223127aad1992102233c3df911caedb5db47aa501d91ae3dcc46c901d118e5ddc7ad88c52d7255fc81f90d3117a0264b8a88cf208e3be446097011fe25104876955928662144aca971c9df3235c86988bd1df25244928953ea1a7524446b88d9203a231cbbb8f5b118a40fc823960b2c1221cc43a8ecd111e3b7c86994392939524646b8f7311b2407446397771eb6231481f96b90f8e1efc8239491119e2304a1c88731fde189ca4488d1070e43941858d809d933b2c7648ec5296552463e287bf119e1ecc406903f2e2a52427ecc437013e3f62931c8bd0f7e58bc9318fab203550ee04c81692875406e78292a32ee24a647e5929d20362e645ab93f1224d4a66aa39299181a5d5cae9511dad56582ab20d3f12c155da6bb481f92c8244741bf950a9e675f9cbd1549b9f4649ec616949b2a363ccc82593211de155ae3088ded2ad5375697e8dd520ad5c966659725199a591c79091f523a15e8e71b94932715597e8e7965eaeeb4aa4bba50ff82b237c484090ff11795ac6467877b1182487427796b121a657bc74b97a31efa4b548a7873d0e5a5502b14c8bd1de258a46b85775aeea5d8a7b9c7c51ee64a6c463925524a23a3c46c4f7391864bbc7b9529ba536233c3e48fc311864bbcb054fc39f865d1492a908927aa38d48f89639117a37c494d88cf09ea4f54ba294bb0c854f568448fc32536233c3e497451182597445e93d511a24e849024fc3a5de4222a9dd53b2945593e68392a72c9d4a6e94d88bd1f8646f4bbb88d8a37b46f494d88bd21ee5d1492a96a511825bdca3f9638ad4b1f148de929b117a43dcba2905323f613acb52857d2f7a2344b6c94b09f87230c97786111f854a6e94d8df311825ca4461974529765d1492a8ed51bde5b8c79e91029dab4954b94908930221f14b0497451daa23048de91c5284a205c408877f22ce3a9c325885510a23b748038ef7118a373c72e5167ae8a5ca46f84ea791824d543e296091d4e190c8b384e51de61fc4ae84df3ae525d14a9f4ed5a0d2415a94dd77711b15ca69779088a8ff3fdc46856e391825b8c79b4fc582d23f12ba2d37121131f14b055091a1224a1c8448fa916064a3c5b192912d9649fcba2947ead4b43dcb525755a1223e2c94390891f522b345718b03251e2d8c94896cb24fe3cc4baa978128ff364c953976f28fd5a9671b92f6ae3755fcbec971aa4ab495446192ef1ee5495692a957f2d723df489f88c12d4a4954abf972910e61e0443d92ff243a22f494d92b50f8a234446796092c16101c1548ed51be65a82b94d77711b1495692a977711b1495689f9255118a5ca4abb8e4726a63e0ca4097bd2d9d4d4e834913f2d4a23047be921d117a4954462972926a63cdc32c94330c12) (ReplayFast.packedGroup 6 0x3dcc8689303293a3acca1d88c728d64cacb5a8c45172e3d3c5868adb1462549c7cd8fa92eb254d47988fa12d1a2c0c9478b6916e2421c7c28b5716c64a447a4954711824bfc89f93171dbe57bc877945716be4a8c94e8fcb2fa230f48ff88d1239a426c93f94751832233c6838ccb10e233fc87c87bb256e205c9f095332a6254b4a9792992f0249cc95392a9253e424c78c8c39252e4a4c6678f0b1de25434225974d24de526c93e91cb2e493c2e4688f4f1182235c46c977721bd43e6a4e943b118e236446b977721a23acca35932b2d6a23447a788c121be527446c88d72eee4344a1d88c71d6651ac99590f927c23c2c77853e191ae4f84a694f0b91ae2364bbb90d1293a3acca1d88c728d64cac78594932bb157be3c088d1203a51d446788d71f4649ec7a788c111b25ddc21a816b1ca20a9ca6995ef01a2034c830938b1e7a5f1c9a293471de235846cf91a8a1f3521487c4edf91b2235cbbb901d1ee643449818eb328d64cacb5a8c4511a23d3c5868a312a4e3e6c7d497592a6a3cc47d0968d16064a3c5b48b71210e3e145ab8b6325223d24aa39475119e230498b913f25fe341c6658873102221d440a87bb2c5e3b7c8e88fb92f1e3c1469990b11f223bc422594dd26b63874a4d976d27ae30ec5628f0f23fe5e0484e56b5a03a5ad44ad8e9f2f454cae80e88d911ae5ddc8689475119e3d3c46088bd28ba026499596b311a25ad44ad91352772214c40a87bb29b63ee4730546ba03a51d44678f4f1182235c7848da31b4a10dcb6088d12d6a256c74f8f3321b23f1445e543ba93a40747a788c111ae2364bbb913f21a207e4a1d88bd28d64454a3a96ab119e3f64b609512a22b23648349054ad573d3c46088d703f250ec45e88d908de5ddc86890f92d56445407b905d29b15aae46c88d72eee40748688f4f118207e4a1d88bd21f25aac2379303262e44fc97f8fa3290a4d8c89a88111e5e09bc468900503925da2b55cf4f1182235c0fc943b117a23642379777227e4c0c86893712d5647c4812916b21f2071ca9b546b9e9e230446b949d03f250ec45e88d908de5ddc89f90d121d6517c36a95a32c125aac8f8946aa93b235c46c977721a23d3c46088c5293a3b147608f0f256a3b349e38ed12c16568c46886430c961efc80286330c5a233ca2e84e92d96231c23797f91d3a21d2b65d49d1d823b1495a93c711a2235c7a788c1118a3b34b0587bf119e51743dd88d92eee43ac89f90d1241a55ac5ab96cb172e5cf482a56cb95b623148da88d711b25ddc7b9949d256a3b443258ecd2b461b4450d8a3125fe43ac80e960b0f765f4c79897811e9e23048e88ec11d8a34cc7c88d070f7e233c7878c1919962dbc58697212eb23e2c566968d16064a3c5b4908724ea515c5b292912d964f1c46896c12f1e4734942927f16be4a8cbb892eb1f9637acbb79273188a4c0c98b8fa324f65d5479291a3985e30b417691a2a56b2314a4e91d11e9e2c3456d91b52e425d648e68b6f11b2235cbbb8f7321a2230451896b510e64ad4a2588d1119e3064a2e96c10c2e4adc6a9945f29be4f943168f9b24ea2b34a2b8ae316064a3c5b48b65210e4a4494296cb24fe5fe44638b972ad63d245ab8b5f25464bac7e58d912c164c4440284cb09924e2a6c8c8d9203a235c7a788c111a2517495b96c12f1e3c3cbbb913f21a2341c66593711a663e446f581531b223cf4aea50eb8f6643aabfcc7712ff2201487c944d28aa58baa4ecf4f15b6231446088d711b25ddc89f8d07293a3b2ca0191232b4658249b896ab30221ecc3df87bb2cba233c45e945f0c6618b491d877711a25b04a6f93f110f648a47748af523a24fcc9538d331f214fc680e8f4f11822314a4e8ecb11b2235c7b991232b465aac9b8965d117a517c91d8777188a2dbc5868adb236a5c84bac93f116ce421cb0487b30f765f4c7c58acd15c62c0c9478b6325225b2c51887bf119e2344b6094df24ea515c5af92a32ee2551c9758fcb2fa230f48ff8f312f02200465e8d0719963b8c69990cb185e231c5cb909d1f224742891c8c5293a3b2ca018f4f1182235c89f8adb1a0e4014448902b23a21dec3bb88cf11a25174a2f86330c5a1b4436686c71436448c43d8ee31dca3b8457a8d331f224a9c9f997f926754fce7a78b0d118a46d4b90975911ae3dcc5188f9b159a2b8c581928f16d247345b79087250a230493a945716ca4a44b65927f203a1dec467877711a25b043bf8771199623643e387bb100a2004be9978f1e625e049f9927325522d849949262a2473b2c46c88d72eee48a48918ee708de4cea9f9c8d71ee61dec467877711a25b043c08f4f11820264a1d803505524fcc070905f06fe35dca76549d91b2235cbbb8f73203a43447a788c1293a401c45e965b013250ecaef96c72c16568c3e387bf200a223c07088cf29d235dca2e932b2a7e234421b97e72d6a256c9dc881529b65fea7a7c8d71ee62364bbb8f4f11a2452c79b8f7d10a221548588dab1be21f1c3d987bf290a233c82994a321a256fc8a288bd006a038495c88c52966401c447968f2a41528e8298f3710aa214446c957f2c6a2314a59949d2946223c45e94c92b45414e6f887bf119e3cdc42a88512296414c46c8df524124dc470a9635118a568c447935c9c2b235c6f887bf119e3dcc6fa92092c2a00f48a594850f66)) (q (ReplayFast.packedGroup 6 0x4d8446293012bba4064998961b118253cc815877b0eee233c46880352f294d8675993611e9f58bcb05502ba056568a91ed23d25df4bbc7a755d7abae47547a752ffa5fe3c929a1d5d726854896aeb92251e9d364e97f8d92abbb575caee57f5a5fe5fd2923d2471e9d5496aeb9524af2b5e547a7561babae586a91ed5d724794c063468f4ea9e7184c7a75331abae4cc27b6cf6d1e9d37b66f68f4ea1cf4bfc5af57eda5fe2d8a932d2ff16cd3d863048f4eaca33d3c97788d72ca2231c9b0960b2c5e3d3c7b092652fda104c87388c729e64c04b4e8eb32482514446290212919439eb2888d6a9e7235cbbb88d8a6c33d3caeb8f6d26c13d8646088d72ca2231caeb8f4f25de40647b088c51eda53ccb055019abae4062bf6cf4f11a25fb47a788d121ce556c71b8ded2fce4bda873cf4f24ca5a7487388d6aab7235c46897e7117a056c93287772ab63a7cb2888c7117a00cc468971323023df479e9651118e2364bbb93032bae3d3cb1a88c52d365c6c43c4f3d9e9e234479e8f471b0641b496e8ebd2b1a4c0c46c93151d76473ab89cf4f2e26425483652ffabae2d527a7c8c32baf575c4688f4f1182236446b977725fe49947ce88c521d6594446397c12afe48540ac901d2fce44d43bb93d30f76521440a8eb71eea43fc9b884372b46545c7dc900528ce4bd445e918101323df424197b5263221f2aebcf4f1182236446b977725fe49947ce88c521d6594446392150826575c7a688bd1e7a57da97fcf4f161a2304683901d1996235c7b98a3111b25ddc56d92ff1b8e5f64b1a956d118e2e5c4628b6f2a6a46d47c59721159a5d6457191cd16063e649478b69210e3e1493f911d0f7e1eec4678c192d82537cbc78f3124ea5e04a2b8b6525223d24ac788d1188a517477e956b16ae2d7c951929d1f9634cc9f18cfd094247448648f91086a37ac848976f185e30b493982ed2ec14f8e46c92ff2fb2231c88e901d0f7e233c46b8f731e9e2304ac788d128ba34cc60c9635118a55ac5ab8b9716de2c348da8adb14621eecb6094df24ea515c5af92a3253a3f2c66595351e625e046e3978f2e425d647c58acd15c62c0c9478b69210e3e145b292911e92551c77e91cd1f3249fc60693e31a0e4a9c7c891d0ab1f236497f97d9118e4474a4287c72c6a231446b8f730eee563c7a38099117a519cb4e8fef1fa221caac7c8d71e9e23047b9901d223a1ecc97f957f11b25f643dd958f2c6a2314bf38777102a3adc7288b572d825e3ca6f87bf16de2e5c5868d07199628c4bad8d332a624da49f791d0ab1f1ddcac7911cad8344743df88cf11ae027cb6088d10eee47ecac7d58f1bc947ee80e88d7223a1efc46796c111a21ddc46c97771e9e230421b91fb013e36946d192ff2fb2231ca4287bb0f6658d4462957f102a3adc7e29081117a50cc79994671d6a3ab288ec8d925fe58d446297d9118e3d3c460901d11ae3dccbbb911d24a2582cb04965d112222f4b208f09013e4834aba95873022234489a95f92d3a3d0c1ac95ceb0232364bec957f1e9e230446b9777082660448375641a03a3d3c460911d11ae3dcc46c92ff2c6a2314928965d117a5824447977723f6582cb208b6f2fb22e5c4638b0d199628c4a8188d12512104cb4c92b721863eb46ea92fd28ea4e3c2518cbb22b6593aa81d01d1e9e230488e88d711b24bfcb1a88c524a2597445e96091122582cbbb91352a063a1c861528991b24bfcbec8b971e9e230446b8f73161a28c4b1a88c5236a2b6cb9088c72a6a3e2c5668ae316064a3c80e964116c64a247a48b6f29be49d4a2b8b5f25464a747e58c0d2f1e5d645b490871f0a551c88e92512cba47347cc927f19965ddc4688fb1082645f46be8f8f25fa47dcbba964eaa07407446c960b11ae49447a788c11ee65ddc89a87772d3a430c4398f472a065d6c42795889f63236497f88d724a25ddc4688fb12192593e46c84a119fa34ccb274fb191b24bfcbec8b972c6a2dbc80e96411e9e2c3446291b511822b6c46b8f731462537c93a945716be4a8c94e8fcb118e54d479897812f1e5c84bac8f8b159a2b8c581928f16d2421c7c28b6325123d24608911d24a2597445e9609111e47347cc927f19963ec48fe861709de190a97fcadb1e9e2c34460901d1a0e332c46b8f7314622364bbb92ff260649ec7d1913f262e5274a938f9b1f525d648e6943b118e2e5ca9a8f311f425a34581928f16d2426c8689069270a5f9c8fd916f1a66234462297d5086e10d4b0a846b08da4a1c5b1978f21de54047c29457251249fc5af8f4923e22dc4951929d1f963c1492693e1200a5364a6e81fb1dea063ca8d97551f224742782c8d711b211b47598d07203a332c3df962f119e306478294d903f65e828f8d0d12fce234446c88d72eee3d3c460913f23e247eca4e92512b461efc36a88cf28be5172868d43b118e527475988d911ae5ddc80e90d1258a51ac86c932b2d6a43aca2f94930c4e1b5436986cf2716582485590131fce52144008efea1b344743d987bb21b15ad646c88d72eee4344a4e8eb32876231ca358f4f11824cacb5a88d121be235c46c97772fa221ec97f90d11e9e230489f9303262e5274759943b118e51ac99596b515b62e5c76f95ef21f24cac46c88d72eee407486887bb256e205c9f094db2a5a53640fd8e60afa3236446b9777203a) (q (ReplayFast.packedGroup 3 0x568cb1786c72dbd4d8646092ef26c23acc46c88d71e9e3db49125361a5de4d8498088d92fb2341c8e8965115b6513c4628b6f236a5c848cd8b0124ca421c7c288d71ee65ddc23796b9218a5aec51893171c16332cb4e8fa3227e568cb05889123da1efc3dd97d3119e30647c59247159a2b8c6fb8afd2fda4a447a495471a664bf482a8f911b6e41a4bc78fb929be205479887772f02234462292731f6a439c951929d1f96303491e9343161a5fd497f91a31b2548f6977923d11b23d1c6f697952892071caeb5331a5de4cc298bd361262e5d049814e0ba6c2382c93d9696a60348f45cc5361918e48f6977923d117a) (ReplayFast.packedGroup 0 0x26c24bbc7b093312a4a3db4b28864b2c16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x15202010200000000110102000000000000010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x15202010200000000110102000000000000010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x15202010200000000110102000000000000010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 169, 176, 184, 188, 225, 232, 241, 249, 252, 254, 256] 0x15202010200000000110102000000000000010000000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 127 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
