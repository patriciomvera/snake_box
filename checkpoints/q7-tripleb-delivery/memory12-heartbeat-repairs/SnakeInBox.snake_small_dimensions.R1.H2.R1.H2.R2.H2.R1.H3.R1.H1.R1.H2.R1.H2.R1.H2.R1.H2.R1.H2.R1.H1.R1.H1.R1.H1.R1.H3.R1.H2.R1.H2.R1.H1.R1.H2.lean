import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xe5dc4250)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x147e88288)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x13683c)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x19224444809) (leaf 0x184f022aa)) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x130830)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x14b866)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x132e5e27c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13e2744d893) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x12c828)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15369f28e)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x124e42274)) (leaf 0x1181c7)) (.fork (leaf 0x13a2644a893) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x133836)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x16ced229c)) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13d673282)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1be2844f88f) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 15 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 43 3 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 37 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 33 3 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 40 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x12a824)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x14ce9228a)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x138840)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x2bb)) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x106605262)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1656c3298)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xde17c27847) (leaf 0x137e684ce)) (leaf 0x1b235c6a899)) (.fork (leaf 0x17a2844e895) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xfadee25c)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x15a6ad558)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x12a64d498)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x110e1a268)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1776e72a2)) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x14267d284)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227c4c821) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(start h 5 (by decide))⟩,(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 24 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 21 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 48 5 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(prev h 34 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 27 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xe7dc838e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x149e8c516)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x118e2a452)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1578fe)) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1035ff3fc)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x161ebc576)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x134e624c2)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x17627c4d81b) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x12d8aa)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1576a7290)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x13b846)) (leaf 0x1d234464889)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10de14426)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x172ede2a0)) (leaf 0xde1ac33863))) (.fork (.fork (.fork (leaf 0xaa14c22815) (leaf 0x13f6774ec)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 15 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 29 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 62 1 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(prev h 23 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 50 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 37 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 40 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xeedd63aa)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x14f69752c)) (leaf 0x1fa3d46a875))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1398c2)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1a224446889) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10960b264)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x168eca29a)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13ae6e280)) (leaf 0x1f23646a899)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x124898))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x12f82e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x15d6b3294)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x13d84a)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1b22644b889) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x113e2026a)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x102181) (leaf 0x17def42a6)) (leaf 0x17a2d4568a5))) (.fork (.fork (.fork (leaf 0xc21742d855) (leaf 0x145683286)) (leaf 0x1f23a473869)) (.fork (leaf 0x340380600a113826048020) (leaf 0xe2dbe37a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 17 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [126, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 22 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 49 4 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 28 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(bitC h 63 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xe6dc638a)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x148e8a512)) (leaf 0x10d1ef))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11762744c)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1568fc)) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1025fd3f8)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x160eba572)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x133e604be)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1762744d893) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xf4de2258)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1488e0)) (leaf 0x1ee3cc6b877))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x126645274)) (leaf 0x1d232463889)) (.fork (leaf 0x1aa2744a893) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10ce12422)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1ea1d42a835) (leaf 0x16fed829e)) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e6754e8)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1be2fc4f89b) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 15 5 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 43 5 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 29 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 23 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 50 4 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 37 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 19 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 33 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 26 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [42, 26, 122] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 40 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xed5d33a4)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14685c)) (leaf 0x1f23d4798d5))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x11ee36270)) (leaf 0x1c632c61883)) (.fork (leaf 0x12223c46889) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x107607262)) (leaf 0x1e62cc49833)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14d86a)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1408d0)) (leaf 0x1b235c64859)) (.fork (leaf 0x17a2844e81d) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xfbdf03de)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x15b6af55c)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12c651278)) (leaf 0x1c234466891)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x111e1c268)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x17a6ed2a4)) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x143856)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744c821) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 17 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 31 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 24 7 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(prev h 21 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 35 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 27 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0xe9dcc252)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14be9028a)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11ae2e26e)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x2b3)) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1318b2)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x14c8e8)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x136e664ca)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x17a2744d895) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xf8dea25a)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1596ab292)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12964b276)) (leaf 0x1da374668c5)) (.fork (leaf 0x10e195) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1348b8)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x151872)) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14167b284)) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14227c4e891) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(inc h 16 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(start h 1 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 38 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 20 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 48 3 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 41 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xf0dda256)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x14785e)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x122e3e272)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x12e25449883) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x10a60d264)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x14e86c)) (leaf 0xde1ac1782b))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0x13be70280)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xff5f725e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x15e6b5294)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x130e5a27a)) (leaf 0x1e635c698c3)) (.fork (leaf 0x1722844c889) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x114e2226a)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1816fb2a8)) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x146685286)) (leaf 0x1101e9)) (.fork (leaf 0x1c629451883) (leaf 0xe3dc037e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 18 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 32 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 25 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 22 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 36 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 28 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xe65c5388)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x148689510)) (leaf 0x1de39c5786f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x116e2626c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x19226444809) (leaf 0x185703604)) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x101dfc260)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1606b9296)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x13365f4bc)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x17627c4e89b) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0xf3de0258)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1546a128e)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x125643484)) (leaf 0x1a232463889)) (.fork (leaf 0x1aa2644a893) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x10c611266)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14f8ee)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13de744e6)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x17e27c4d897) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 15 4 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 23 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 50 3 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 37 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 19 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 33 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 26 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 40 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xecdd2254)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11de34270)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x2bf)) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x106e06262)) (leaf 0x1e62ec59833)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x165ec4298)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1386694d0)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1422744681d) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0xfb5ef3dc)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x15aeae55a)) (leaf 0x2023c460881))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x13c8c8)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ae27c4b893) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x11161b268)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x152874)) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0x108159) (leaf 0x142e7e284)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 17 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 31 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(start h 7 (by decide))⟩,(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 24 6 (by decide))⟩,(up h 89 [93, 121, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 38 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 21 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 48 6 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 27 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(bitC h 43 0 3 (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1298a2)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1458da)) (leaf 0x1f63cc718d3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1378be)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x18c7112ae)) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x103e003fe)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1626bd578)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13666527e)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x11719b) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xf7de825a)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x149862)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x128649276)) (leaf 0x1a23346584d)) (.fork (leaf 0x1aa2744a815) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10e615428)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x173ee02a0)) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1428d4)) (leaf 0x1e639c718a3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 62 7 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 23 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 50 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 38 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 20 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 34 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x12b8a6)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd219431825) (leaf 0x15069928c)) (leaf 0x10f1f5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x121e3c272)) (leaf 0x1aa33462845)) (.fork (leaf 0x1a228448889) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x109e0c264)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1696cb29a)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x13b66f280)) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xfedf625e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x15deb4294)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x12fe5827a)) (leaf 0x1ae35469853)) (.fork (leaf 0x1722644a889) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11462126a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x154878)) (leaf 0x1de39c578a7))) (.fork (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x145e84286)) (leaf 0x1d239c54869)) (.fork (leaf 0x14e29451883) (leaf 0xe35bf37c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 45 6 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 32 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 25 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 39 6 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 22 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 28 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xe75c738c)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x14968b514)) (leaf 0x1ee3d4798b3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11862926c)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x188f0a2ac)) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x102dfe3fa)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1616bb574)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0x1346614c0)) (leaf 0x1b235c698c7)) (.fork (leaf 0x17627c4d893) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xf5de4258)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1566a5290)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x126e46274)) (leaf 0x1d232462889)) (.fork (leaf 0x16a2744c895) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10d613424)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x150870)) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13ee764ea)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 15 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 29 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 50 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(prev h 37 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 19 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 33 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 40 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xeddd43a6)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14ee9628c)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11fe38270)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x16224447889) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1328b4)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1686c929a)) (leaf 0xba16c0e81b))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13a66d280)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ba2744a81d) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xfc5f13e0)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14a8e4)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x12d653278)) (leaf 0x1a233448851)) (.fork (leaf 0x13225c4a889) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1358ba)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x20220438841) (leaf 0x153876)) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x144e82286)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844e891) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 17 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 31 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 39 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(prev h 21 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 35 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0xeadce252)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xce19431823) (leaf 0x14c69128a)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11be3026e)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x2b7)) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x105e04262)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x164ec2298)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xde14427847) (leaf 0x1376674cc)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x12e82c)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x159eac556)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x129e4c496)) (leaf 0x1da3344684d)) (.fork (leaf 0x16e27c4c897) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x110619268)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x176ee62a2)) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x141e7c284)) (leaf 0x1de39c63867)) (.fork (leaf 0x1c22844f89d) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 16 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 30 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(start h 3 (by decide))⟩,(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 24 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 48 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 34 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 27 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xf1ddc256)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x15269d28e)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13a844)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1a625449883) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10ae0e264)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x16bed029c)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x141852)) (leaf 0x1c23746689d)) (.fork (leaf 0x14227c4d897) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xffdf83ee)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x15eeb6294)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x13e84c)) (leaf 0x1e635c69853)) (.fork (leaf 0x1b22e44c889) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x11562326a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x15587a)) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x144858)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62ac51883) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 25 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 22 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 28 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xe65c5250)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x148689288)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1368bc)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1857032aa)) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1308b0)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x14b8e6)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x13365f27c)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13e2744d88b) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x12c8a8)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x153ea028e)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x125643274)) (leaf 0x19231c62889)) (.fork (leaf 0x16a2644a893) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1338b6)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x14f86e)) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x13de74282)) (leaf 0x1ba3546685d)) (.fork (leaf 0x13e26c4b88f) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 15 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 37 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 33 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 40 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12a8a4)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd619431823) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1388c0)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x2bd)) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x106605408)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1656c3584)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13866927e)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ba2844e895) (leaf 0xd4da2342))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0xfb5ef25c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x15aeae292)) (leaf 0x2023e460881))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13c848)) (leaf 0x1c2344668c9)) (.fork (leaf 0x16e27c4b893) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x110e1a432)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1776e75cc)) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x14267d4f8)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c48821) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(start h 6 (by decide))⟩,(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 24 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 21 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 48 6 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 27 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x129822)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x14585a)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13783e)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x18bf102ae)) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x103e00260)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1626bd296)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x13f8ce)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xf75e725a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x157ea8290)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13b8c6)) (leaf 0x1d236464889)) (.fork (leaf 0x1aa2d44e895) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x10e615266)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1736df2a0)) (leaf 0xee1cc33863))) (.fork (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x142854)) (leaf 0x1e639c718c3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 62 6 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 23 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 50 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 20 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 26 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12b826)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xd219431845) (leaf 0x14fe9828c)) (leaf 0x3e83f07c0f51c83505a074))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12163b272)) (leaf 0x1aa334648c5)) (.fork (leaf 0x16228448889) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10960b414)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x168eca592)) (leaf 0xea1941a825))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x13ae6e4da)) (leaf 0x1b23544c859)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xfe5f525e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15d6b3564)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x12f65727a)) (leaf 0x1ae35469893)) (.fork (leaf 0x1422644a889) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x113e2043e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x17e6f52a6)) (leaf 0x17e2dc578a7))) (.fork (.fork (.fork (leaf 0xc21742d81d) (leaf 0x145683504)) (leaf 0x1d239c64869)) (.fork (leaf 0x10e1a1) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 45 5 (by decide))⟩,(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 32 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 25 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 49 4 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 28 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xe75c7250)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14968b288)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x117e2826c)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1887092ac)) (leaf 0x1f23dc6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x102dfe260)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1616bb296)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x13466127c)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1762744d88b) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xf55e3258)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x155ea4290)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x126645488)) (leaf 0x1b232462889)) (.fork (leaf 0x1aa2d44a893) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10d613266)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1706d929e)) (leaf 0xba16c2a853))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x13ee76282)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 15 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 29 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [107, 108, 123, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 23 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 50 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 37 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 19 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 47 3 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 33 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 26 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xeddd4254)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1468dc)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x11f637270)) (leaf 0x1c634c61883)) (.fork (leaf 0x14224447889) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10760740c)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14d8ea)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x139e6c280)) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2544681d) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0xfc5f125c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14a864)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x12ce52278)) (leaf 0x1e234466891)) (.fork (leaf 0x1ae27c4b817) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x111e1c436)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x17aeee2a4)) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x144681286)) (leaf 0x1e23a473869)) (.fork (leaf 0x1822844e891) (leaf 0x12789e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 17 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 31 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 24 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 39 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 21 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 35 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 27 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0xea5cd252)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14be9051e)) (leaf 0x1f63cc59873))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11b62f26e)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x2b5)) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x105603262)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1646c1580)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13766727e)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ba2744d895) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xf95eb25a)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x159eac292)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x129e4c276)) (leaf 0x1da3746684d)) (.fork (leaf 0x13e2644b893) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10fe18268)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1518f2)) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14167b4f4)) (leaf 0x1de39c718c7)) (.fork (leaf 0x1822844f89d) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 16 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 44 4 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 30 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(start h 2 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 24 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 51 4 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 20 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 34 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 41 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xf15db256)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1478de)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12363f272)) (leaf 0x1ce35c63847)) (.fork (leaf 0x16625449883) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10a60d418)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x14e8ec)) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0x13be704de)) (leaf 0x1c23746a89d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xff5f73ec)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x15e6b5568)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x13165b27a)) (leaf 0x1e635c69893)) (.fork (leaf 0x1b22844c889) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x114e22442)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x110a1f) (leaf 0x181efc2a8)) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x146685508)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c629c51883) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 32 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 25 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 39 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 22 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 28 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(conC h 7 (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xe6dc6250)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x148e8a288)) (leaf 0x3dc3f8780ef1d43986706e))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11762726c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15687c)) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1025fd260)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x160eba296)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x133e6027c)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13e2744d81b) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xf45e1258)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x148860)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x125e44274)) (leaf 0x1b232463889)) (.fork (leaf 0x16a2744a893) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x10ce12266)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x16f6d729e)) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x13e675282)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1be27c4d88f) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 15 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 43 5 (by decide))⟩,(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 29 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 23 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 37 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 19 4 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 33 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 26 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 40 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xed5d3254)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14d693524)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x11e635270)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x63e)) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x106e0640a)) (leaf 0x1e62cc51833)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x165ec4586)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x140850)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ba2f45089d) (leaf 0xd55a3344))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xfbdf025c)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x15b6af292)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x12be50278)) (leaf 0x1a233464851)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11161b434)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x1528f4)) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e899) (leaf 0xe0dba372))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 17 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(inc h 31 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(finish h)⟩,(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 24 6 (by decide))⟩,(up h 89 [81, 121, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 21 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 48 7 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 35 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 27 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xe95cb252)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14b68f28a)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11a62d26e)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x18ff1862e)) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x131832)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x14c868)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x136e6627e)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1422744d895) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xf85e925a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1498e2)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x128e4a276)) (leaf 0x1a23346284d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x134838)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x173ee05be)) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x140e7a284)) (leaf 0x1d239c718c7)) (.fork (leaf 0x14227c4e899) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 16 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 30 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 63 7 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 38 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 20 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 34 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 41 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xf05d9256)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x150e9a28c)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12263d272)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x109e0c416)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x1696cb594)) (leaf 0x7e0ec1782b))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x13b66f4dc)) (leaf 0x1101d9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xfedf63ea)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x15deb4566)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x13065927a)) (leaf 0x1e635469893)) (.fork (leaf 0x1b22644a889) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x114621440)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1548f8)) (leaf 0x1622bc568ab))) (.fork (.fork (.fork (leaf 0xfa1742d855) (leaf 0x145e84506)) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x16629451883) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 32 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 25 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 39 6 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 22 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 28 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 42 6 (by decide))⟩,(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xe7dc8250)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x149e8c288)) (leaf 0x1f63dc798d3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x118e2a26c)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x15787e)) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1035ff260)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x161ebc296)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x134e6227c)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x17627c4d88b) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x12d82a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x156ea6290)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x126e4648a)) (leaf 0x1b234464889)) (.fork (leaf 0x1aa2744c895) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10de14266)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1508f0)) (leaf 0xda1ac32863))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x13f677282)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 15 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 29 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 62 0 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 23 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 50 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 37 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 33 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 40 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xee5d53a8)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14f69728c)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x139842)) (leaf 0x19a324628c3)) (.fork (leaf 0x14224446889) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x108e0a264)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1686c9590)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a66d4d8)) (leaf 0x1c23646a899)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0xfcdf225c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x15ceb2294)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12de54278)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1422644b889) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11361f26a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x1538f6)) (leaf 0x17e2ec4f89b))) (.fork (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x144e82502)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227448821) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 17 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 25 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 52 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 39 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 21 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 49 3 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 28 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xeb5cf252)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14c691520)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x11c63126e)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x2b9)) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x105e04406)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x164ec2582)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x137e6827e)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x17a2744d81d) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x12e8ac)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x15a6ad292)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12a64d276)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x110619430)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x176ee65ca)) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x141e7c4f6)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14227c4e821) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 16 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 30 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(start h 4 (by decide))⟩,(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 24 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 48 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 34 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 41 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xf25dd256)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x152e9e28e)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13a8c4)) (leaf 0x10d1c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x10ae0e41a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x16c6d129c)) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x1418d2)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1005f93f0)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x10216d) (leaf 0x15eeb656a)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x13e8cc)) (leaf 0x1ea3646a895)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x115623444)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1558fa)) (leaf 0x1f63cc5d8b3))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1448d8)) (leaf 0x1da3345686d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 18 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 33 1 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 25 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 22 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(prev h 49 7 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 28 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1740a6809499cb174c2ea8c1e99c707140e0858f19c3190c3434cdf8b2e16543818cd70d0608641534cdd876a19c266dc22719b30b4c14e4cd785aa194c33b4cd18b3a334266ac67f03f607a4669c1c903963072661ccc30b0e33462d08c22999f0ee43384ccd88d633243418227051209c2665c4170baa0ffa664c4710dea11aa663c67702261ad40874cc5844a1a02661c67d0b0630242c34cc1838606fc60e4cbf98ea19fa65ec1ad035e308265dcb17164d31ae635893a997331ac49c4cb798d624da65acc6b126932ce635893298b331644264cb198b2212a657cc59109132b662c8846995731644224c5198a220fa654cc511079329e628883a994b314441c4ca398a220da621cc43103d3286621881c993f310c40d4c9d9886206264dcc43102d3266631880e992f313c3dc4c95989e1eda649cc4f0f69324662787b2991f31743d54c8d98b61e52645cc5b0f25315662a8782991331543c04c5798ae1dd2625cc570ee5317e3b28c5f18961d5a643cc5f0ea53216337853c990719ac1ab4c818cda062a63fc66d00d531f6334806298f719b40214c7983fa19fa63bc17f0d0131d60fa81e898e70a14147868318e310442374c6f88e6101c2284c6d92a214ec4a94c6b925e30ac4984c698ad215ac3494c678cf206545a7819898cb19d422886dd089d2e963c5878d188f0d54030867c98831e6c1b5879c9887204c614881498a320cc41a8c4d8836107433b80b90d05312642e886e988b213c4288c53887219d262cc8411862210a5d1c7ff0ffa1f4c35887d498c7318c3f487fa98c7318c5d18c4f0f7631743d68c590f3231543c48c53188a31246268c51188631045928b230e31310662087269887310c39a4c5198a21cfa626cc4d0e993126624875c988b31143b64c5398a61dea5d1cc4f18ba316c62a8c570f9e1f443df87b90f521eac3ce87950f061dd45d18c4b188e1d543ab87510e8a2e943a14ba38eca2e8c3b04c63989e317462d87e50fce1f4c3ea8c610f961ee43d587930f161aa43c64c618faa1f4c3de86af0f7d317e62f8741184a1d0a62fcc470e892e8e1e18672989f1ebc61787b098bb316c62c879698b7316c62e8c4f1896311c3b387690ec21d543ab87510e8a2e8c3a14c5d98ae1dda62dcc550f09316662c8c5718a61de262ccc550f0d315e3b78c2d0ee131563be8c270efd314e6228c4f0ed531166248c450eb531266268c490e9531366288c4d0e7931466288c5316462c8438b4c5398821c92628cc430e65313e6228c4b0eb131166248c450e9131266268c490e7531366268c4f16422c7c38a4c4f98821c8a626cc430e61312e6228c470e8d31166248c450e7131266248c4b163e2c743894c4b98821c82624cc430e5d311e6228737188e312458d8b190e1d3126620871c988f310c3954c45988a311c58e8b1b0e21311e620871e988b1cb4621c66d0e513106334871a987f002436d800a987b002436c800a9877002436b800a9873002436a800a986f0024366800a986b0024363800a986700143518006986300143508006985f001434f8006985b001434e80069857000434d80029853000434c8002984f000434b8002984b000434a8002984719bc335868e984319b4334868c983f19ac337868a983b19a433686889837002c33380089833002c3328008982f002c3318008982b002c33080089827182c0054c118aa6001a607c551000d30362a78006981715340034c098a96001a603c549000d30162a38006980715140034c018a86001a5ffc52b00052ff6294800297f7149c0014bf98a4a000a5fbc52300052fd6290800297e7147c0014bf18a3a000a5f7c51900152fb6218800697d710bc0034be9885a001a5f3c42b000d2f96214800697c7109c0034be1884a001a5efc423000d2f76210800697b7107c0034bd987fa000a5ebc3fb00052f561fc800297a70fdc0014bd187ea000a5e7c37d000d2f361bd800697970de40034bc986ee001a5e3c375000d2f161b9800697870dc40034bc186de001a5dfc36d000d2ef619e800297770cec0014bb98672000a5dbc335000d2ed6199800697670cc40034bb1865e001a5d7c32d000d2eb6195800697570ca40034ba9861e000a5d3c30d00052e96185800297470c240014ba1800e0c1c0024b9f800e0c140024b9d800e0c0c0024b9b800e0c040024b99800e0bfc0024b97800e0bf40024b9580060be40004b9380060bdc0004b9180060bd40004b8f80060bcc0004b8d85de00225c5c00905da002a5c4c2e900112e1e1738008970b0b940044b8385c200225c0c2dd00112dfe16d800896fb0a640044b7b852e00225bcc21300112dde108800896eb083c0044b73832600125b8c19100092dbe0c7800496db05b40004b6b82d600025b4c16700112d9e0b2800896cb058c0044b63817e00125b0c0bd00092d7e05d800496bb01f40024b5b80f600125acc07900092d5e03b800496ab01d40024b5380e600125a8c04f00012d3e0268004969b012c0024b4b809200125a4c04700092d1e0188000968b00bc0004b43805a00025a0c02b00012cfe0028029000d2cf60028027000d2cee0028025000d2ce60028023000d2cde0028021000d2cd6002801f000d2cce000801700052cc6000801500052cbe000801300052cb6000801100052cae000800f00052ca6000800d0005) (ReplayFast.packedGroup 6 0x29f44e489f5152627745058aa513e2288455a8a07146a2b0450e8a43159628cc5288ad51482298c5278a7914be2a3c53a8aa115162ac454e8abf155a2b2455e8ad3158e2b8c5688aeb15be343a68ccbc91a31359e23a84790d252e3661c8b8c9a8f2a5c12f8a98971b09d412b82810535356e57282c515cd352623a851a9aaf2bd461d8af698fb10642ef4d4f9a9e19ca5edcbdb17ba1122624c67308ba116c6a74d658946128460f4d279a4e19ec339836b006a19c46238675007230b45a28b43184a19fc1068d650d0a2d344408b45109e2d2c3fe8c9918862d0c3de8b410ebe317c62b8c55191a323c64b87cb006a1f4c3f08671174a1e443d38c950f8e1f743fc880b194220c46288c5910b600e43a88c870ec6312c644878f0f46324c3e187d90fea201c64f882f189221746548cb110b221ac43f88930fd21fbc4018c9d105a329c657885710ce21f444788ab0ce631043cf8c910f821f5c3f68801193620a46528cad10aa218c43d888b114e22fc5968b39169e0dac693867b0cfe08345948b3518fe01c400e818d006e19e468d8687188e01b400c806518fa17240f481c50b7a171c6ab8d5910e221d444388a31176235428a891511da073c4fe81d1127a26fc56c8b09145217044ea86ab15ca0bc413f8209148e27a451d8a1517122c3c4c986751a8a25f44d3896312e230946a48915137e27a451d8b89050a0a0c0d0828f0d062a044a88ac50c8633bc5778d5b159a23b45238b0f15fa213c36080f302ae03fc44b813d11ae2484461889d0a02038c0a780e511d2233c45b890310422e3445688fd11ca232c4878825187622c447c88e1123e328c57b88c7121a23d44968cab11ba24744858c6b10a623c4495891b129a21844838cb91252257c4398919129232dc4b78885124e256c4a3897b113632d44b68959131e22bc4a1897912d6268c4628957131625dc4dc88db12d2267c4c389cf11de25d44da899b13ca24144c189cb136227e448b899713c2271c5078925135a27d44ee8a251966270c50589f1146e25044ec8a21140e29144aa89ed146a287452989671406290c51989731432351a6adc6770832356a6a4cac3034e32040c4895319c6345c2c78a830e16191c3248af70cee230c57686c101e6055c4678897027a235c49088eb11ca227428080e3029e039447e88f9116e240c41088ad1222243446588251162247c48e88e11946231c496892b11ea32ac46e8c6b1972242c42988f1129a252448d8861120e257c4ad892910e624644b7896d196e2214493897b12f2251c44d8cb5131e262c4ac88af1286268c4cf896b118a255c4dc89b512ee236c4b489cf1396261c477897513ca27844cd8905130627e44fa89b1122e265c5078a0b138e24944d68a251442277465989c3146e28d44f8894113b229145218a0712aa27b45298a51143a259c5018a69146625cc50c8a41130228bc5278995147e29944d58a4d14fe27045308a9313ae29ec4f58a8f14022a9c50b8a2d147a292c52e8a7715162a8c55b8ac1159619e433a8cfb15862bf46a28aab04d209b45588217157e09f45648c3915ae2b3c6a44d659a8634cc2808d3b027a1a1c06580d70cee14443238cf909762f7c20a8d5e9ac719146b0c4190969357e69f8c051a9a165269fc57b1a7d3576339839d074e0f426adcd4b19f1356633d80c702b2069c33b8c810c8e06242c74d5786d619d401b8679006a19c401c8c2d168a13dc1c2850d199e0f6c1eb84351aad349e33d867306d600d43388c470cea00dc33c8039185a2d145a1867f1a4e083427b83851a86333c2de85c10b92171c68d83db07ae19f40f48687038a10d42848d579aa611343428d558bfe33ec1368683051a31cc6924d5388f211cc68f8c051845354664081a69a9f0f2c37683cc9a9b2f3c6114d4b893a126c60f4d4995c22b4c5758add1a1f2bcc5748d0e9a8f2904517898114a2293c51f899514d2299452689ab14fe29844e08a9314f6275c54789eb154e280450b8a2d147a292c52e8a7715162a8c55b8ac115962b545708aeb15e62bec5818b0d162a32ec5898b0b16022be45788ae915ba2b4c5648abf15562ac26a2cab90bfe2aea699cd330ce1350e33884f7070a0ec26a0c0df027534fe2bc8c1e9a7b19dc25f86fd096d34ee28080d5027934e62ff8681043e09aa69bc4670dee11a269ac1e70cfd34ce1d886ed075d34c66838d0b19033204697c53b0d0534b61428189034d34ae2e48d2983d619fa693c13b01c204fa678c50119e134963218ced180a2f365e68c229a4719d422586f70891340668086769a432f5460f4d1f8c7218fc3494d1d95622ba455f8add15922b4a67dc5ff19f61b441354d118d0e033c6884d1b8cfe17042e4867d038207a268ccc091845345e2cb87090b2134566088c229a2702dc14380c899f717fc67d86809987330c33e4d1185660a8a687cafb15e22c0c57c8d0d961a2c0458a8b0b162632ea685c67b1a0e1b240d24d098cf618140d24d07835219ea682c4990d0d340e05686809a03126467c4cff8af60e24251833e99fb30ec0ef82de99c719fc2e085c90cfa338c0f44cfb842e09ba602c58f180a165267cc6770c8e12d267bcc290922100c1ff4cf5829a03540a04cf3882e119a678c0cb028933be29c858e99db165c381859499d7190c2b8858e99d310cc6654ce78ce2)) (q (ReplayFast.packedGroup 6 0x2d3c5a68039168a2d0c6168c251b221a1c6cc8d85181e365433d8d2317c62f9421a86811b1e035410f82b304d20a8c14280fd0d0619dc32884b69b2b30946168b43168a00e401b80350ce219cc1b58d79169a2d3c6938d910d0e357c6c28c0f1a4636546a88c0318462f1c1a6834f0cfa340c6c780d5056e19fc07481c101e60a8433b8653096d354601c80350ce635e46128c2d16862d1401b867b169a2d3c6938d910d0e3544142822704d135466ca8039006a19c4339836b1af236146918c0f184a30b45a18b45006e357c68c8b4d169e349c6c886870d0635441b58671069a0d3c33e8d031b1e035415b80e901e6365c2c84d519846302c6a84d998a1e142428a8d410ced3546341867b1af219cc1b58b4f16822ce459a8c25165a2ca463f8ced00e22ef4690801d171a06343028d509b2f193433b4d95807200dc01a86710ce60dac6bc8d5f185a19d46c68bc51846302c6018d85086a11346248d23181e30945a18b450cf634645a68b4f1a4e36443438597177a34845c68285044e09a25c6c5e50d0534865ff8d209b2319c46c88b8d0a1236525c6c36b0cf6357c33a86791a9e36146078d231aea2f8c5f28401080e102421a84651a7a1a046c780cb171203cc0ab813d01d2053c16182bd0cfa0d2460f85310ac22fd433f8c8104122e326c8c67106d6357c68c8d911a2d365628a8d8e9b17362c1e84d938cea106433b8c0f0a2a11542308cf10899303e6a78d8517e1302e33c8c0b181e157a5f8c67508ae118c2264d918ce20dac6af86750cf2300c6118bc5178e0d341a783410cfa36346c785151b0a348c6c88c1f17e22fd42b04d919a062f4469e8681019603cc16180e89b1f04fc35f813a9b1b19c427b83850765300e33c8c011806157a6afc39b0746357c6c5c6e307a536260c086809b0f17b42f44d8587320e841e84d838d02360610b82689aff196431e850b0cbd2f8e33a844d17c6112a68ecae505922b9a6bacd750ce9320634185e10e1a17926aecc390d2134665e48d1896cb2fa45f284489ab3073433f4d5f87360e8c1e84d199a32308a5edcbdb0ce935e63398675006e19e401a8039168a2d0c60686870d0a19cc1b585cf0cea00dc33c80350ce200e45a28b43185a30946bc85150cf635546af8c2d16862d1401a8039006e19e4339836b0b9e19c45a08b4f16522cd463f8d790a2a19ec6aa8b8900e200740c6806f0036058459c8b2d1ae215f46ac8b65185a00e401a8671006e19e4339836b0b9e2d0c5a08b45169e349c5948b3518fe35e45c485151aba35c42be8b4d110221744278b4b0ffa326462187d30f7a2e946458c8f192e1f2c3f0875f18be315c62a87910f4e32543e387dd0ff2202c650883118a2316442d886f0ea2321c3b18c4b19121e3c3d18c930f861f643fa8807193e20bc6548cb110b221ac43f88930fd21fbc4018c9d105a329c657885710ce21f444788ab18821e7c64887c10fae1fb44008c9b10523294656885510c621ec44588a7117e2cb459c8071003a063433d8d5910e221d444388a31176235433f8209122a1b04079815701fa03fc44b88d715da230c44e88e9119e22dc47288cb11c2355c4f480370cf200d433885c113aa2d0c6b8857d137e2d3c4d3899312fa25c459c89631242240c6168b45007219ec6aa88ed11fa243c48f892d18d623e4486891d125632e44a788f51216246c4948cb7129625844b7897b131e268c4dc89cf13ca27e446b813d112e346c56c8a150b8e2c242e48a290cfa16f45248b0f14762bf433a8d4510ba2d34440884f155632042fd85ff0ab233ec567868114da09ac136893f0d062a046ad8225051e35f44a38c6d14ae2b14411895d12b220944b6896b194625e44bb8cab1316261c429899f133621844da89b110e6272c4e3888513c2277444d89f513e222cc5088a0d118e289451088dd146e28d44788a451486241c5298a511232299c531892714fa29e465a8a93151e250c5538957156a25a456089751596260c56a899715c226b457589c315e6276457d89ed160628245868a1d162a28cc65d8a411626293c5858a5f160229d457c8a8b15e22a8c68e4c81968a30b45a18035007200dc33c867b1aaa04f42be8675169e2d0459c8b2d1a4635f40d382691902085c3404b658cee057c3238b65180a165409e849f096a12ec2078d4c9abf357c6994d7b8cf60a140d34d639ac619da606cc0d0ce1357e280813d01ae03e467c8677082a103c3238d5f097534964638d729afb19c46128b2905060a14341864319de35f41c08d77199e124c6928409029e03a46bd86809afb339460f8bd30806101431082c901d135ee15d86909af3173c1b5867b1aaa04fc35f813a9aab19d433884f7070a350c21a8d6d0a12333c2de85c70afa0f6c1eb8d531aaa11326bbc381067d35d65f58be7089135ce46e8d0e9ae317246b7c1e90cfd35b63388d430cfe17240f44c0d9a36350c69d8d329a3319e468c8c0d0abd35ae15b82a09ac319346b04d698c8633b46028bc918452e365c686909a1f355c47e88f9121e243448f891d125a24ac6358cb9129a25244af895b12de25b44bd88f512f2263c485898b11e2268c48d899f120e26e449489b5123232dc4e88927128e279465a895913f2250c4b58a0f12ae25dc5128969130e28dc4ba899b148a260c4d88a53132e273453389ad13c2) (q (ReplayFast.packedGroup 6 0x18846c780cb0586055c09e8633029e18d434882fb04c617e42fb4dad877e0f0c6674bc58cf61a141428269042e1a0267fc67b16862d1401a86710cea33c45a6888110ba213c5a587fd1932310c3de8b410ebe317c62b8c55191a323c64b87cb0fa61f845d287910f4e32543e387dd0ff2202c650883118a2316442d886f00721d446438763189632243c787a319261f0c3ec87f5100e327c4178ca919622164435887f112636443cd879f19221f043eb87f1100632744168ca7195e215c433887d111e22ac01b86791672258c5a78c2d184a10d467f86730b9e142433f820b0fd21fb44008c9b10523294656885510c621ec44588a7117e2f142398be30bfe1a14639826c978b14243388385178a19ec33a8679184636b42ff8cfb0d0a1a04135826d0d0608941478db49b5b14243388385178a308c33a84350cf633c44be8679110211346d68dab1806302c6248459177236c41498d830d0936ae33a867119e210d4226847908ea348c284897d0cf222046118d211b5a363468c8c0307ba345c5dc83bf1b5634fc5e8868508ce05646894dab870a36ac6d7859899ff19ec5a18b45006a19c433a8cf1169a220442e884f16961ff464c8c430f7a2d043af8c5f18ae31546468c8f192e1f2c3e987e1174a1e443d38c950f8e1f743fc880b194220c46288c5910b621bc01c8751190e1d8c6258c890f1e1e8c64987c30fb21fd44038c9f105e32a4658885910d621fc4498d910f361e7c64887c10fae1fc44018c9d105a329c657885710ce21f444788ab006e19e46a2897d1672258c5a78c2d184a2ca421a867f142a083410586730fd233fc6068d331ada14241c287ed15b216f42e085c90b8e15f466788010cfa275451483db07ae326c4148ca5195a2154431887b1116229c45f8d530bf617fc67d868504da1a0c6aa828d051e0efc2338d871b5131ce1468c729b6b190c29b8d790bbe105c69f4db384d21a126d8c6830c8633942f14bc5977e2f141e84daf987a195c32e860d09dd36b633a8cf1086a113423a867f1a8a1b9c2de85c90b8e346c6b88d5f0cfa27545148a1515b207145dc8d529a431a0c6bc86430a6e2ef469f8d2117a2177a61ccacd18722b3a6bcc6830c8614dc602859906ca2f0c67285e89b5310446114d539882248c4df8b090a1224541c28b0f13d228ec33a8435132619ec4818afd134e25c45f1844d184611e46a98acf1a3e0da457788c311a636ac22f887110ea221c45188bb119e23ac6d4868315060a4c56181a70312254c2cc8bc30b4e16a46048a990d2627f449f865909de1a145558269091e129410b8cc5049a092c4568a6b14ae043468e88b5023a232c46c88e711c223fc47d890f121a247c48e892d125631ac65c894d1292257c4ad896f12da25ec4bc898f1316268c4cf89b9136a273c4e589e513c227e44fa8a0f141628945108a37146a29145218a5314a2299c5318a7d14f22a4c5478aa515422ad45588ac1157e2b2c5648ad515a62b8456e8aeb15d22bcc6bc4da98c0614dc6d486929b57347c33d8d871b561a4c2d38599031235ec3424dab8cb2197a6c3cd1f0d0633946bf85371b0e1a4a678c4f70a0234546784da98b4e166268ac6c1027933ee67d868497872f0c68a4da78a72177a6d2ca97153217cc2fa8c229b470f742e84cff86ca33fa6c8cd271b2134ee27b8d3a9b43308c299858a9b3f0b0c3404d9d8c421bfc3134ce98cfe07ac36581e69a7334e43424d2786d619ca6c2c9cf13c9343657282c715cd35e66ab8af1160635e46864c41948e30dc5244d9795e235e2698c4bf0ced31fe10f829e971b35d45ed8b8c9b2336445a78b4116722cd45968b2918fe34c40388295031933f62be8d349b2b300c6058b8c9aaf355c57d4d799aae2be26c8c6730b9e19cc5a28b431b22142428a8d8e9b2319d401b86791b221a145a285ff04da33ec34186051a722e1c340826b044a00d43398d791686309433d828d05063654239841108de10d4219867106d61a0c34386431a7e179c6768cef17da17d460f8d3d069219f46c780cb058603cc0ab80fd027a33f40a78d970cfd36566128c2d006a00e433a867306d635e43388d5f006e19e46c885fb0bfa1a145a285ff04da2e1c69c868719f61a0c302867b1b2a23b45a6888110ba213c5a587fd1932310c3e98b430f7a2e946458c8f192e1f2c3f08b410ebe317c62b8c550f221e9c64a87c70fba1fe44058ca11062314462c885b10de1d446438763189632243c787a319261f0c3ec87f5100e327c4178ca919622164435887f11261fa43f78803193a20b46538caf10ae219c43e888f115631043cf8c910f821f5c3f68801193620a46528cad10aa218c43d888b114e22fc146887110ea221c45188bb11aa36144818993122a2b146368b0f0d0209ac1128a57150229b45558b09159e28ac51d8afd1a4e35144be8b4f134e25c459c8963165627a46b486430af215c469f8aef0cfe285433e89d50866105c1048d5b08de177c67b8a4708ea111c29b858d115a248c6748c2313fe363c16188b51a96129c5e388d10cee230c44b88d911d6239407988cb113a03a447088b1046e08d4463893d1ae5366e219841719ed365e10486909aa318f431b86929ae72a5c6b94d958ce236346bf8bc507b60f7461186930b4e14dc68b4d918d0a35e4339836b1a4e19d401a8671006e) (ReplayFast.packedGroup 6 0x8245ba8b7714aa0d245098a2913fa19f44ea8d0f1b3e2f140ea4b7d8d06311c33d8c810bce14ec67281a706920a0c33e86911b3e2df2690c67f1ae233fc33985cf0cf62d1410582091a4236b46c9867a9b5b1a0c302868504d209b436786809a432d34440885d168a213c5a587fd1932310c5a187bd16821d7c62f8c5718aa32346478c970f9600d43e987e10ce22e943c887a7192a1f1c3ee87f9101632844188c5118b2216c43780390ea2321c3b18c4b19121e3c3d18c930f861f643fa8807193e20bc6548cb110b221ac43f88931b221e6c3cf8c910f821f5c3f88803193a20b46538caf10ae219c43e888f11561fa43f68801193620a46528cad10aa218c43d888b114e22fc339803716722d3c6168c2512c619c4440897d0cf219d46a28d211b2619ea624cc490d092df608d80e89a2f0efc1e183b29b47158c6d14d939b021a02690cc3918822b14587867519e2348c4f48c47147623b44c9867b12062bf44d389710d062a046908c6d0c86308c5778bbf069e2f245e3834d0682357c6c98d690cfa27544ff8d1711b222b46728a2b0afa34fc29d8d8f1a06032c68e88b914ae28546b78bd3034e05640ab815d112e23540fb868114da13044388921122a22844748b070586230c43a88b501d2233c44388cb0236239444e88e10d2222c41418b7d16f6231c5548a97048223746878bc5830224fa6b8cc3918822d0c5a08b4b1b2233fc33985cf147623b44c9867b168a00d4338867519e2240c5a6888110ba213c3fe8c9918861ef43af8c5f18ae31546468c8f192e1f2c3e987e1174a1e443d38c950f8e1f743fc880b194220c46288c5910b621bc01c8751190e1d8c6258c890f1e1e8c64987c30fb21fd44038c9f105e32a4658885910d621fc449879b0f3e32443e087d70fe2200c64e882d194e32bc42b886710fa223c4558afd006e19e46a2897d169e269c59c8963185a25c46128b291a6616f42e085c90b8e35c433e89d514522c2433f8a15038a082c10489e90fd22c3c3f68801193620a46528cad10aa218c43d888b114e22fc5e28b9d08e636b42fd85ff19f615643428aab0d0229b4135826d0d062a0449f8d5b198a0a34147828318da190c2088da514ae21c456285df0bce2bbc43a85390bde2f9c5f6888708a6236445184331176307c46a838106ca23a46678ced1aee0f6c24e84a90926248c34988c3112e04ec09e88ad0a26233c44e8157029e22d448a88e511621a4446588c703be238446e8d829b5b19d42398b4d110221745a2884f16961ff464c8c4316861ef45a0875f18be315c62a8c8d191e325c3e580350fa61f843388ba50f221e9c64a87c70fba1fe44058ca11062314462c885b10de00e43a88c870ec6312c644878f0f46324c3e187d90fea201c64f882f195232c442c886b10fe224c6c8879b0f3e32443e087d70fe2200c64e882d194e32bc42b886710fa223c4558829194a32b442a886310f6222c45388bf006e19e43398cf11a66170433e8d71181a23b433d8afd1a4635d45ed840717ca10243408a6d115a236441086851556356c6c780cb117220940ac815702ba225c09e88d5194621c445088e9195621d445a8853110e2344430889d11ca21cc4588885119a226c47088af119223746c08dad051e31226d6c915007200d42348dad18723104562814f1242032c54c8b0f13d200dc33c80350ce200e469985c10cfa19fc0e28a150b8e2c242e48a2913aa28ec4c9867b120619d46a2897d169e269c59c8963185a25c45a086831502320463686430a7633b457785e7034e33141418a550d22077c08d89fd1afa343c0e8893c978b30e46208b4d110221745a2884f16961ff464c8c4316861ef45a0875f18be315c62a8c8d191e325c3e580350fa61f843388ba50f221e9c64a87c70fba1fe44058ca11062314462c885b10de00e43a88c870ec6312c644878f0f46324c3e187d90fea201c64f882f195232c442c886b10fe224c6c8879b0f3e32443e087d70fe2200c64e882d194e32bc42b886710fa223c45587e90fda200464d8829194a32b442a886310f6222c45388bf161e27a401b86790ce619d46788d330b8219f433f8d71038a28542e38b090b9228a44ea8c0d147623b44c9867b12062bf46a2897d169e269c59c8963185a25c46128b2b178a17ec2ff8cfb0ab21a14555868114da09ac1368683150224fc6ad8225051a0a3c1418c6d0c86295c4388ac51af22bbc43a8c23110e0d7c1eb88a319c633b46778ccf11762f3c2d685ab0702235446c89fd183e23a4219841719ee36ac2f388ad08a6332c6c780cb116a11d424d815702ba225c09e88d11246230c48a889d029e239446588b10d22238446382631ae52f16338867519e234cc2e0867d0cfe35c40e285c70b7a30346918bc5173e0d7c1eb8ccf070234b42e0867d0cfe35c40e285c70b7a19ec67884330dee1a1460f8d5d0a72338a6aec683050a35ec1348189049a092c2cb858f179e191c6c780cb02ae057409e810d0a36053c08d8d5d1a3d34b6226847508f2347c2c785950b561a4c2898d4f17e2117433d86851a5a36aa5e2cbc50cf61a14147826904da1b3c3404bc5984619c433a8cf11a66170433e867f1ae207145e28d789b0727f46874c4984d21b3c1364d818d0a0a146c04dab8cfa19ec3418ce50a7214ec2f38c1f034e100c5e982830d02)))) (q (q (ReplayFast.packedGroup 6 0x1a1c6ca8db50cf236542978bfd0ac136d62f08c1f069219f406a82b7190233f615182d50ca219da640c2310d092fee338834f19d219f2684cb41169a2d3c6858b4d169e2d043418d09184a1a0c5fd8b41169a19cc67d8ce50cee10643228b4f0bbe14ec6834bfb96862d045a680350ce200dc33c8b45007219d45a78cf10cf6341c68581a50d06181429d8bfb082232046ba85ff0d0a09ac66286430bbd2fee5a68b4f1682341c68586830a7619ec0d28605006a00e45a186730ce200dc33c8d2b168a19d46788d33185a30945fd85ff0d0a09ac662868319fa190c2f48db517922efc6b84db5984636d460886e91ae12fee5a68b4f1682342c341803500722d0c3398671006e19e46958b450cea33c46998c2d17f5303e443889c9773235c08e88d89aa30f6c1ee8d5097f734643218cfd1ae21ba45df8bfb0b3135c632185930a76341a5ddc6430af22d9629c8bbd8b321ba42c94b4d8cea00dc33c80350ce200e46168b45168630945a686871a7234ec6918bbd17b62d945f18407081210d43408d8f0d0a0acc06a821f0546335c3398c0d1b32311c07480f50cee0da425b4bbd977a19cc33c86750d0e34e43388d1b181a34646cc85cf0cee34ec6918369177634645f98ced1ae219ea5ddcbbb1772303c25f84b51796194c6118c030b2e1a0415982191ab20a926b8cd3d0d052ee65dd86770d06106432684b5177e2ee46b88c22977b19ec33985cf0d0e34f45de4bfb9806308a69ec685044e0a146d94bbd8cf219d43438d390ce2346c6068d19188e366469d8d230d062ef469e86790cea1a1c69c8d190d062ef46918671086a363422683db07ae0f7423c8c231ae2300c343867917e614bc2cc864b05aa18ec349867f0d0a037c5fd4d3d9a82037c0ab8d3d1a32311c34386790a722fcc6768599177e192c16a863b184614bc2af85650ac619fc3428d010d260f6c5f38d489a7b307c201840517da1a0461182b3177e0d3c0748ced0cfa03d40e382a097cf12b4681811d01d20adc15c8db18b1619f2680cbfb0d0d35c65f68c1e977b0d945de8cec97db1a0c20b8bd517da36525e9c60518912eee5dd8bd3183d2fee5fd821f0d012fee343829d0546070433e86310b15344610f8d1097e719e45f98bfb0ac12d365a68d710cee00dc33c80350ce200e45a28b43184a19cc28783691a0133ee33b850f06c612746b14bed8c0a31243404d018cee191c2078675096a12dc680849d093e352c5f28bed027a14046918cfb0d0614e46d84b4d9ae219dc339850f0b9e19d401b8679168a30941b48b4d0d0633ec6b886770ce60da428786470b9e30945f38595185a30146118bcf0976127c69e80350ce20f5c5a18b45007219d46a783d1070a2e1c5f84be78cee191c2bc8d3f1a96105425a4b4d8cee191c6b1849b1a9634fc6774bcb8ce22f2c5e383ae970f140409e4d21857a03b267fc2630d21345e68b867096cb2d9433a4d719ae22d0c67f86730b9e19ec5a280350ce219d467880370cf200e46128d210bfa17fc69c8cfb0d0a1a04135826d0d0633145c3828f0506190c5a68b9d174211cc20885e70bbe17bc5f3853908a610cc69f8c1f07022ee41a38349177633b433e86211b1e032c161863302ae057409e863507a2053c17d83dd0b6e16d45bb8d0c969b2d34440885d168a213c5a587fd1932310c5a187bd16821d7c62f8c5718aa32346478c970f9600d43e987e10ce22e943c887a7192a1f1c3ee87f9101632844188c5118b2216c43780390ea2321c3b18c4b19121e3c3d18c930f861f643fa8807193e20bc6548cb110b221ac43f88931b221e6c3cf8c910f821f5c3f88803193a20b46538caf10ae219c43e888f115619d401b86791a421a1433d85ff04da0a3443888791116229c45f8cfb0d06190c577828f158a09ac6628a5718da0a0c5c38a8114da1a0455585fd161227a46b88cff0ce6173c476899319e2240c57e8d4512fa2d3c4d38b3912c630b44b88c25165636d46118bbf069e2f245e3834d1ad219f44ea89ff11b215f469f8d8f019628546b78433082e055c0ae846f0bce24542238ccb0936230c33f8c391882248444b82c31a3a22b45878c470b9e28ec10487e90fda200464d8829194a32b442a886310ea221c45188bb11aa357c51588e9116a23440fb8691113a239408d8263116203a454b88cd046e238449e8d249a1b077c3484db59b6a1a0a690cc39188227a401a86711ae2311c5a18b411696364467f86730b9e28ec47689930cf62d1433a8cf112062d34440885d109e1ff464c8c430f7a1d7c62f8c5718aa32346478c970f961f4c3f08ba50f221e9c64a87c70fba1fe44058ca11062314462c885b10de00e43a88c870ec6312c644878f0f46324c3e187d90fea201c64f882f195232c442c886b10fe224c3cd879f19221f043eb87f1100632744168ca7195e215c433887d111e22ac57e80370cf235144be8b4f134e2ce44b18971184a348c6908d7517b6101c5f2840915321a0453688ad11b220843428aab1b0234346c780cb117a209c3418a81171205640ab815d112e04f46528c6d0c862c3c3f4887112422454452814f195a2bbc3f6887911722c1c42a8801111623544318c9b114223a443a8825116a221c65188d1113a32ac47288b110a6233443088e110e6221444d88af11922374624828f158a179c5be8cc519ca) (q (ReplayFast.packedGroup 6 0x31b44ac4ca5965625aa653c97112ed32be6578ca718da255a653cb2b12d132be4b8897498d731ac6578d7d123d32be6b4892c997332e46578d7d123932be6b4892a996f32dc6578d7d123532be6b48928996b32d46578d7d123132be6b48926995b32b46578c9f1056329a656cc4510ad2dde5bb8cad194a32744134b77988a2152648cc9116ee2e946448c4b190e3472728c31f18aa19c2727c2250d0139365618bc51589392e5158c79145139262e786729a17167c2cd8d0b19a1391e6138345067d35c62398d709c8b309c02a80509a9330946a44b4d8ce20e245a64d7f984e35da61fcc3f1afd31be6378674999730a46654cdb99b61a1a721c67107661b9c6674e41827a1adc0a04d9b8baa366a71fcc2f00fd38f615186869c770a743434e39854a1a1a71bc24f0d0538d625e86769c6712e433b4e31897619da717c4b70ced38b661a851a9c57114c33a4e2983ae19f2713cc2b0a5938962f086829c4717a43414e218bc61a0a61dcc3b0ca9387e2ef86829c3b179c3414c3d987a0b8a70dc0950ce138660f6867e9c2f0ec43384e15875e19c2709c3b30ce13846617837e9c1f162433e4e0d8b0a19f2705cd270cda01a2704cc2b02dd381e2c3867c9c0b30b419b4e0384861a02700cc29014937fe0ea867c9bfb076433e4dfb986e08526fccc2700a137de04986709beb065433c4df3984a00ca6f8c2490d0137be12386809bdb09143404deb84aa1a0a6f4c2530d05379e12886829bcb09ac3424de384da1a126f0cc2907fd377e08686769bbb042c33b4ddb986a05a26ecc1990cf1375e13886849bab113c33a4dd388a219d26e8c44b0ce9373e2b086789b9b30f432e4dcb835619ea6e4c1a30cf5371e31086869b8b30fc32f4dc38c3e1a1a6e0c6270d0d36fe31186869b7b0a7c3434dbb87a219ca6dccc27067d36de1ea86729b530f2c3394d87879a19ca6aac3cf0ce5349661f82ea98ab00fc33c83210ce9327e64f8c55100e20245d18d2518aa201c3fe87ff07be19ca692c6710fd21fbc3ec8d251aa71ef43df80870cfd31563f48c54968b27f45a289fe9adb08046944d8d8ce20c746c64daf910211ec4414d13844630725e8cc3f05d531c62398c7097bb33245ee8477184535762d785b10d25347668e876298ab31543f94d5b9ab62baa696cd5b15d12e965d2878e96ef2ddc3cf4d598112034c6ac4d7381d61acc0774dab934e06c44d44d59984e070c6ac4cf791ae132c46c4ce393fa168c4ff4d798a120c8c2384d7d922a313c4894d8391ca239c46b88d911961b144614d93896a19da6d6c67f03ce1ab40f64bc5851e19ea6cfccd3054d343e340817d0586090a5bac59f0b361a4a66cccd90d0d2df633880970d4a02525c4c5710cf9326633f81f1041207b2630c67706d233e2627c15d0cee14443394c5d841a19cc62dc3690795318e20c8466992b340c6834c9783ba168c33e4c43834e19ea628c681043e09e41214c59984a0c4262fc9a7037a26a26afcd5f18be31646288ca11062310c64b8c9518c6316c62e8c4f101e20446308c990f7e1ef43ff87fd0f161e3404683970ce132663c987ab19321efc3ff879d077a19ca64cc7b90f4a1edc3e687e10fd21fda64acc950f8e32645d187dc992f32645d18c970fc21fe4631881098bf311442d4d5f90ba21ba62bcc4510b132866508c5718aa1fe46af8c970fc5315e4068c550fd21fca62acd5f0fbe1f746308d2599261f0a6afcc93192a1f22649cc931abe349462a8c571a3a317a692cba50f21357e5bb87a09a3b19cc3b083270ebd35a64908c3512452cae4b18c3312c92ce63398a390b9e28ea5f6c681157234ec55d4d5b8d02356c5738bed15c9356e6ad868699172c1c61e8b089a8b2c3c61f8b10992f32543e68c9716ee31743d44c95992a35145d28c8a9a8b2ddc3d24ba58f162e94338805f0f1931b633d895312a231b40c48682991f042433b4c8d8cee106428284bc9a1b235c09288d896ef1e6c693879c970f1ff43ff83ef07d2308a6acc05700a1300e18983b0979730bc6104d71882211b25dfcc2b02ea05ba5e4ca9704c22a626a4c38306260c42680c3810706307a5f3c67d17ce1c1c2c44be78b0219f25eec46717ba11aa5f9c50f082a119a5edc67701622f6a6dac6870c3e1c1c3124d958d0a0a141384bed856a1a026ccc44d0ce92fee0fd8678978319cc1e78bc116c30f646114c678cf2066463386810492090c5b98b61184130361db867099fb096c12e8c20990308bc1168c1c971b159c2b68c22978319cc1e78bc1079532f665e81969aeb0ac410f82a6978716645e1858e97b7045c0884d2b82323082685c47d0d25341e07486a701d934ee13d86849a1309ac3424cc5998a09aa5a6c3490761364624184810d252d0e20b8c1e9ab72b945738d5b0c5e19f25a0c46f0dc611b25a2c5ad0b52308a5a7c675006e19e401a8671169e00e46168b4516822d0c6128d91169a19cc68486871a7234ec33d8d071a16069434186050a7634ac5ed8d75171a17843408c810566035467e4d2b8ce219e469586750d0e34ec6068bfb0d0634e46918d991a32308c5f68d95189a106433b80cf1b6a19dc33c8d2b18161a0c623868717e614bc2b0855f17ce2ff42b285630d0a17a433f82d5021a04246808b670c76192c34983db1a9136d660f834919d219f26cacc0b0d06) (ReplayFast.packedGroup 6 0xd746db4f418dce36c279fc67307ae0d746dd4d7f86c635fa79ec67109fa0c746994f3b9a761a0279cc1771e6f06147044bb39766172410186789767171433e4bb7976e2ecc70a4d4f8ce60da46a74c07980e387a79ac2a9054d3cce239840f08e13cc63218f1a9e5f0da42604f2d836e3082795c2d3054d3ca633a8473080e31bc3708e2a9e4f09d43484ef782b23bda792c47318453c8e32383690b1d3a865488ea11dd23c865508aa31a8e2a045454b7795162a725d1c8d709a6236264fcc9f17462dda78fc9b11e3b261c4cd4b4b9c362d2c6fb4f1b99a22ef4676853706be308a5f5c4111c3a2fac2374f198b420d7c2ca4f1794ea2a2a78acc5719512ebe6318419175d3c4e440847f11053c462e685cb0d253c3e45688b49e1b0acc1534bc791ae135c46c4bcf979e2f1c7034bdf9c622f7c6c94f0b81b6037460e4f0993aa27726c4c93d1b1224fa783ca2917ee28aa63bc93d18ee24fa773c2591dcd3c160a8814b0d213c0e2008de09e03191c1b48c6117be38c25d7cbaf08dd3bee2618efa9dff1ffc3fe8efd813a028c6104efb89921a4a77cc9f514153bde060813a9deb0a146eb4ef3830e38225d5cbb11756361a778c1f91add3bbe3788d989ddb2a3c5504eeb992e3082774cea31ce6355c73b8c571b2e32a2773c2570d213b962638c229dc710cc21b8c1e9dc322d44654eaf9d5e1a1276fc685050e3b425e6c67306d216546028bcd1b753b7626383611c6136e61a38db89c6b19dc20784c51c693b6e6db86e91aa9368633e8cc319a20d446d04ed98ce60f5c1af8dba9daf0adc6de4ecd9d9a1a1276ac28304e53b4e33885c1063a19c41a984fd1c2d3b4634280c11b653b3e340827505521a42766c0c1051a36ca765c14b02ae0502764c67708320da43268d929d8f13dc75f4ec5858e1a02761c67107ae0d3466e4c598102020c60e4ebb983e3aec62c4ec189e63afe21a84ee9d7b2f146f14ebb888210fc60f4eb982b2051a75bc43d0876307a75ac31518b13ace6278d271b513ac6338834f07ae3372723c35b1c8d311e62386709d5f379435c8dd69a2708846894ead82e63822755c1771c113aa60598e009d4f01747144cc5998a09e43404ea5871a36e25fbc2070b8619f25facbf517fa387a5ffcbff17ee387a63bcc770a6a19e26cac2790d0a085c6ca4d77836219e26d1ca71151931165388a86974b296c5178ba49cab280c50c4e5d93b227ca659c9d913d932be4d689c29afb35f44cb4cb59306265a595c983133935a66b48b2a9cbf23744784e6391ba23da732ce53118d399e45888c69cd322c44664c9b99362272735c86310f532ae65588749cdb218c43a4e6f9cc22a6c7378a849cc32ce47378a8896732ce47308e6d14b92ce659c8a729cc339845d28e6b146139867308e69143539867308e67140939867308e6513dd39867308e6313b539866368e61138931b66368e5f135d31b66be8c6d133135f66be8cb5195e32cc4a24d7d9afa261265ace5b196a39744844e5b9cb2396c4794e599cae396446f4e579ca6395c4644e539ca639544594e539936394c44f4c9b9946326c4444ca39956328c43b4cab995631144324c378b7a30dc6d14c278af60d1c613849306ca35da6adc5170729322e32d83f297db196c1ac4c93852a011264fcc9f19252dde64f87ef16ee2fb44024cab993e32ac64587f0987330e46ad4e759cea356a73ccc391cf13a8e73a8e789d432a545534e9f95262a9a74eca9515493a6e5498aa49d33299c53f4e9794ce29f274aca2518953a4e4fc8a109d2327ec5074e8f93f2283a746c9cf13cd3a2e4d189b89d1326944dd4e87993a263a635c8fd18d53a1647f8c6a9d0723544744e8191a623a273fc8d511d5328645488bc9abf357c44a4c938fde32aa64fcc9f19261f1264fc7c10fb532ee57f8cba99532bf465d4cb195fe2c0a62bcafd160539f673e887c9abf39f46af887e995b32b44334e7d9cfa315c6588ca9193e32844174e7d995a21b273dccad10d132ee5808cba9aaf2bcc6ab4d5b95c6356a73ccae11ab534b656f8d2c9cef2b746964c39956e30e273acab5187134765598d1c9ce72ac468e4c87955e321a738caad190d39be5378b399cda2962625ca371895322651a8c88988328cc6208b39148131066208a4e9cdb39ac7368a2d167228f2736cc41149539ae50b8e699402399e4f58e6593ae398e4e08e619356397e4ca8c6d9afa260264ec94d193932964a48ca4994f251c6534b2b928632ba6beccb31afa2cac4a08c6d12a92cae59589669afb25c44b94c6b921e31aa65cc90d197132de4858cb69ad3241c65a4cb39cba32cc6b489051afa245a6b4cd69124939764778e5b91b639664628e57915e395644d8e53910a326e4398ca3988a2182655c80316ed31165f68c451956328c412880119353116622885297db1fb4645c7c10fad32463a88c909a8b1d3c6484cbb997635146458b0c9a8b351458a4cbb99762fb46458b0a97db35145894c3998722b2c5f68ac0987330e456a4d1d9a3a2b245f68abe9a3b30e45694c87990e2b1c5f68abc990f30e45684c4b98962ce45224c4b9882294a644cc891672290a644cc4114a12e965d28b39147d2e966208a4c993b32745d28c6d12bd2e96595896e993b25c44bd4ca5994a3274636895a993b2cac4b64ca592e225e2653cca7194a))) (q (ReplayFast.packedGroup 6 0x19c2750cc9d1d4229b453a5003855e30f2800c6710b820c7470b4fff8d0e18b42b88dc69ffb0a346244f0f91ca360c67b8f0e9b7f1a1c24c86590c8236fa7fdc2c301cd393e72786849ff32ee44704ff78a1e10642604ff5953e29b46224f81952e2a642fa8f809e5b269c4d48c5f1e593fce5998b2d19a619fa7f8c47108de3f3c5e28dc899f3313c67c4fef9c563fb63708dd29fd713c427c8692992b3f9c64a4f839f0619f27e6ccd11f9a0d846764fe9822e03b27c1cf8319853f1e1928fc69c3b38743414fe7823604543484fe5934e2e344d44eb18d0e15f46e14fc58ce23f1436e8eb09fc70f941f58da49cfb240c7dc89009d333a6473e8fe110f139f673e888e9fc3220444186bb10e13e0654b8f8115313f7e1f083e318453efe7df8db29fbb02146744b6981ce2da40744fdb86d22eb27ecc1ef03fe07cc3484ef5844e3bd2688cd110d0d2d4e1c6838f183d2d662c787050b212d5e6108d2b00b62d5c5ac8b531c7d31e64fa8a8f14163e7c7c34d159a2a04fa703ce071ebe31e433c4fc99f9219fa7ebc507070a36ea7eac38509dd3f4e2bc8cee9fa339246944fcf864e19ca7e6ccd1184614dc2cc4fcb829a021409e4fc983ea38627e2cfc50ce13f1e2878c629f8b0d3c1eb8c0c9f8708a41158f96994f0c4c6674f6b91ae048446c4e7f80aa3d8a741ce831cfe235c46c88cf11861b144604ecf829a03540a34b8397063b3a6f6cded0d013a5674a8f6a9897312c7b54e9798963a5a65bccb7194d3a6673e88909ed73dac74c4c9d9ed629ea620cc411406287a652cca518ee32744c84fc1994a26327b6cca5131531066208f6c9913288c6444f9781123e5a728ce5108a53efe5e286849f7b0e1c3394fbb8ca60b6433b4fb98cea055428086709f6f0e443394beb97d61a0a75cc14d010a030475c4f39837e3ce2753c67d05863a9a5e0cb9917813c0678086769f6b12341a58ea49f672f141384ce78ce207e46734d49864a35227c0c2671f013d7e7af867c9b2b36543424c83988e320a735ce7b1cd53c1e78386769b83190c6e04fb18cea0c746918f3b0d02344c6844faf8c8e36fa7d6c2830d213eae114822b18393ea6141828b1f353e9e3438c811b793e9628284991d8d3e8e3428fa184f2379279bc2291e6d3e7e5108c889f3b15cc1b28cec9f37053c0a486909f3315c432385949f2f022c60e4df5863a39446fa4f958ae21a1a7c9cc07184534ee2058f029bdb37b46f88d031a7637427c8c0df1e5537e60448df896ab3a5474b4f8b9f16338c33e4b5396a62d540754f8f940e2d767b68a1d18812d665ac8b5d01d52d5e5ab8b5b01d53c9623b8f249f1b125c24a8c1e9f1727f40f089fe9f132cf459d8eff0ce23d643394ba59a8e36943414e559caa2e92719ce310de638ca6dcc48906ce36e2773cee70136028467e4de98cee230467b88cb11c13d5e33a831d1ead34ae08b8d2a96df070415b82a69c6f38dc5b78de89a5f11cc207846e978f19dc5d68bdf179935866b0867699f319dc1b3849d19f13c9e13b8f269b07239c6c188c11195362e6c5867297472e8c5e38c229a9310dc6a44cff952e2a645e48cfe9ef33de46974cbd8cf209e465e4f8184be09943418c210be63e027c3cf6b14f13e16048808f01cd3e0e1a78c229c43141c6c94e238d06388c37a8e20988f017c6234cbd997a19e27c0cc2d1845319e33c868102fa319a713c5391c4d3dfe32386430d063d9433b4f7d8cfe07e40e28d6e9dab09d476a4b6187ae2d827bdc67902fa09e46fa4b5f81ce2d7c0754ec18a123b0263fc687056231fa687c68104f2343a7bcc1890cf53dde3f48c9e9eeb0acc7954f738cfe33047784f71856e38a2706c5bd0b8e1a4a7a0c67d1e823832750c6811c9a3a82774ce4d1dd139d67268e749cc3392c6c48c9118ee35147304e959c963a525d2cd891c962e92738ce4d1ce12ce66a28d891c96324463b8b39151931067258c409cf7351473d4d6998ee35a2653cc77194d39666a28c911cb223da652cc7719493a1e63b8e86995b35146564e7d9a8a39f26becc911a8a31dc6be4e659a8a32447324e579a8a324472b4c6d9922351463b8c6d138532ae6488d451955396e6a28c911cb53dbe6488d451cb223c264dcd451922326a651cd451922328a64fcd451922327a729cd451922394c4664ca19e923282751ce4d1d4530e67268c389cf3393473c4d1d9c9a3472739ce4d1ce53a666c48e989d2f362474b4c899c963222625ce4b144e312a7b6cd8914bd3dae6c48a629ed30e241c58c1e9ecf171c6e64f65816a38027b1c0c3018a30727b0cbb911c92f063398b9b06462f027afce0d0e02381a5b8cb7118413d760c485989eb70d842c94e41829a39027acc7ff07be1ff26a9c7bd0f7e354c1c386709eaf13f46e84f55992235146518daf181d3d4e02c811901dd3d466d5899b1e9f25f44c34f4d936226cc6d5897d19693c1e71786f91b25357e042814d1c813d266a2885d1e92357a6c4c68514aa393c52b4d459042340c4114e4d9c9a1a12648c675192239446a24c7798ee362433e4e4b945628a47a58e4b1e0e19e27a5cbb30ce13d266568e7c9b530a141394e1d850a38da6f9c67f010a3bc25a7c041169e37ca603cc071c393b7676e86769de33bc433f4bad9b762eb46d44f478dca384a7a2c3db07ba1a4a7a1c67307ae) (q (ReplayFast.packedGroup 6 0x8846f250678582419a861cec50c5a38e283fc9dd1ce627c483f4b6f819e2dba853ce63214e396282ec35120b92f065cc8bc09913281c6444cb18a1232c2860cfc1133d42fe5048c88a15342a47f24e358cee103c2628e3498c71414220832518c5383e1a78e0ea167264c33d89892166266c4be8dab211d315e62b8ca8a17b1044712509183fe023c8484e359a621bac71a4de99bd241c26b5c7ff1fbe1ff276bced70da635aa85dcc9f1cd942e64da904499b3334c66c4d6b838235aa85bc2b700ba03aa84dc97d216539a645688b51cd2426a85ac9f7141542ce5959047132632d2696ca9d1a5940e64568e57203e3acc7b74d0d91ae236468690389ad30c8c2354ca581aa3f2a742ce85194931ae6358ca49d0f3a147434e8d98d63a1a62bcd5718ad41068208e8ca07741044f15045a082278274cce99208932e647d8cb8a0872234821500f99d2403a666cf3b1999406e80d8684a16342c433f4cb7996e19fa82bd0570ce13bd677a86849fbb3f7433f4ffd9ffa1a127ebcfd70ce53ae60658eb8a05f40bc3384d3b886634ea728cd031ca13ce610d8f38990b3de46425077a0ee40ea72fce5f1ad142c60e081f91add35166a28a989c4319dc1b48e20a15f0acc6de50ad941627a44fa4e09830638227b7cf6f1ad141ae8358a969ff323847315077a0ee3fe25e0c67317362f0265bc1c118e9396672c8cb6a15707e46608d6e9c230d7c7084dc58a263712707c5a11c1d32ee6078e689cbf39945dc8e5e9b2f07047e44cb1864a119a77fca9d1cfb39cc7388e7c9e2b19dc32683690a1e106478350479366411a83bd0a711c13c7e78f9076a0ff281c61c8b5d1aae29d483f8f14a11b1ffc3fe908d1dfd34b661c8e711aae34b46588d97197542a66188f2ca14f33dc46150a1a14235a25e5ca97153236941338265179542965c38d7ca147327454750a1a102397a84fc97f0cf219ec4c98dab20c9321e6438e16a13b266c847509ba0762ee44705099813e3b9a84bc8f9197142564459042a1273c4c5d150919fce03aa847c9b1208d42366188fdea11739b4607508993ba27c2843c5b31f01377635e8ddca0d741ac54c5085981e22da841c6730fd23d647295081981e399a83fca8b1b2e2a747388d2ca0fb34b46cb507b9312266a83cc9b120ef411c4ee5075934e06dc4d44f4d9e9a411a5d7cbaf1f2540ee45b88c11bd2232c81d507393e23e3a838c8f5196d41be60788b7119541b63e986710ce61fa47ac8e6498f73f3c63d4ee99e3e411a72dce5b1ad13e4e5f58f929ddb3a6c7c38eed1dd141ae1328267184132be8328cb29f6b0d947da4d7d9afa31b465790699b5625f2833c1ff1879419665a8caea0c714c4713506186463c6a82fc4870912307a82ec5a11ebd416e6948ce91c0d41662e58d6699d70f141e48ceaa0af0c5c1ec8e42a0ab126c6f0c4151bc137c66f88680a0a739246d6505198e2308c1918bdca09f14dc5de504d8cea11cc2038e2aa0972d847214f5b8b423d6a824c67508ee0c5c6cc4c879762337278fc9930cf619e44bf8dab1e3d2ece5d98d6e9cdf0e143394c91976634a263bc157028d392e1b28b589b132d5474d4e7d987234b473e4f4d932619ec4c4899b1e9937162e68dc49aff0d246bf4db79c0203c4076502b91ae40ac46c4bc196c22f0419186e91b6d3b5e34381c11dad408e8118e189e6b0b3479a4d458bd617c43494e618be6308a73ecd571b2e3c527aac3df1bb5354e1b4864d16b13fd65408a8b1fe939de73b8d969d431a1c15482cd1c7940ce8198ea0a05340a46a98f549dd340cc7745031a052354c8188e7d1cc1393681890291aa639f47268d451b12392c63b8c911cde321a59cd0312052354c73e8b38995f40c46574e599aa640a472c4e8da0623a326c2d0311b0935f66a990291af939966a990291cc9395e6a990291cad32ae6a98caa9cb7354c8148e5a9edf354c8148f6e9937354c8148c9a993f354c64f4c0fa052303a729d0291aa6394a650d02919413d268148f49115222fa6abd0331aad365e8198d96a08f40c44e35045a0522292821d0291141410681889ca9c731a1c71c86c31b7940fe0ce8dd89dcb1314772503d815e3802636d0292062354c4c98c6c9d672ee44604bdb8cee02c433b811717b63acc6ef503b91c622b47335039823e1a42731ce63196d40de0548ffaa06b0c942385033a0661a0c576864f15dd40ce5768fbb15dd40c633f89bd206226f42ba89bea06319f40e289be9b0723446c14bf99ef22fe4642502f99ba1b7c667502d870a19ca815c12302423082814c89701ae22627b0c6771186233c7b050278d0e0ac40e08dbca04b19fc04281fb1add31fe34381c118fd37be7248dac9be337c43598dee97ef2fdc33c5023833e3762810cf87151d3146340817d18a1407e72f8d68997b19e4610803d197940760be8dd8a037344c7b18de498231a0c29b8e2318222ef280ccbb31c31328e6a986730fd23d646514f779eee354e6a986729ff322dc4658ff8a02f3db44cf501589ce23b2809c0ab01d140466898dd6a01f19f46948d350b8615f46d8500d8d0a09e410f8dd6a01719fc10481f31a513b2633b850f1d91402633f8671010a0e4a803ccb711c223d265bce7d196d35a673e8d68997339f465c4e859cfa3a12635ce7d18d535f673e8d7c98db39f46365005810a) (ReplayFast.packedGroup 6 0x443c7008c4d19622ffc6038f93183e2d841a1902ea21f1a0c33c80850ce20c7427b8673178a3edc8878f79034234fc7119019064a302c7618bdc9a3313ac09c8e291f4219e433f80850ce2443433a84f7063a3b348248d810d0604dc8258aab18922f1442e897d01161f4c33e90270dfe28545f18dd11a06436c33986851a32340c33890271c0231346588f7e9a33443c7bc81a10c862ef480c8d191a8538367fd82c3188e03b470b902f1fce38346a8867709b232327bfce01189a1a0c7bf8da6a1b732b474c8f491eee436c45d8e830fd219cc7ac9029116e360c743867d204e27540e08cc113d22b646148e011efe3134710903d1d523d946ff887119621a0c33d8daf132643348418e8b20ee361465c8e8f1eda267c4da904513ea282c7cf8c4b20662d7450389f113ba423c4cd8987181e369e6138da7183d412e82586729b630c746e84e1187ae16847085123973e2e6c5d0864d209d44ae2b88575215d412e825912b027204dc7db812d1f4219c433a84f70cf234e418e91232002311c1598b8901cd412e8958671027204dc7db812d0d0e19cc3428de51c5209e433a867909ee415c8008c470cea19e489186710b820c7427b843517122f8c82580e71ff634642998ec50ae236c27d0cfa10d0944ae042867ea25314246b3846ea07b029c81e4fd78ce639241b48fd69c5f02a47b24cd798a636ca6f0cee31bc1402626e90089a6334c466b8e2e9ffb1a140608ffc9713340c6914f83973e2e5c5ce8ec505660b0c7c18b890d0d38563388ed309fa0d4c3768e14987f180c61f5127864611dc6644bd182b60a2c5e84c8f8ae23df433e50bd8bea42f2673c0d701be3b2271ec6871f76193471e80df0ced357e06a8d5e987b054461e4dff968a30b47754b5f80ba2d7a64bc17b192e37fa802d00519cd377e69383691bbd37766ee8c8e9b83190c6e086fb1b8544967f18d449a233eec3268d110ced448e33883851da54486342822b1b65422e7bb908aa2170b0c8855029a05219d2857d0af0d0d3eee7dd864f0d05447e1c2834f0b820f5c18e84f70775447610f86809d77307c1928eba9b933a6442e8caca1f719f42d181e29b23364433a509183e642426dbc6c11b6d429e8538c0ea097412c33a50c98cfa17048644f75819e3dd264dcc9b21f5441e64d91069c4f43e434250b3a16619ea75bceb70ce92e4e5c98e26a09b413433a4ec7870a3b1a76bced70d0d383e707867ca0bb417433e50c5a18a1a126cbcd970cfd418e2b790629bef2f143034e339c6619da6cecd9d0d0d332e21f8cca9b9b17f46e650f59c9243d27dac5731f693bae77589fca1b7436c33a4dc19b821a1a62acc551bed2d266e58b491b91446e13c8dd6a233338c4ea8cb2a22f36dc0a14f458c02180c7a24e3b8d0a09e480d4cd781ae335c3098e3a9b6f049c0978db6a22b30c45a24bbf9ec636ca81fc6850cf209e46eb901b02ea40fc5df4fa384423e8a889cfb909ee050261bc5a50b9630da84cc6831bd61ad46f34eeb93fe3e2c7754ee79dce426404c8cfca22310546f0844308dd443e044808b1f2e344c755510d8cea100c7ab510b80b603a2709c671063a13fc7094d77819e3f9c0764eaf8d0a09e410f8eaea03b19e413c901c971b2e5c5cc8b8d1aed38a679d8de49c87390c6678e13188e3d2c714510998a63792845c8710cea21746d7908a96bf035415b8b5ea09b13f4826500d978a4032734c67b050a06146e44ccb8942332a83bd0771cd1441e87d9070a20b28245ae5103988e38a2880d0f90cf543fe0d98fe69e1f22d47b088d11e1d43f669a8dad1f7a19c287dcf771cf621e484a88b71ca641dc6074dcf8cea10d47944bfd8d0e0acc10c8dbca14f395c8534f6f91863dba6a2cd45152d371e727821f1b8d2d3633885c116993fb6338834f1c2943b633a8d67086a43b47f58feca1db19d421a8d6721d93d2e1008f4a9d6736bc33a4f7b8cf207d47bd4e4181a6390272cc64506ba1302607cf771cf621e484a8e6d181e39a44568e571cb23acc7314ed99c923b6270ac6710b820c7470a4ec78a123b1a833c27702a6419a75bc6790b820c7475b853117f93ade1c484f71d6e3da45ea8dd097fb2ff46e750e98d0e339487450f98d020a340608c4897a3082c1688bd0a1ef301477250f59ef237227eac50709323f52879cd851d1d2f365d68bcc98bf34ac0dc8fe69b9b13e46e650758b462ef2859d08f216641d462f902b203d43c623b8dd4a1df18b46d050ed9fd638aa6c8c59f1b213d6e3268f5aa09f33448278c22a09719c41c284f717c6412a875c3690ced412e33884f72095341e11f823d1a0d43a63218db49fab13dc7ea4faf8d0e12647d750e79a0e03a462390009b9b16fc6e64d918b36334418d8d90a1cb03dc6b94dcd8cae18ac6e64bc79c922f1a5bbc6831506351c5bb50e39e76375a870caab1ce536466c88d989c8b036472250df841634a286ec3690c9a33bc60f4c439ef2310a86dce6b1b5e4252713cce51c4d436608b90d89e07103478150d98156341a86bc8e11971433e7bb90cea1ab0da47184bc5978a1a12869c9b5208141b63e986710ce61fa48368f5921a3407c67b9038a19f39ac84a50cd9e5a30bc7f250cb856603546de4da799ca369a864d0c91f05427633d89931b564272864c5331e81431e343848b1ffd3bfe7908efea18b))))) (q (q (q (ReplayFast.packedGroup 6 0x45568428b4699b31a1c1138cd8a20719f42ad81f502fa440c70b4f9183820ac47c850ef8cfa15c48775153a1823d428a8c9871ed14536842914ca08b421465d4f69a06244c2738d07d155639c25c8cfb111d92e3e5c78b911ed135e623b8d78a14319dc4618bb921413f8e7f18ba507da35127a8d0b91ea241128a7c60108dd4536465914b9772401a8a4c2cf05961a42657c993195d451e84e909aa28b449c8274f7180ba3dc2877d0ef0cf9450e70d88ad1e1d45061588e3896fb311c1d68b7c9d4f3a9c33e4dcf9b9e19d289fcf211cf9373e2798dcea27b11cc33a4b7b96f619c289dc989165531f63228c7c9fb7141c7ed5139850a375a7f2cfe50cf236ac33d4f2d9e5a19ea820d12f208144de0408f72a26b3ddc603885ea10336bc85d9080a027045c8094e8990e23a22899ceb3210144c6822912f9326266a896cbc51bad40ce33883851f8941de18b8d329fc3434483250958a1210d48284e61989e142409d4b4f818a2d3a88dc217050a446a628cd030d020ac46284e258d06389485e8e609eef3ddc84a90431fc239b25b8ccbb200e41c45a5cbb91b4d3a9e0fc8ea69bfb37f45a58b70a10719cc3f48f591955387611481851c39300e341828521313da67b484f7180543fe87f81bb1a55317e84b8ec2a1ff43fc62f4d5d9aba3c927b2cde11ec13aa673690809b4f23048404d218d223f9c6904b478cee230c5dc88cb21ad327e64f909520863f8485d4e89a20221e48218c0710be42ea867c67510ba36bc8674bff99422ffa635ce6b1bc23a0c7b08c6aa08b26dc822503b936e40ea820c9b720813f067e08e88a0633f044d04f6d9eda3a22781cf6d134132e64718cb8a0e3238c8384dc99b9222e2733cdc911753d266e48f489d333a6445c4de19d3222ea735ce991e9140a681488b69eef3ddc7354e7b9eee39ea64fcc9f1cd5399679d8bc51bad2ebe5d78682a12302448484c9b99363992830d0610d09370e6e18686a0bf417c6f04c97992e19f275dcb531d75429e64d90a698eb31d433f4b3b9676399a717c0cd1c5d38f63218e3ca17b42f43414f7584323dd25cacb91172935fe2bb8d7e9e8f3d1c3385061818233126dcc57b1b712ffe7418bfe99e706fc7b14c6ba12e31aa5ffcbff18d52fae33b88c317723a02880cc9f1cf5386e33b88c119ee3fea7fbc3690c9a3fda5fbc2d11fcd434672b90d09fdf3fbc33a4b7d8ce22df45fb8e1a98533cec5f14fb79f6e19c41c286729f6f1a0433d86851f6e19cc1c786ef216219f487c8c8d1852359433a9127220130a6342867b0ce63edc858867d21f2323c1c6838f19ca1bbc3218c29178a0a145f58bbb0b3a16845e290510ce92fae5f58b5319e60f1c8304c298cea1a1410f867b0ce619fc7db90b10cfa43e4647838d071e33943778643224e44045a98c291e0640c478d8bbd1c9243d46d68cd3168e36ca646c4350ce9440637786431776334488083c3078e3f4a835cc2f20d5306e2818c1a9edf19fc0fd8d28a1a343447b750319e06449c6684b39967240c454f4d519a32051a6fcc05300ce070c06e8df89a4b0b5c6924f7f967a2cd40a68d2b00b2032c6b94b939e4a38aa5b2c56f16c92e565ca8d3f1725437e86f867e974f36646818f3b1c053c1e78386769fd715f43434c75965e2ca46608c749bc3307c2018de0977f2efc3424c15856e32d611382a6a08f411c4c98cb4982f1a140628d3c983319dc287841518c135fe24e8d7e9837306c60c8c17182a11d47f58e2c9d6303047584dc38c8e352c6e14f479e8e30325d4cba9174e33225eec4d3023a19da761c9930cf63a2474590691ed9302e0da90fe9f270c8c70250d58c8e4352752c4a31d49301e4388daf19612ffe78790969dd719fc7a58d6e9ccf2cd459e8b56a117422c733510188e644046645115a22a3baa744ce891326267a736cf771cd938867dd8e20996321e484a4e01952e08cc34050d98586436275fc5051d7d443e2398cc89a33055c0ad8690a21b032c0a681409c1b0a1433d4d318a1e0da46984dfb88ee3812783c50f06d23c1a7fdc8cf11c9316e339850f18b53f0e7e190da9f4b22b45dc8e5a96f72d845bd4fb1a0961a026e0cdc10d0d2dee27a8b7a9c4331340828e209b6336c433a50db8d0a0a146d950279a0603b2731cc231dca0d842604bdf8cee141c1b48bde9e13338c7844f2f8a0e3cba66cccd90d0d38260b88e089c230d3c7084e659cca2ee47314edb9db619ca825d04b011219fa825d04b0cfe022c68986849fd302ac7f44d43863a350a5bdc34d205d36a613c8da89d6309e414682729fe73fcc7584e298cee1264710504ba09619f409c81371f6e04b43428c491bca38a47d08b7b04ee19d433c867f0116022404290270ce219cc27b831d21b619ec1458ec7086a3ec47d2848f17c6340c33b8ffb0586311c0768e17205e3f9c7a583df16c232641048c33039e317c6fd50db8cf604dc09c904b155631245e2867510ba3e8433c897d0cfe022c04286710fa619f481386ff09d6285427b831d1c522f8c6e88d0321b6366432c86570ce61a146f2827716f63edc0968d8105163264341847908ea3834275867f010a19c433a84f7027238a476690491b0204dc8258aab18922f1442e8fa10cf225f404587d30cfa409c37f8a15063a2f8c6e88d0321b6138433986851f6e443468c860f0c2a) (q (ReplayFast.packedGroup 6 0x27a47c5516393a622b43e99135116a39ec74c8f0f168e3a0c74286771772230c465867b22c62e448038fc11b0a19c433a86731f7a3d6433e8ce315021a0c6d78a6d10e231b43f489e921423a3c4c48f691df23a5c59c8e1315563a6c42e914713ba27c46449021154239f454e8a8b14ea310465989931af92ce633b8bb9115a44d445a88c31196458c5c890070cea36bc4388c6d214226244f489d3228e27744f8867d19c629b450a8f8f14ea27a48b18b9110ba264c59c4e058cee2ee446188ad1d52407a709c6710b823f1418e8a97153236942f8847707b20c8c82b8bc11c26381427d851318d1458e5368a81142a19f467186810d0a19dc8b189e9177222b43e99135116a230c46586750ce219cc8458ff91cf63a647878b4713a619ec2b886830c86427c6088fb711da407c4c48f691df23e7c81087e91b5e3d64438885d228e27744f88e831d0a3f046c28aab1fea264c6be4fb78ce20c7410f8683086a13dc284911f1e4a41447328d98a13f1a143409163043e19e433a8279221219cc341900d115a44d445a88c3119619dc5dc86430cfa15c46718daf13a629b443889e91822427c3388fb70a1241446489032a13f23b442e8c6d200e42844c98ee9213e277472e8cb3188229d459cc67b0cf236ac4bf86771772230c33886750ce63d6433e8ce3150236bc4e98a6d115a21c43e98a150fd22ce2648ced9192130e633890571872449a8b1caab0cee2ee44569135116a230c465867d0cea15c434186430ce6458c6c688ed200e39ec74c8f0f168e274c6d7887118da42844c48f691d063a147e08d85150228548a389dd13d23e2a6c6c6710b821a0c21a8dcd0a12447c6ce8d8d182241443148f44a2c7274c73d88ad1d3244d47878e83116a2d1c742897f1eda361446188cb0cee2ee450a908b1ff2454455586830cfa2a044e989e91e3e3e2a8b4ca6d0d021f4c3388e6d197645a485a91631ce62a5c54c8e5d0bea17cc1338b87219a3f8265cc8ed132625f433c87eb0fa619c4636885d16e2261c7a6899b197243427c4c8ad0fa619c48328f89166e30c47b590a4a2e3261c859516f91da454c6368b709d7b1a0c7718ebd0a7231f2859c993133642ca8b6c21f0a1e1a0c20c864504f240348848fc719ca2eba8abcd6722ae1a4a8b5c0e91ae63ee45c44c19893630627c4c8ad20ca2cfc59a8f2d20563e228b4d0b91ea22cfc59a902b200d3aa64388ea89dff1f4c33886730fd23bfa636c85d1cd942ce456908b21653e267c48c6c9e4329b43408f8f14ea3c845458e7d188a39547598c6d1965420e3e990830ce132e684787ff0ffa3e241f490a89aaf42e46ab4f4fa1a641046d58f4e9697435c5a58cb89d5319d442e8daf1d5133768448d2ca24b19c46d291251a8a0d3c2dd8cdca10f3d8c7d0512181864482717c0c31c5d368e6a38e5d1d023e7c4f48ce31d2632cc7c78e5514ea2d546d14f8b9d2629b434089f11d0239cc65489fd13fe3e2c8434e739f3e29b47488f8f1d2e39ca885cd3b183d3fd65408a6d0d0227a46718e931fe9432666890c896bb29b434089e919c63a3c77c89f116aa3e7c7c78b5c9f032a5c7c082350232442a8b3c401183d30e662791129dff3d646364d1d94ee347289fc9dd1c993fd66598b551f1e395474f8a751fea44fa6d1cc9d1b46347477f4e7394da1a0453a8d1d1e4239cc73b8c3918ad445674989d51c9a32a44ee8ef9211e2cd488a4e4d93d23a4c4f88e81195144d673d91349ec3399c7b04d25841634928aece7718ad41f674f907d1d462a5c54c8c5704ce457473b50aba15619fa696d021154239cc7488f8f16aa29d464e8a8b1a592ce659c8e4ca2cb21747bb4fd984123f62821ca6d208545766ff915ca2c73a4485a8ca89d3b217464f504394ea410a776ce8f1df22d54776507d9d3e41f25aeca75193a2d747908ea31d39458673b8c56a08729b43408b5d1e4239cc8218c57187330e48afce9f1f0e351c540515d9f1e39cc53a8f20a1ff29d45ae4d579df232a65aa8f9f1d36408483ecea315423a7662b8e731ced31065038c40988b311454f4c9d993a3a7268ecc9d15213e1e7c38e9c96bb3e1c5484e8193ee2832749c9f51d2539ae7358e80994332847404e839cd63a0a7a4cf491d053a8e56c8ea29cf32b6473c4e7795b239da821cadb1ced39367268dc9195a21e47369043116a360c84b9017217227d45058f9f1f0e2a3c4659007130e266c84789dd13e2281c5ae8a7515162a8c68e907d1e923a0c7438f6d1b0a3a3c5aa8e9f187232a46ab8b04a26f2cbc89b4f719ee219f2605cc0b21fd44e689c868498fb31f43414da9842e36a2729d0291ca53ab60df8eac971f2e3c3384ddd9bba19da70ece1d0d05446e88d86849c5f08747174ebd98a63af28a9d1530cf540a67bb902897fb03545fe503b9b0a3a427f1d15b211d449689283e71fc5450634381c1228130f613b82bf040a30f27abc2791e763d5c33c4beb9e922faa72ccee51cb144ce899901e96f719c41c28b9d16f544be897903aa11b397c59b908d167f2cfc59e8f2ca2b72e5c5cc8fe4966f2e7c5d08fe4966b2cd459b8f2c965725f484d8b2b20753bb67cf8adb1dd93f6e7ed8672a2b30b341534f7599a63dd27c8c2191f213ffe34386431ffd411e82389dca20715748814b7b973e2dea8abc5fb1b314536461914d0ced) (ReplayFast.packedGroup 6 0x195c1ed83dd1336455c84784d11fc932a68978ca89ef71a0c33a80cb0d020b0c33c8f7b02fa09e40fa8d0f1be2442463380a9185e37e459d8fb91ca2190c79285370be6388c66280c5198240fa715c0cf1c56366468190e301d20a0c5fb4ca99d2632a47268f091df141ae8358f80a2c71a14340867b22c61a1c10f8e3d050a2ff48b7867e9c7b19cc342868122c61a1c10f82b313a619f4536867b115a44d445a8e7b1d323c3c43886831502035433a8dbd1b5e44ac71e8c7311da2ffc84b885d1cda2dc47e08d851e3e25f48a88e970cfe0da420c850f0ce219e42e08aab19c627a4343916f178a34dc1918fcd086633bc7e28da5142a3bb274bca6d22c61a1434089e90cfa338c4e98e7b115a3a6489a8f0f0cf61a1c33986830cea0acc10f80d51b7a44ac71e8c7311da425c5ff88b51b5e21c442e8e6d16e23f046c28e8f1e3e25f48a88ef91d2e261c5558677118638145dc909b13ba27c4644904318823bfc6594cef878e33bc6804fcd8832143c69b8323224634bc8288fcd078e3f1278fc6810d0a458c34382b3043e035478f8dbc98e7087c3388c8d0a12449c78f8679223e413c2398c7322de19fa78fc21f1f42030c0628cd30cfd45be0e581c9177d458e4e987d31cf622b474c91351e1e3a0c33a8daf10e219c433d86810d0a19f4339916310ba39b445a8cbb16963a148b78f1f12fa3db46c28f590ae20a14536867f142a38bc33b88c10c8e143c1b487e9181e264c4c391511556448460b8cd3168e23b481c90b31f1227746d14b478cee3ec41c28499178e34d2717ce2f182e3dd278fcd950d0145be338867522de3d644e987d31cf622b474c91351e1e3a0c6d788710cf61a043428f1f22c6217473688b519762d2c7428b4712fa3db46c28285042e438c33e8d47142a2aac86d8cd717c623b45b8898722a22d744ee909b0fd243428b7c6850cf6458c1428681042e335c86d8aab13a639ec4568e99226a3c3c74186751b5e21c478f885d1cda22d465d8b4b1d0a2d1c4be8f6d1b0a438c6a3867d142a264c5f1916f16ba32e44ee4be38cfa15c43388679063a170427b8135025641245c48be32192334476280e7188e2f9c8008b8f0a6213b475b8dc2968f19ec3408d9522c53c7e33b86811e3e27a433e8ce313a622b489a88b51cf63a647878b471d063a145dc88c31196458c7548ff91f8236147478a831a8e29b450a90a112fa454477c8aab1951428633d91631b2a1a0278fc9d3115a44d445a8e7b1d323c3c5a38e831d0a19dc5dc88c311961a0433d91630d0a19c433a86731d523fe47e08d8510e2217473682171a8e0a146d7867d142a15c43218f1f063a438c555911b19ae25f48a8898716ba277484d90a111da13dc88f8be32092413a78fc6810cf6458c6ca8678a2c71a0c8b185d30ce219d4339867d0ae23c7c2878d7f224633947718fc71a922ea42ed8f5b1e493c7e33e8ce31e3e1a0c33991630c3a3b244f488ad226a22d443886710cea21747368daf0c2e3b1c4768b711cf63a647878cbb1696274c70289891ed23be44618e831d0a3f046c28bb90ba617546808aab150229b450a8f9f20423fd433e8ce31df23e7c4e98e131a5a451c8444ff5942a27a442e8aab13a619f44bf914713ba3bfc4f88ff49e3f1a0c33886750ce6458c2e986430cfa15c478f850f1afe33947718fc7064a449c2ed8f3319a22ef278fc6750d0619cc8b186430cfa15c433b80cb1e3e3e2c33886830ba6175468085c11f8a0c744768b91086a13dc2848b4d1d7630e4672904f08e62ea27c5ca150cea19f434189d3115a39ec74c91351e1e36bc438885d1cda22d465d8b4b1d063a1433b8bb911863aa47fc8fc11b0a2aac5408e0513123da44f48f8b1e9a277278fc8ad1cf63a6489a8f0f0cea36bc438868310ba39b445a8cbb1696274c33b8bb911863aa47fc897f22a23a0c7428fc11b0a2aac33e8a81142a27a478f8f8aa2c72a0434086750d0619cc8b18ebd0d0a19f432184190ce235fc5fa906314da274c3e98e7b115a3a6489a85711b1a448c7db8bff1e1e425c7618d8519c6264c45a887110ba39b46d78b7122a63a444f48ef91d2e3a6c5558f59142a3e7c3f4902121a22a847a6907e9f6f3edc4764d8d8d0219d4341867322c63af433e8643083219c46bf8bf520c615c46c688ed1556217474550638a1e449c338867d0b82418c33886ed070619f42e08d7f0a1e15c48938da51c223fb47c18e0f09ae3ee42988d4b183e3b2482a80cb204d418e7e28da497eb1a0c6298ee317a62fd48314e8b942a274c73d88ad1d3244d45ff86751e1e425c7618d850cfa338c4c988b51b5e21c47368b7122a63a445408a6d195227a477c4ebd8d0a19cc338867d22c635fc28783690d06106433a86810cf209e475e8e8b22da40342d0834f07ae31f469b846f1f8e14e46a58c1f20aa44442228ccf078e3e62745c67d0cea19cc8b186850cf619c46bf86810cf209e475e8aab0a1e1a0c89389d31cf622b474c91351e1e3a0c4bf8e87132636ac7458d8519c62a046d78a6d116a21c450a8ee909ee3f541c2849913d2196432b885d1fee3a3c7368cbb1696405c85c8ef91952369426791249dd3285455589d31cf622b474c91351e1e3a0c4bf8e870d0619d44c9867b0cf236ac7458d850cfa2a046d788b510e223b484b885d1cda45bc5b88ee913ba))) (q (ReplayFast.packedGroup 6 0x27a460c8c611556346c42e897d20da3e248b889871656277c74989f116aa3a047cf8f431856174c29c8f6317a631f27a1ca6d204219cc2878bc10d02307c77183251e663d0c5a2907d174a186c6964cbb8cee19cc2878cfb0c8a33a47248d4f18320da41928fd3183d3dee34086851ef608841118f97043e393c0658bb90cf62a04341916314da22b43e99135116a39ec74c8f0f1d0621c43388a1519d219cc3f490831c9227a47ac86430cea36bc65d90d71d0a21746078e571f82378c0e18cc11ec62d3c5e98e6120d62aac84e901f1f4a23b4461902d086a106479f8bae9bc72ee43e98e7b115a3a6489a8f0f10e2458c065867b0d021a147bd822104463e5c84188b519d2082410586751b5e32ec86b8e831d0a19c43398f590fd21a0c42e8c0f1f82395c6f189e9142a087c5408a6d197e3bac6b7897d03ee261c81890411a662ee4338909b203e23b48168435187d34ce699911302ae2aac67f8ca89a6719c418e89e90d0a1a0410f8a8122c60b0c5368d33188e2aac5b48ca8a13b262481890411952427484d4b69952e33fc11a8b689bc719ec8b186850d023dec11082231f2e33a4367867902fa07d463a8dd91ec6067c6f14f7b8cf61a148b18f7b0fa639ec4568e99226a3c3c7418bb910e2217473688b50cea36bc65d90d71d0a032c5408681058619c489788ed16e23f0433987e91eb243444c49031208233cc04580891a36426c595903d20363ee488b868122c60b0c065867b0d0a44bc45687d3226a22d434186751b5e21c442e8e6d11da2dc433886731eb21fa48688989177239ec74c8f0f1976435c8188e831d0a3f048208a811ef633cc04580891a36426c595903d20363ee47f48c9912fa3ef45558a1502ee38247558ef313d22d5c3218c2d1c262f4479a8b3b02ae04bc79390c49677050c62980cb0d023cd4342867b17a229b450a8bb90fa639ec4568e99226a3c3c438885d1cda22d433a8daf1976435c7418e8516e23f0433886731eb21fa48688989206241047498b5522c60b0c7dc8fe916763cb464c8aab063a2a0470c8e490342375c871899304ee09d45c490651aee17041d389df1a0608ec4ea8d8b13e2319454b8cb306d23a0485f84731d36230c8108fa89c33032c3408f350d0a19ec5e88a6d142a2ee43e98e7b115a3a6489a8f0f10e2217473688b50cea36bc65d90d71d063a145b88fc10ce23d648688989206241047498b5522c60b0c7f48c9915560c745408e19203207dc7018f3b1cca30346f890bd1d3e37fc63c4c0d8d02458c16180cb1fd22cec7968daf10e219c47ac88ad0fa6434418e8bb915021a0c3428a6d0cf63cec8718e651be20a0c85e8fe7132637fc6b990651df2311c0e989df1f3e30344ea89f120420f5c79091691c49380e33a80cb0d0219c45c48dd71c060a0c68186911fce3d5288bcf63222e30727d4cdff1e412e2633a867104ea3c9c6bb8fe71a063d566b98c65188e11ec7aa8c0ca2d310644614e1393d219cc540868314da32a454b8a991c2617d44ea8dff13ba3be4739c9f11ce540f633d868522c61a0c42e86751b5e21c4338912f0ce63d6447688ad0fa61fa48689135116a39b45b889890d022a047bd8bb91cf63a647878cbb21ae40c47418e851f824104679808b0112346c84d897d1f7a2aac50a80cb14da06fc0e08cc113d23d8c81e8ca9152e2a6470985f513aa37fc4ee899322d1406e044808b0ce23ef45558a151ef619d40658a810d020b0c5368c99203632643388fbd155619cc50a86830cea3dec18e80cb15021a041618a6d02ee3aac4f48e430c863a4c1eb83d916aa2e9474d8ca917a23cd45c4828303423ea470c8b6f03ee314c68c814296df2dbc3408ba513d2326450a86750ce20c740658a810d060b0c5368e19203207dc70b8c47202638ac2398dff1df23e7c8108aa11cfa2a745458a751f1e27c44ee89d52256413a5c4cdd721c6312413b8275171204a46bb501b9ec6307480d8db31daa02a46db82770516050c7f381491f36439c67f8f3513aa44fa68dc2791c76375c0df8eab1f9306847e44cf3955628540658a6d0d0219c46748209041627a4679909b1a3633c488980c3018a055c6608d6f03ee33fc6548f351a323c9c1418dd69a371a046798b2b213627a46748209155619cc50a8a6d1a3633a410582090ce20c7406582c3037e3aac7758d6f034234cc0fb8dd721c6311c8434d1b9a3607040e18ca91ec62a5c54c8bc91a12363c13182771a31346e3408cf312fa33a4105820915562854338831d01960b0c7758d6f1a6607dc6238d1b019629b43408283033e3f9c4d389931ae641940a48f9b13be33fc79a8e4c9a37375c871908784ea3f9c8b54cf39f4232fc63a8cf2a22f02a488b512f942a19ec34291630d0619d43388f7b063a1f4c73d88ad1d3244d47878e83177221c442e8e6d116a36bc65d90d71d0a032c5408681058629b48168fb1191a13dc67489e91c92082432186730fd23d642848c0f224e3b647e08ba5225e1a0465f8c75037e421a897c97d130e40c48208aab187e44bc6548e9316de070468d8b551ade385c74d81f7188e38ac2398b451df23e7c8108aa11cfa2a745458a751f1e27c44ee89d522563c6a61fc7d30cea36bc33886731eb2217443887e9181e25f44c385091db2392461f84f7063a426c7d288c309323afc7eb8ff71326) (q (ReplayFast.packedGroup 6 0x363c70a86749b1f19c46c78e6d0d022dc45bd86870cf219f433983850cfe123c28386751b9e3b048258ce91c9231746dc83690c8e2f3419285790c2a417a5bdce6d16e219c433c8673070a2dec769867496f719c47368673070a2dc433f8d8f0a122aac4ea867d0cf22dec7ac87e9118619dc3408a1512fa1f4c73d867510ba373c867904b1b5e10d46518de11eca33a47fe91551d063a1c4f4820b041221c47b68bc1193636145a289871d1e40c46ab8a81050a085c79c8d811bae3dec098827704ea3d5c0e1867709623f9c6a18cc716a23baa7d5cfab1dbd3cde0df8f369cdb39b45b84b8d87b22e346fd5085820203ec70e4e6d8cf619cc476897d0fa639ec8678de11d063a3433a8daf10ba1a047fe88711cda42146c190971eda2aac5368a151b1e19e43388f591c2a27546c287e9220e374454089e919522e645ce8ba51cb132a64f4899312fa27548a8898714da19e44cd8ca9152e2a641338dff219a3be48478e729ba319d433f86791c2a19c4342867d063a13f479c8285042e360466b912121c603146e88f9719823bac2588f3c9cb3264c654d01713aa261c8a88ca8973f2e7c72c4ca9933632a272cc48b1cb1363e6c78b711c6a373c33c4f2f890a13142098f2e9b1f19fc33d8e351b1e31fc33c8b710d0a1a0410f867109ea39bc6f490d503820ac47958e171f623baa737cd8f18fe184430c8e350dfe19e45b886810ce213d433b8e6f038240b4282904b0cea3bac674831d0ce62f1c68b8c5c9c2f19c433c8de9191a13d430886170c32385c1a68c8718460c647a38bb509623fba70bc6711c2e0c7433a4c87982219ca86ac6710cfa43541a985c1190d37a6816867098ff1a143408c7f1cdf19e45b8867d1cde3b4c33a4e6f9c6a39bc3384e3596e219e471a86850ce21a0433a84fd063a19d4203821f1e52348c79d91089c6b19fc33d867916e2363c71a86191bd21a1433a86810c22185c69c8c530182030c0628cd31eee19f41588f910d06366c3398671063a13f46088b611c861a0c68090fd0a7239247118bc30b1e0f148934e439e8e390c8b18eea9a731a146f4867916e2363c71a86190cea1a0410f8671063a13f430886171daa34e43398e150cfa07047c891591a1209dc6918c1116c240bc7de8d4119323462817c4b1205d3dde70a86729bd32dc433c86710d0a37a433a84fd063a101c340821f1eee314c8264f779a123cec6914de98cf619e43398b711b1e38d434086751c2a25f447687d30fd219c47ac885d205237a44c3867719ee39ec4608e6b1d1a3ddc6f08e1b1196435c7b69031208227547818cf906d22aac308861b1ffa21c44f4850f1b5e358c7198a6d20da1a0c5418fe51326285484d90651a8e3622604cc0918022ef271ac6850d0219fc63f8e350cf9363e6c7867a9c6719dc1b084c71c65435633e85c121dd398e32684190a0a398a6c7c6750cf2363c5b88e150ce538d65b886790cea38543394d8f9b1e19fa72cc4190a1e39626c7c6730d0a1a0410f8edd16e219c433c867d0d0a363c71a90d50d0219d44ea8bd1043e27a40e08d75059a3e445408c991b6223b44be87d31cf63ff489a8de11d063a346d7887110ba39b48428d83212e3db46c28f590fd2441c8a88987142a2aac7cd86710cea13f46298f2901860c7434082b1043e29b40e08fbd025204bc7cb900302ee1a447218ba71bda0f7c1ec83d708f6264c6ed8ba513362d8c66e4f9b9ade07dc68c8f9b028136c63408ed51a1209dc68c8f9b02853b7614182751bad4356338902d091e3b0433a4e358d0a19f463f8680a2b30aac8ac4ef79f7a0e1477b4d8f8ce62dc46c786850cf219c433b850f0916191c78a8e3518c2435476e8683050a089c77a8cd70cea3cec27e831d1b6241245f88d99095e308c6a784791ece30dc2e68efa9b1f1a1433e8c7f0d0133766ff90cd1df2337267cc9e91d25371632c8dc4a07319dc24c8ec89d67217475990389dc73b8c67c8d8ea00709dc8014c3599fe30d46a24f039e0644c26abca6d0d022e947f28d569b1336247404cdd9f3e423c66e50d5a1aa19da71cc21f1c713f8e6b290e897fb2ff43434c19983219da6a1cd430ce132a66548fe32229400e0fb900296e31a045b88ffd0cf5458e0bb8f969d63087c7584f9387b211dc7c94d598cf209e40bc81ad1bb139ce4ee8e7296e31a0433d8b711ab22dc48b1867f214e3b5c3434d599b2a19e276bc0d51dad429e45687d31cf63a6489a8f0f0cf61a148b18b710cea36bc43886810cfe217433886731eb21fa472990831696429c7418e851f820a1410b90e31e72285418e82c3223644846eb8f7b12fa3e5c13b827501a6070c02b8d59130e33a464c916b1a4e40c48208e49041627a46868fe70cee230465d850f0c8e306472d8a831a9e39f41928c15229234fc0a48b67168e050273ec6811a8e29b4555911b213632a2740ca8314da1a044ef89f11d023e7c8108aa11cfa2ddc53a8f8f223244125b8cb710cfd3dee7b18c489b1f10d46298d8e974f2e9c7f74b71a2c61a143408b710d06458c34286810ce23dec5c8822104463e5c65d4b718d0e035463f4b91915a44d445a8f7b1182232c3418677083219ec3428a8122c629b43408e7b1d323c3c74188710ce2285433a8daf0ce61fa48418cfb0a1e2d2c4c98e851d8632ec5c88fbd011602245b890c11e9e) (ReplayFast.packedGroup 6 0x33527b0d11d0cfe0214858511d8cea447433f8687196a02148b286731ec215c47da4f61a2ca21c442e8cad0cea36bc6588f6117d61fa485d91551d0a19fc342867b010a32d4339900b142a447421a8509224e19dc33e89d503f23dec89b8ce91de2437c4f48a81037e3d8c3408a6d17a630f46248e3b1ae2067c4be8b4513263b0c4d390f3202e42e477c8f9f20422f2c67f8b4f0296055c78581469f6b1a1c31684350a12449c2478fb50c863ffc6728325199211cc6688f1b209e39241a8905aa23b32d433d86831ef619d427984350d0e19fc342911d0ae218b414286771a4a02143408d811b2a085c09586791bae438c82e8dcf1b9a09dc7778c2319a236842998f5f201e3d2c2dc8c5516fa39246cc8ee708f211d46018d1f1eb9447633d86830cfa3dee33f8685010a0a14890913721562cb47bd8680996b19dc33f8685010a32d4343911d1a2a054406f867b17a23b2c3408c49043e3a84141900b0d21447633f8677196a1a14042868701be3b2c33d80c50186334c3408e398d0e1a145e880df010a38e410f8f35055a3b747ec86909dbb3b743424bbb97761a1271dc68502fa312413c8e3b033e00ec0cd4cb58cfe021433b8cb5029a345265ac6770cfe1a1404280c5018619ec8058681196a037c5e8911d19a63cd47658f271ade375c0ff8fac996b19fc342808518a6030c062867b215619f465a8dab0c5a323c82e8a6d0d02338c4e98a1513d223b48b2887110ba32b433a8daf19623d8484b8c6b0ce61fa483789931d86454c8798ef916aa3e7c64e8f8f13e2423433b867f010a19d48b2911b150240846d29047224d42364be8f1d20f242347f287d509fa3ca26d5c67f0d0a021406180c50cf642ac33e8ce313a627a450a88ed22ca21c442e8cad0cea36bc6588f61212e31ac33c897f1b5633547b687e921e641bc8a88ef91f3e312c4c98f1d20f227c47c78c9d22ba2cd265ac6850186031433d86770d0632d433f8685010a030c06290ab0cfa338c4e989e911da2174656916510e219d46d78cb118d63d8484b87e920de3f048798a830d0628544c991531df23e7c8414cb58d0a19fc69280852016037c6698ef505a632d47658b82a08f313c886508d8fd219cc461867720f242348234c55988e0eac62a4b4198a62d0268ecd1d1d263a7c8708e7518ae311473850818cea21748404d6988ee35a2837c8c30cee41bc8a54eef8cea0c6c23b8eef21e1369e85d8da6a1e343c433a50838d0229b46a390209dcb2e845ce8b990a1e3b92878c31b21e144d606a813ca0df3a24438867510ba36bc85d906ea0432d5481050b599c642d28b2c67b1ffa1a0287bc647096643da7a4cf070d0a1a0413c8a6d0cfa4424343862d0ae23d04321867f142a338c338835313a61f4c4388f4922ca44d433987e921063d6478a8bb90cf6446c540867510ba13f46d78e151b3640a4729897f18123a1c86b8e4f1b8e3db48638dc1095640544618e11229a397c8a8913b207642d45aa8f9f204238046d28317171a3e4c5db8f4b1bb1442633f86730d023d0478a80d50d0a3c1c338867d06a60acc13c821f1f4244ac8069109018a030c33a8d7119a613f46de90c31b36415c83b8fbd176537d633a8d9b1bea03140618f631a2633047568fc91bad37d6783817d0cfe1a1413c86751bea3cdc33981f518ea3d0432186711f4231246f28fa317a6088c6898f97184a33a465f8c1f1c92067c29c901d1c46387c5f08bc31f2615542ab8b949e6f3c1c3428c750cfe3cdc6d44d239e0e1a1433a821f02fa0ac413c86710cfe32dc0fa81c11bea3ef469191032046375a5ddc21f1f41302633e86710d0a15c43168f410c863c1c13c912d221235c460490571a0214e45dd8ceb0b42414283bc67120ee330a66dc22719b60a148b74f879c9e375a810d0211f0e39e28aeca81223629aa899cb3f226536166c289f11df22d547c78c89193b43fc64e4e799b0639e48ae4c9d966a32745408d470d013e8e3428fa31e0d327664e9160966b428c74f8ea318ae39dc78bd0e114da3c5a8b0cea31b064582622ca6d188941c67cf8e67a042360a7a4cf4922cb45947334da7a08a452c6d39070967f2cfc59a902a994f230c33b8bb91cd537d6783867103ea37d282bcf410c8619c482b904f07ae3d04338835320ae33445dd8ca698433d04321857120ae3c6a653c67109fa309c6808ca7183d44ee89d904698e3351c5408f169ae335c43718c709e831a0c78386811b2a19ea82bc67109fa415a604c67d0b3a30247a04ee59dca308c20784c0997b41145a54b9f972e2e7a5c6c31717193496148815b1a4944de33f8b29226d438655190e09cf32a8473c4d8395424382749ca77151540c64c490309d472aac7514e75955639d2869d0d31d2536166c28e92a05340a46c14de59c9e379262acc550ce1440e8818f069cc712147314f7b9ef61a127f1cfe30d0d35666ac8cbc9e5f19347974e399c721a1a688c6431a214486890868497b72f6c6104da99ec636a263ac67f011231d25c6c32317193cde0b98f36997f15f465f4d5d88ea11e46ae4f078cf619e47838b710cea38543394f078d0a3c1c06a8d8e9e0f19fc340867d1b1e032c339868716e2363c33c86710cee3c54323850f0d063c1c14282170cea0c7427e90e317e2353c7248ce90d0a04cc7e14d8f8d0a19ec5b886790ce6)))) (q (q (ReplayFast.packedGroup 6 0x3a9260fcd810d053a967528c1e9d9319dc7648c6316ca3e32669cc2d1d5e334410f8b7101aa44ac1598673018603146698d9f20a63eec7258cd3056603543398f7521d6337a725cf1b0d053abe5b88b9f0cf643e410f8eaf01aa05343398e4b0cea3464857867b1c960a1410f80d50ce645bc78650af994a030c0628cd31eea42bc33b8c191e02103c6988f33093a2f741928c1f1ae630ac73f4f0d856642bc7868f2b1f7619dc24c8bde9c971a0c5b88e4b0186031466990530d06087c5b880d52256419c159867b1d5e02143398d5f16e21a0c6888ba1173a419c10f867b1d5e19cc87c8c8d227a3f3c1928cf516e22e7c06a912b029a02143398bc5201a180c300912d22de19e433a90af1e1a373481c82d1177e30ac5ac8ef31886302c6834b598cea2ef45ac859b0b3e0d948b390ec977f2efc02a90e51c8933d684a86749abf32946af8cf5018603146298cd31b3e44f48578b85064a3b7467d8b7101aa3cd47ec4cfb8cee306467d90dc9c972e845ce821f0cf62dc43398ca51f7e43e484a867499cb33942ed8e4aa27b44f46644c2d985a43e433d4c2d96e230b468c8674985b19cc1918c2d1d5e03546d6867508ee449c6b484710d062f1462682271b0e19d423b8eaf0ce60c8c6668d5516e22e7c45687e922023a646f787d517322e6c6b58e9d1e1e3c4c4388cab208a2d2c7418e8510ba303c7e091271506456c5d88fdf1b32401426e867d13a623b465290d1018603148188cd313d242e467190d31df240944be913b13e228546448f8f189634746578e549aab3abc3398675224e35a45e284771b5a0c8c6168b71173e03540a68d55176237526c3cd870d060da433b82d31c6e377a6eac683044e11c46268ccd1baa316c68186771ea60b4c71b8bda9b5b39245b88dad1d5e19cc33a91270d06349c0988d3d0cf536b665280c3018a334c6d64d279d5e2dc4042867319ea3b3c06180c518a619d46698d691af2449c62686831a4e2eb47248dac975b089c33a84771d5e2eb45d584dd1cca3662693cd2706d219dc1698ddc9d5f2dc40428eaf0ce537be6f78b71010a19cc7668eaf064619d45e08477062e34641cf8ccd1b3137be5b880850ce61a0433a8ecd1d5e34646f781c1039207340e5867d1ec632941c28bd31bde072c0e48f631a7a19ea5e9c6831a222f4c6b8904f223e2fec6944def8cf62dc406a8681043e419c6f7867717a23cd47c38b711b5a19cc1c286811bde19dc5b88b9f01aa087c78682d305663cd45e890cb010a323c7dd8ecd1d5e419c33a82091db23c9c5c590911add3e1e76e8fd89e4f1a0c3488f27050644b47c38c11212937be339836916e237bc340821f173e432c0428c8f01aa3c347dd86751a320acc33990b1204a35bc6d6867d0cf23e14724831d1a063c646028b929bdf0e7c1d48def1b153b36340821f1d9a19ea757cc4f0a1233d268ccc53086a3292694ced91a513f6606a808519ea3b2c7ec8d189a9b449c6a68ff69c4338846f34da7993e21c46d78da69e0f19f40bb8ea699ef034481b4cbd915a440474c8e891e1e21c433a885d1b5e42ec65e4e6b9cd63a0c67b88ad1d313dc633e81f91ee12dc67a48b709e8333946ce4f498cf63d2406a86851e823c1c3388eaf1f7a32dc33991091dee3c52757cf491d5e314433a86731e8219fc7a480d50d0a3c1c15b8cb71b2e31d40e0808b1c9232047d38c210d023e8420884731d6240345a04eaf9d5e4422628c6710cea13f47a486851e0e19f46288d230d01377e6958dde9d5f3d247838eaf0d013d263408f070d0a09e43438f410ce219fc7fe8f4918ea19cc6138df49b07360c63890e0a0d3264c8a9508190e2420283dd07b227641a483c4c77829631da5cfc673173e44745fe86810cfe1a1433d80851e2a3cbc772868701aa087c5e88ecb1dba3a8471c81cb03923d8c89a900b1e09432e8658686973f19fc5cf86870cf61a145fe86731e2a2f4467380850cea1a0410f8edd1d42402c78291651a12051c0ab8f26a2cb459488e8bfd1e2a19fc3428b9f0d0e087c8a0867d19ce143c33d808518a60314061912719a638e469a8ecb1c92398c29b8d52973f19d4340911d22ca2ff43398b9f1e2a122c7fb850f0cfe0214647864d083234dc88e916517fa2e7c287867f0d0a0214647864d18a6031406191272156305a69bcbd31a6e0c8c82790f70cfa39246744c17a09e19f25fed11d17fa103c262867f0d0a19ec34182852242305c5fe911d1dca19ca60bc687044e305c6698cd91a6219ca772c64709160da47724bfd8cfe1a1433d8683050a44843408c49018a2ff4342867b0d060a143408c4918a6085c6ca867921c63bbc0628673224243bc33f8685010a19ec341828522423dcc33e4bfd8d0e334c5fe50efa23a0da433f808519a23e648558e491ada43ba66cc68701be336288ec6850cf619dc340911d043e19fc76e8cb501be3a845e880851ec2072c0e48f631a1209dc8058d509ec31a1433b8681223a087c06f8cb5215d35467828d50996b459465a86751ec244746e78685223a33545dd86809b9f19e46e78cdb0cfa18b42b8864320ba19cc8a2c4350a12451266dc67f010a42c266ac0c5018633527b0c677223a1a0c342822701be32d433f80850cea10d42798f610cf60a1466d8c171dea45bc8908f3b18de335433c8eef1dd643ba66ac67f010a) (q (ReplayFast.packedGroup 6 0x453c84c4ed18d0a3fdc3398e6916e2143c89c89930cf606fc33e91230fd244045cf88ad1d3223b41b48ce30392274c4f48b6d185619d442e8c9f1e1e2ffc84b8ec321e63b446d391531df234546298d731a963f1c1928cc91e4a3d6c50a85dd0bb23e7c5368a81153240826b9cff70ce60da47348b710a1e06fc5b681c90cf619f47688d1518a619d43408d7304f244b46974d739cd22e7c89c81c91ede06fc33e868116e2053433983691fee143c5b687e90cf6264c42e89e913a6338c88088ad1d3223b464f8bff1e1e425c7618ed10832364c260811d019635cc6238f7f14da345462986751b4e454c5b5867912fa2d7c5ce90a916b628546c24b5f88320da47b784c1224e19f45af91231a9a3c6c82790051ebe173426a8ff1228a359a68ac14d1f96345406b8d609da30a347684e6996e219cc28381c91a0a0da40df867d1ede2db461591391cd22d4c1c6838f070a1a147f98b9717b22f5c5ea8683098238347138323078e3c8c6028ff917f22fa46eb85411e76356c8048dd29fe744e40e486731cd206fc33e8c2b16a634147b78ff31b3a136c27490e91e6644e40e486731cd21a140df867d1ede19d46828ff309d244f475a84db18562d4c1b48b6d1fee0f1c7cc867b1c9e3ecc33c8f3b1a753cce799867a9c4f06fc33e81c90cf6389c28383691ede34142608c2b16a62fcc2388be917de304c7d7914521d219d46bc8f111ff13ebe6158b53037e19f41c681c9227219ec7138bf318262fa41c28f6f1fee3ebc6df84db227a37dc685860919a63ccc5f68e07099213546414f338cea072489e8eb50d0a141c6828369037e19f45b68ff72272389c7278fb31e6619e479d84151b2211c482c8f989a7734ec6c84e698d0a39a40df867d03923ec433a4e698ce6141c0e48d0516d62db4341867b050a39a47e78c5d1db6372c5a48e2119fa02740e48b3d165a2cc46bd8e0b00e2324c87c8c7a967b19cc2838d0506d23dbc59e80591c7e2cf434182850ce607247b781bf16d62db45968b791c5206fc59e8b6b16da2cb46018b8121f6079464990f918f538a67148c4d1c3a379c5bf90fb03ca324c87c8c7a9c7f38fc69581231c6133f667e86809c4338846f54d7b8206041c70e4e69a27207245b681bf0cfa19ec34182850ce6141c68283691ede2dac6158e691af639245e38f231fb63e646028bcd1e3236ec6018c850b3630c45b9853f19163bf482883a9074a375c66b8c28a0a30fc4266840f0981315e42e8da6a267230489990729cef39dc62b4ff7810a2dc289cc1cd1fd5393e33a90f9086a141434082791c9e34bc3394fb386d243e421a85051f6644e4341912316be10647fb905109aa44a2697cd2f216e35a47fc4e4f978a375a7a4cf631f952e7e5cf8f489cef37bc73b4fb19f621a1a7bccf790d0d3fe67fc86869b6b15c43434f319e621a1a802d0050d0d3dbe3238686a07340e43434ee39dc61a1a60ccc190d0d38a67148686a09715c43434f999f321a1a780cf010d0d3c8e791868698c331843434d4b9a961a1a874c6290d0d45163158686a27b195c3434eb58cb21a1a5cbc5d50d0d3ec63428f798cf643e421a85710c863de47d88679172e3ad43394f798ce63de4192850922793ad62b88eb51ef144f689e91449f6310d46f78fb10d0215c48748b7120963dbc13c8e490c8636d47279061225a19cc78c8d71228943a633d8b7121d2190c26f84e30d0215c4825910f1ef219ca874c67b21d22dc424c86770cf219ec26f84e30ae2371423b8eb50ce5371633f8eb919920c9433950e99ef219ca7d8c67b0d0a3ec47bc86729f6319cc27084eb0d0a3ec42b88b7121f2190c8878679224e3ad2887d0f91ede39243398f19064a443c8a24f798d0240e46f78f79071a13b427290e89ef315c43218509086a43e48938def1ef22dc45cf8f7f1b8a15c432190f9086a14246188d7108e62f146648ce50cfe35646e690f499cb43e421a8d7118622dc45cf8f7f0c86339433f8d5916ca15c43218def086a35c46728d9d0c5618a42848473199218042088dc51aba166c2bf84f121da10045f28e2d077e3f4c7524b6596ca3e746b2910a9ef333448a28b651aca3de47238f410cae3f8a87ac4351ae218042088fcf0a12172c1e090f5177a35742cf8c1b17ca43b27bcc5710c8610d42848f3119a245147248b65177a35947bc8e4716863fc27a0cdc50ae2190c6f7847308ea11e46858f31228a2d942e58d650d26391c3148f409d6b37345b88fb121f210d42848def064a0e3c75a8ba90cfe11cc23a84791e62190c6688dc50b9639248a28bbd0d263f746b686291b3a2f3c2eb8c3a96b741e44c98f1ca0e727a467190729bdf37bc33f4f719fce35ca6e2c6430c0637126acc67903f635625bac85d193d453e5cf8f7f19f935762ce8d5d229e2dd26d7cdaf0ce940167248ff986d233447cc4b3f98a610d409e5133915a44ca85cd15121722cfc7fc4b5f8b36172c67650b783f63f426f7cdef0d09334e1b48fd10b2944ce83c913320f537be5b88b9f01aa05340428def19a619f40e082b703f242dc02e8b5f200a3dc45ad8dfc99a71a0433d8cd3183e19ec10f8cd31daa2dc45cf8ca5010a3b3c6168eaf19a2035489590f920ce0acc0a686731a223efc7648c7702b63c6c5b286e920161a447f38c951aee3a841668d73199602a46cf8c47184a) (ReplayFast.packedGroup 5 0x33046f94cf796e2017467b4c3398662dc402e8cf698672dc433f817b186607e475c867318b231245e2909506be01741618ea7192e3fac7e88cec9d7319fc64f8b711d721a12783cb711e0e19fa834d069142a3a6c8568e669e9319fc5b88c9f01963d227b8cf71193d404634282792021327e33f868513d2327c33986770a1e2ca45968d0518c2106433d86830d0203146c04c9f8ce6327c81c8b71193e19ec50a8085165e42ac33e89d321462dc47be86770ce6327c33d8085165e42ac33e8ce32246274c4768993142a0da42878b9f115a1fa48808e991ede23047208e891ff6106478790971b2643cc7e586752102315c629912721823d445d190ad203e3e7c83d8e9520e643fa851ca8121463ff434050a396e2338c33b86731efa448c47689930cf60da42878b9f115a1fa48808e991ede23047448ffb08323c3c84b8d9321e63f2c33a908118ae314c89390c11ea22e8c856901f1f3e41ec74a90a29c832dc40428e411f55327e33d8b71173e22b43f491011d321a0c42e8c9f228623047708a15010a39ac1429121215619f44e98ce321f232f48408e851d861a044c990f30d06446c4be9017217242b46a34d0596e2035c6828f48965f2dc45978b3301a23d227bec67f1efa36d433e4f7d96e202147be4def9bde3cc2670cdef19c136166f78d849ef337bc7bc4db59bde36d27b7cdef1edd40e66f79038a09737bc8254feb9bde3faa630cdef18c145166f791449a0b37bc6824f959bde3e526c9c0d70196364a851d07321463a7c78b8e76980f301c42e8cac98af315c33a4ffb918219dc43891431ff6424c6584d0d9a1a30d465090071d1a3c747e0903b20f22d5485a9070a1ff29b434090ff22be360c73b50ad99c642b281dd15120753cc67ca91271ae23cc274dcce32075351e7cf8e9514da1a043418a831a8e3a6a67bc14d19ed3c1e33e81bf1e0d399e5aa90709d373a6c73350719d3641c2733ce671ced41c68388e779cee37bc7514cf7973e33da83dd07b0cf53dfe5cf8f7e9cd739ac6534dc9973e22b46e44f0f9e1e2ffc62f4ed18d023b44541868316e21fa48808e69173e22b474c88ed037e19f467189d313d207245b58b6d1fee44e43428edf16ea21c465e867510ba2ffc68a8da7217625f47e0915121e63be46158e490cf6264c50a82851e3a3e7c5a48e95166a453c8994c2b93d2338c5cf87e9197a23b4456867510ba369c8a88ef910e219cc342850f15060da47b78c2b180a3c64792910d183235ac2078f011dc640d46a54d6b9ede19cc1b48c050fd235ac5e68d01142a1f547cf8eb31d2a2cd489d9072a21b4434842867a9a2b446c33d514f8d06))) (q (ReplayFast.packedGroup 3 0x35c46f78a8119a239242e685cb216e414c4c9905b12fa3b448a9914514da230c686501196e2327c50a8f7f01563cb4808897d14da45445ad4d8596e219fc64f8eb90d0a33dc4768b9f01963f2c0a6808502821fa465e88ad18ae056c7659067201633fc6e48675180e2ffc7e08b2f018a42ac33e89d320d23b747b84b5b96b63612834c217150229b48344cf78cea1a1467b8f790cf933de33f8b710ce61a140fc8cf7044206fc0bb8ef319c201741618f0703b63e5483a4cf78d0a3de43428cf716e219fc6f981c31ec533de33f8b71193e33dc62c8c33173e05340658b710cfa0b0c86c805d0cfe1a1481b8b57169e) (q (ReplayFast.packedGroup 2 0x61484c823b047203b275ccc9f16e219fc50a8eb910e21a1467b88ed165e36bc5cf814d019602143398f7f0fd219d442e88ad1f96301c0a08dc91d96402c65e8c5721762cfc83380c517fe313c0ad8cff1f82411489390ab0cfa274c4f4904b19c641a46c28c4700aa3d2476e8d2101563cb48088bc5050a) (ReplayFast.packedGroup 1 0x19ec34086850cfe2dc464f808520163ae43418d25019605345cf9067050a085c76e8dd718923f9c7b880551ec6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x41004804000000080000000000004000000004004000820100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x41004804000000080000000000004000000004004000820100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x41004804000000080000000000004000000004004000820100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 59, 74, 86, 122, 175, 206, 215, 218, 228, 234] 0x41004804000000080000000000004000000004004000820100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
