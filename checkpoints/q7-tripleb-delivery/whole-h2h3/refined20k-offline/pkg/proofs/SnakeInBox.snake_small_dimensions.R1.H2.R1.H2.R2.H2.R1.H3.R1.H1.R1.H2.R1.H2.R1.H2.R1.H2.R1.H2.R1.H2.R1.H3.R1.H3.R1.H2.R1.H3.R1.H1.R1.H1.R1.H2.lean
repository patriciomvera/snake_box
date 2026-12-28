import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a473869)) (.fork (leaf 0x16228448889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c436831) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5602c)) (.fork (leaf 0x15229c52889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422644a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1141bf)) (.fork (leaf 0xe61ac31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc31833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x132834))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15e27c4788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe619431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1aa2644a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be35c69897)) (.fork (leaf 0xea1cc29833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x73066)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10e1ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b43282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb1d5c2b6)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c631461883)) (.fork (leaf 0xda1a432845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10e1f5)) (.fork (leaf 0x1c22844f89d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778ed)) (.fork (leaf 0x11419b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3646a855)) (.fork (leaf 0xde19c2782f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11518f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb9d6c236)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5789f)) (.fork (leaf 0xce19431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d239c64869)) (.fork (leaf 0x13625449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be3646b897)) (.fork (leaf 0xee1d439853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1622a452889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10f1cb)) (.fork (leaf 0x1d21c434867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d86d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6589b)) (.fork (leaf 0xea1cc32855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1de3ac738e3)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ca1b432863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1101ef)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e43b839) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea15429815) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb7d68236)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2744c895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2b45288d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21c434865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1a433847) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1762744d88b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11a804)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c632c61883)) (.fork (leaf 0xd219422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728ad)) (.fork (leaf 0x110197) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea39471865)) (.fork (leaf 0x19626c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722d452895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x85)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xbcd722e2)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a22c448889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5a034)) (.fork (leaf 0x1722a453889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10d1df)) (.fork (leaf 0x10317b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d452895) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x107151) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xda1ac3282d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844e821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744888d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4781f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232463889)) (.fork (leaf 0xee19c23827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b452825) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c53867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61d439833) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45682d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da374688cd)) (.fork (leaf 0xe21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043c841) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10f1c5)) (.fork (leaf 0xde1a433827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb2d5e2ba)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c631c61883)) (.fork (leaf 0xea1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239471865)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ba354668c5)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744d88d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2e45a895) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbbd702de)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x1a626c49883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61d439833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x6704e)) (.fork (leaf 0x1d22a452889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021fc3d877) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43282d) (leaf 0x129822))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea39462865)) (.fork (leaf 0x15a2744680d) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb0d5a2b2)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31853) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x15222414809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e891) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x114a27)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19426845)) (.fork (leaf 0x1e22c456891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc70881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb8d6a236)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3346284d)) (.fork (leaf 0xf21a432829) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2dc53837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1a433827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1762744d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0x101153) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x110a1f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e2444788b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d436865) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644b889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422744c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c43786d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x87)) (.fork (leaf 0x1ce2bc53827) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c72869)) (.fork (leaf 0x16224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xbdd742e6)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a228448889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c434851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xde14427847) (leaf 0x5702e)) (.fork (leaf 0x1622a453889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x102a03) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2f45a895) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1722644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x102151) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227448821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1161bf)) (.fork (leaf 0xe61ac31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a432829) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x10e1e9)) (.fork (leaf 0x16a2744a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4d81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x10e1c5)) (.fork (leaf 0xee1bc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb255d2b8)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19631c61883)) (.fork (leaf 0xea1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac71863)) (.fork (leaf 0x19623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744d895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023c470881)) (.fork (leaf 0x16e2bc538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xba56d236)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1d239c54869)) (.fork (leaf 0x13625c49883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x6604c)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846f8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023c440871)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da39462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023045e8a1)) (.fork (leaf 0xca18c22825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe618c29833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1131ef)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba15426845)) (.fork (leaf 0x1822c456831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x10d18f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb8569236)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3346288d)) (.fork (leaf 0xf21a432849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be27c4d88f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1a433847) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422644b889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844e899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1da3ac668cb)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a26c4681d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbd5732e4)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5b036)) (.fork (leaf 0x1d22a453889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10d1cb)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1141df)) (.fork (leaf 0x1021f43d875) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722844c889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10c151) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x10e1d1)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1c22844e821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744888d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f8b1)) (.fork (leaf 0xda19431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d639c718a3)) (.fork (leaf 0x19224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x10d1ef)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b454831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023fc778bf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11b806)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61dc39863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b897) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62744d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc35867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c71867)) (.fork (leaf 0x10e18d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb355f2bc)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x128820))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x19623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12581a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xbc5712e0)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d21e434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x13e2744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc56891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2744680d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb155b2b4)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19631461883)) (.fork (leaf 0xea1b434865) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61cc31833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1822844f89d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1161ef)) (.fork (leaf 0x10f19b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e434859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x11318f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1c61cc33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61dc39853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21e434865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce38c53867)) (.fork (leaf 0x15e27c4888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb5563234)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xda19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0xe21b435865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844e891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d63346584b)) (.fork (leaf 0xd219c32849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422744a88d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11d80a)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5cc11283d28033006404f442d82fa0822214c8e30411077e0ef8b028803217458843ff889a2dbc22743fd923a2f0c48b43fb82e213940f043eb8fba2c221f4cb0715861e821f3c8e904110c86586832116e20c72190c32116190f8611485708137026c31a8b0687bb14dc589409d960e18d404e42c5858a0afc10143d788921144051847f0415062648a818912350f4e5838ac50f410f2610c86d70d9d0f1e0b8846c876b2a6454243b18ec61da41c443ab84321b5c36743a990b224521d2c91d1772246a1cfc1d916050e7654c8a9d06fd0e6e4d589ad04110e665608b12871f25e44be8b1e8713248c1c4435586aa0d5c1014389924e08321b9cb070aba0264118435f8dea26b4367435d8aba157c3d2435b8232046c10543599196233c1044347869a0d24101434395fe0f7c18bc08d01dd0c562ae8b1086170d4c1a8820286130c9c196820a860f3e7c7d7427584ea37ca182c2751be10c0613a8dee85fb09d46f642eb84ea37aa082c1051a090ba60828d0285cf041468042e5820a33fa171c10519f905d60ba8cf685c305d467a42bb82ea33ca15cc17519e10ade0ba8cee82ef05dc66c42b582ee335a159c17719a90ac60bb8cd2855f05dc66842ad84e231ca155c27118e10aa61388c6e854f09c463642a582923142134c26918810a861348c3e84d709ac619427384d630c2124cc2304e6092460a429784e6304214acaf90ba9027657d809c850f1d2c36e872484f7084c30b88d70c1d09de703885d1c1109d66f380011bd109be66d86e519b9099e3d687af0f621ecc10688bb117e2c7a132c1d51605098608580290221090652d8b0300c22c3211fc08d010d08d64d789b1041100ce58582ef00660bda0bbcccd0432333a0bacceb19da05ce0b986fb0dfa2c1c0bb8b1082e72c0c0b98175160e1bfc588423399b62d5c66e410599f2087c67d40fd81fa328a005c00b1966328c119800b04c609c4659810518c631cc642800b196a326c647423398ee2d3c63c4105994631645a28c5a801709d4082827118ea098c633826f18ae09a4623823f046a090413082650466002c7d68fab17ad002e0058be4846708cc5f9426584ca2ff2130c261181509061208c1a846b08d4615423f84ce30e2082c27104c60524134826b1912322c63b8c7918e6318c6328c5918a631046198105049208fc6098c15181e300c0a58c00820b308c0828c1c84eb327c647427384e62ffc1078c0084e708fc601427198d2086c6354263829209bc62a414984e209cc1318249047e30946138c1f182630546078c0302923002139c26b186909c61348c4284df09bc1358267186d09be1348c4484d730b40018c2e84d330ec1098c3c84cf08d41318c28846b090411a8c18848309841208c0884c309941308bfa84cb09941338fab1f522f52133c00b17c509961198bf084c708d41248c16846b090411a8c06848309841208bf884c309841318fa91f4e2f4a131c00b17c109861198bee849308d411f8c04846b090411a8bf6848309041248fa71f4a2f42124c00b17bd09061198bec847f08d45fa823f04823e8c7d08bcc8483002c5ed423f84662fa211ac235047e3e947d18bce847f002c5ee423597d608ce57d8be680172bdc5ec400980122e44005422d80122e3c005422980122e34005422780122e2c005422180122e04005400780122da40054005800a2cbc003421f800a2cb4003421b800a2cac0034003800a2ca4003400180022c9c001421980022c94001421380022c8c001420f80022c84001420d95fa2be458d420b95f62bdc58c420995f22bf458b420395ee2bec58a41ff95ce002a0fecae5001507ce571800a83a72b7c00541d195ae002a0e7cad30015073653c800a838f29d400541c394e6002a0d0c98d001506764c5800a8313218c0034187906e000a0c2c82b0015060e414800a83031c14003417f8c86001a0bec60d000505ee305800282f3181400341618bfe001a0a8c5fd000d053e2dc8002829b16d4001414b8b62000a0a4c5af0005051e00385ad0009051600385ab0009050e00385a5000904f600385a3000904de00185a1000104c6001859f000104be001859d000104ae001859b000104a600185990001049e0018597000104962c780088247163400441178b120022084c587001103e62b7800881d715b400440e98ad20022073c56700110396280800881c70ff400440e18576001206fc2b90009037615b800481b70ad400240d98566001205bc2b1000902d6157800481670ab400240b185560012057c2a9000902b613a8000815709bc00040a983120012053c187000902960c280048147060c002408583020012041c17f000902060be800480ff05ec002407d829a000203dc14b000101de0a4800080eb0514000407382860002038c0b5000901be059800480db02c4002406b815a0012034c0ab0009019e054800480cb029c0024053814a0012028c0830001013e03d8000807701dc002403980ea001201bc073000900ce0388004806301bc002402f80da0012016c06b000900ae03480048053019c002402780660002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2a5c54e828f08a1141610c840902b2054a043c21301760264043431f952e0c7a235c21908d513ae24084ea8013002457544e795822c445628ac7078e2c1a143c28716010d7e10c835e890b136c11384850666141213dc66704f50fbe273800907de15f42c9418b843e12040b381e302b6062a29bcb130a762dfc29b446588ca044a1e4c9ad079102e610d80b88a6714cc589453d8a7a2c4a236c46d162117ee3d38b068bf31e8c58345f78f162c122fac7a5160d17ce3938b008b17000441e422984522b62116c22d0b1503ce0798afe8be31f6c58445ef8fae2c222f6c21b0c9509e60008278844308844c745eb91622c2a2f4c8af1615179e10c815285df084c04340ed81da2bfa07bc0f715fd03be0778afe81e303c457f40f581ea2bfa107c2ef161500d6107803483b7076c58142ed85da2c2a15ec005057911be2378b1088ef11dc588447588ea2c42239c4731621179610f818a8bc7089c28241d783ae2c0a0dfc1bf160106e60dc8b0080f3000c03c41b5836a2c020ddc1bb160106f60de8b008bc308643674237846e2c1a136c00704d908e611c8b0686370c6c58642f785ee2c2a17ac2f516150bc61788b0a8bbf1c9458045dd8e3e2c022ebc8a9161517561168ae08ba722b4585432386462c3218cc319161917465458b128b9f002457545cd95062c4a2e5c7dd1611171e3c48b048b8b2a2458945c3950a2c4a29ac53516251706109860e89171f7c58442b38faa2c22154c0090b2509ae242848b1639013658987771509012e026804b1616174458040c1856603046608cb9196e048457f40c185522bfc6478c9304d631dc0608c78895f3ab42578eae8b7f1f5c58441b7836e2c02169c2d305b6080a2ddcb1315861482064c0cb0192080a2dcc76f071116de581816503da075a2dacd3b0ea634f2207c40f04050fee01d802d07f516ce01c820a8b63296c2d7ca29177628822b7c56f184110f621e8f728b5b10f47b842a9855232b22afc55f189907660ec8c5c8b5722ac58545a99e9a3d3c2d484f3162116a67a68a5d1e9d0cbe72d832f1cb9169e6c687b51b1d169675689291d5d168e58582ef016e0bc22d0c34707a20f022cfc75f040208342cec0050415166e6e681771b9516666cd8d9d1b1a363c6c08b671af1165e3d08b068b2b0ee45a483c285e70bcc585459195fe03bc5a380ec8b1f20443ea458d8cca1f522c4c17108e901d658582f716660bca039c07500e609922c3c28f06fd160e1aa853e83bb0774581457182ee202c58184f100c2099228cc16f02da2c1c4058b0288e32a4c5478b1e863f2a74147844885572c3416083f10a310a964928921163d09c6145847f0899098e583863307a5097e2748191097908ce2e188a882ef2c2412f8815160505d658186f909b1052618f8b0c820b11c458840fd841e16ea07dcb070de21ebc3d140cd9cb60cfc72e400b846615c4082817504d233a40bb82ab054a002c0a4826304e2332465b8ccb18ee323c07d8c77196e31240668afe81f7314463280fd18ee32dc07d8c5881fb31cc6308c71190e326c07e8cae854b0a946408c8f192d0aae64782ab193632c40058cca8ae3341c68842339a4a348c2b88d13046634522b8c26919ca0b8417482b59a0e343a134c2b50ae20aa46588269055632722b8ccc7055232ac6518cc519722d4c65b42a984d2325c647426b849231f2134c249054a320a124c2a90ae2160c134826b0ade09222c1c55f189d15c60ec8c5e8adf30740318c1e8adb37640038dda8ad738540028e168ad32c3471182d91c490fd677083f51dc5159e7a184d51e8915867c7822d1f210ab67cb80091f310aae1528c87055a07641318c62854b0aac2b0855f054915860ec8c608abf3124625809115fd09de5868e091c0e09dc1518b10846308c4583454b960a2a5c371878887d32c0c0f38055073d076662c809b18b5075658386f910160fa203fcb0303aa01fc0ec453996262a5c545453192d6259458f452b8f1e2c1224ccf2709323ca2292cd8d1b1e1f4c582452196262a0c5df8a8a8a3b14e45894519961a0c24105851780ae0c82288cb131582268c541450d93362674104450b8e422c02284cb0b05ee00cc228844901be028c10545038fd21fbc57f8b01009203c2211c0491601074e262840d0891068623f8481041506160d0818503a62c7a210c4230842080a054c8b911860832040cb11010202a4239450186120bc227fcf2713fa3ca227eca3710ee288a26ac4d514822c2a275c15b07fd136639f8b0289af1204260c15b089d12fe23b8b5b08e1018e0318b0c897723c474244b78eda1da458f445b96062c3422d84e908860c640ea80b100fe082a1f3c8eb07cd12ce43a8208895f24e4499820c895b21dc4d78a2289572d640ed4493844a2a0a248c9a7134a082218ec31d1619123e6a08d5489132b044718859123e2e8448c44799606077c5ad839e88d71b6436744699eae089c7ac446784ae0452232cb43021d118e1de8b7d0771118673f8e9488bf3bb41108eee88af3de422b445d8f522c1a22dcb0d09d20c72219c4331f05115e2198f8087931bd41e44455957a2acc58f4429959a10a2229c38316de0e12221cb0309d20e7a21fc227087d110679384831e5110fe25f847b09ae141221ecf6d0aa23dba219cf7d04523dfa214c6f90f4108964728428813f)) (q (ReplayFast.packedGroup 6 0x3994382ce3b1c9d1c0e69d87671a7900be079802f01dd07ae69d81eb1a791c06580820b0d16010c0a046ff8daa15742e246fd962204145b884748df72c0436e87670bbd1bc67848f1a8ddf34ec3af8d3c8dd7358c6b54291935e0a42374ca3f14450a46420858a82c30a440b046e785ae0b4410140b9812e02e236fc05503ad1b666fa82931bed1b56560856516211b4e76a83e51dad1b1623e86c483032b143198263030217d2366c7ad0d9917a65cb85e8839b2c1c3d781cc8da3010c10546cf8bc2082226ec4dd16391b363d98b1e8d973a9475d408981120bba0e0c1c108e51b2602f869687770f441dd41518bba05442ef417594b605d2363c3f10b290ba61c8820a856b18642af84330c360ad422b82e88d8b11ec58e46c38f62083235bc6b716211b0651f8a5b14491afe1df8b7707751af66b58d808b5716ac5da85d28d771ec42fa46b98c3a240a35bc47b09ba11d22dec7b10c5617d20bcc5c90b5605e428540fd8b7a03f235acb070dda1ebc2fd46b3961628dc42681618bae05842f546b1898a097a357c62f0b8105fe2e3817f0a551a7e34f8b06818b030c06282028d5b2c2c2648049041d1aae07e8208839b1bc42fd41c3838607345124683946228aa0dfc5490d05050658081b916aa06fa09fc141027e2c72354c19304051a9e20484070405107e4d98b13083e26a458846a585e22db417a45f78dc217da350c7e90fc11a7e31387b10d3b11745d985f48d3715442a485c48d332a5c2e144ab960612ac1cf46838aa2170a207ca3914590b2e16580c50d051036206840e84a3094412c8b1c8d2f00f4062818f00691a56103820504051a4e14282788be3093c2f8469182d6179a347c41d0836080a346c1b516be06da345c1e303ce082a344cb0b051e134c107468788261a162a4853e897f12fc5884683807e066401a46818cbe170233fc99f13420822148c291109e2c2a33ecb090cf71fa42e54679961219a4159467795fe03dc59f80f08ceb023c07946739e0e3c72338cf071e310bf677e8ed905f919be7598ec48cdb0ae475146619d123a8a32ece891d39196e7308e768cb309dc72546159c6e392a2b6ce371ca115a62b685688c27364c6d446119b2636ba307c59f1af918366b38d7c8c17359c6c145678ace3552157c2af1a65182668c8d328c0f0abc696459b9a3234b22b5c2eb0c2a3ad2175c2b90c263a7a15cc2b90c223a2a15cc2a10c1e39e2150c2a10b36398a150c2770ad6393213bc27705420ae41758dfc84ef09dc71c42a18c0a0a843068dc08c0b180c3058daa8c0718043048d948c03167c3038d7e8b3f167c3028d688b3f159c3018d568acf0b8c3008d4285c70abc1718d2e847f084c008830b047d0abe15b82af1a3515863ac81fb0b3d13ee58488110cc61f52234c99704321bd436d86ce813f026c0bb809e868b2b74534427389f60d12124c249194e09cc2b38cbe856f092415b8561195110f6234843c8c3f11a430f46198c32187a32bcf251e6919567918f348ca73c9479946519e463cca327cf031e2519367818f108c973b4418246499d563b02323cea91d8119167558ebe8c873aa475f46419cfe3a5a31fce571cd918f672c8e6e8c770b9c72142759b6a09d231ccdb704e918de6c58d9e8c6b36246cf462d9b163682314cd5d1ae5002e0058d4e8c47002c6a642498c46092463f462398f63252156cf8705590ba67c282ac85c33e1c7c542b59f0a3e2a060c0c11a6d0a5e0608d34801703040058d3884d30a5c68e40c18c460ad417482e1018209a46734623852e3482310c2971a3d0ab67c482ac88673dec219443d9ed610f230fcf69087916b67b385ac8c373d942d644699e8211a230ccf3f08d115be79e856e8abf3cec2b7445f9e72157a182cedf06090c0676e830087eb3b6c22f83f51dcd117e22f8ef28c2b3a6c309ce870c2339d4307ce5f0b3739242b5c2771c690b9e70282e685cb380c17242bb9bfe0aea2b4cdfb057109de17585690ad637e413b8e0a8ad715ac70c45698ad2389a13acdc904e90ac66e382b0854f370c153456d9b7e0a82175c60d05d615b46de859b1b9d15b62b68ddc8c1b369c305cd910c1335ec303cd650c0b354c301cd3f0c0334ac171c2af1a2d0ade65e8272855f159c30082e3056e337c65d82ae8c03341c6844567994a158663d8c9083b3303c0ec4307981a0762156c307055a15847ca42ad855a3e72183c3070ace15847c94567855a3e6a234c4691eaa159c7a5446988d23d7a2b7c56f1ea6159c7a4456f88d23d722afc55f1ea2159c7a3455f88d23d6a182c30507ea3baa182c45f1ded0c0618083f51dd10c0622f8ef485fb0bf41fa8ee485fb117c77842e785ce0bf413b8e1285fb15ac71042e78ad238ba172c2e505ce09dc70842e78ad6387a172c5691c590aee15d82e504ee383a172c56b1c390aee2b48e2a85730ae415d82771c190aee2b58e1a857315a4714427584ea0ae42cd8dd6857315b46f242b1860a0ac42cd8dd4856315b46f142a786020a9c2cd8dd2854f15b46f042a185fa0a842cd8dd0854315b46ef4297852e0b9c0608ce305750a5e6838d0c84e709cc17282b905623382139cd071a15076615381d90abe0a8413982970add17fe0258afe8bfb268436d85e087f30fe458641538432065c0b581528b27084c308860e8b1b2c24408858c8a77) (q (ReplayFast.packedGroup 6 0x2f438f4763832e1d8a0c0c181160d209e2038712852321dc14846818c2e1a022c4cb110aba162211fc00d047d0eae09b83aa8e37016c38d42bf88360afa2d5c5ab1615209636b85e08d4b1a9458546098c42182233ac67515fd208e04b81109043220c4408208903f213451b85d68997133c2658b1c903b2a642e2481b958a171220cc4190405108658984210a6920564268aab120520264268b0a900f3b34180480180be00d23ffc2090de61fda3fec2350b9911ee266847b08a11aee58988cd15321aea3fac8cd0fe91fe64668b128fef1b6c2f045d5955217523fac2350fe72a643d147f18822104c10146878d0a1a1c20882028a33185c28c43c587e20f121d5c12f02520eaa063c0c715fd1fbe0888b3902251fae2868a228c97192c32647e790f22c2a38dc0bd031e1c6a3f2c4ff162119be33787d316391f7e1718779091e07ac69347dd89921d2c17947db82222cec08a47d98eea3b241fa47d79a7607dc69e470f8e9e1c3a3eac80d0fc116e669d8d3d0e0616e21cbcead072e3aba3e9ce5b067a3972337ce5d1cb60ce4586433d867a2c3217ec66f05f91f3640585ca89bf2c7426f81e9073d12ce43d84b28f9719a433384908f8f17d45d785f88f8b2c4424081690df903ce0798afe85b30b6458641358d8a04d409d81a08f87037410547c1960e35dc2d387679b02365a15bcaff191e0ada388c0650d151b9611a88810b15002640e800881730d6c05c45c188da02d423a442988522c1a2b8c8dd11c2082228cc8e10c6217021a8c5190ae10afe1a88281057e1c4201fc03f041d09ae08e811f04d60d6a2cccd9d0b3235dc6c044019b1a1d9c6c742a385461002179cb0b05e62dac178415d82ba1b9458047bf817602f410147bd9d763cbc7668f1f06021eee2708f0c8f731fb452385d48f6f05bc37e47ab9622139423a47a98cd2199c10447a7851a1e82086c10b168e04323d2cb090cd21e723d1cac515191e861c38b3f07011e763ce8b0888b720342cb403b9606116c5868b0300b213a418e803b08851e7e02b84648123024457f46798cf22c223cec7e90bdd1e6e54c8a8c8f332b0c546450196160b0c280479796160a3c284478790b2162a335ca97151903d6335878701e91e5642c879483b72c0c0ed8b3903b9116e030845a8d5b2c2c1ef86ac81eb2bfc02283df01e91e5642d846c8f272c243f485be8f23296c43c8714885b10b4584478f8cd61e1c0c3478d90ae24623c5c25704c919e640586788f13264c5608a8c8f0f046c57f442d901619f20c3caff0fd21fbc580804301e1019608780650215053e0a7818708591d061e8834f0d7d1b4e58986d511be1712100cac30b9901ae077806b01e107ee69d8d3d03f60804105439d851e0e720dcc1b7010a06e2082c1730df20412303c11d023e2c722eec0e1041516a658086e314721772151c2a316190ade39182b68acf2c0c0b381e303b507661378d2715fe076464786071606123c394856684d309bc6948b03160234540f582691a62351215ac5a90569192e369864a85fb1d0436982fc88bf16a422f43f58da60fd2310c26f0c4115a636c856884ef09bc36c873f04ee394215dc6d90575180e137873f0c0636ba172c6d905c918ee36c863a852f09bc14b478584de09a2157c73f04de0aba060c26f01810ae639f86d904de0ae474e46598e7e09bc36c86588c1f09bc39f860e8c0309bc39f860085d71cfc36c826f05d50a8639f826f0db20a8473b47838e7e09bc303460584de1cfc302477f8e7e09bc3018da88ef309bc39f856685c709bc39f82e2856f09bc39f82b6849309bc39f82488b3f09bc39f859f1b0518a600586288cdb09bc36c873f0cd918662d48618887b16a421e461f8b52187a2b7c5a90add157e2d4855e8c9f1d04327464d8e821932180c6d306010c163698ed306091dd63a08efe89c31d04780425b8ac613841f9825b0afa0aa23b8cb0909f62044104865f05651db60db80310379163e2c78b088ed705c411c47698b3235846b547678fa21f3410640f381ea2cc4079476389ca05b4132476181b2082a3aecb0b007e1a9217acb0b065a011417a475b94b62c423abc2c7059a080a3aacb13158a17323a8c3d108a51d3639f826f05c6123c2b385b51a511d2e194832b16391d26184829d06451d1e1978e4f1c6238ea3a2ce651cce0cbc71886148e7716a4790870d0cae187c2af872d8866186c22b873a8c471fa4582400b84de188c3a28d270e861cb40054745852e002a3a1c1eb1a251d0677c841f1df509be66d8cdd0e8209bc582474182ba2c022d4c5a916191cfe0ec8afe8da72bfc369473b9f1a0ab2396c2690181014e032805301e51cae27184bc8e5316d468a472789c611b227ac4f509ca2892392cac313462a32391ccb9024232da390c3d1078905d60ba8b028757082424886f707550586585895b02c116f62de8b068e3f017438d471d93322a3238dc03d00691aee5898ac50b89189e58386270d751c6658588b7146217aa370c4e5097917de58287af0bed14ae58287af0dc214aa38aca3f14591c4e1428711853e09e22f4c5e90bd50cd619a820a8a7f157429f409596021d2c36e8287172e17ca044c09501111c3e3a5820c8e1b3cbc79884411e2a3c6a385cd3b03ea34f2384c5b51a52166a183c54f04590926647824883b30c1c02581d88e0f) (ReplayFast.packedGroup 6 0x16b422b48af915e193a498ce3d1c9d1ef673288f71d191d163a288f688ab115454647599a7634f40fd821b0eb10ad63de82b492531eec7b18928925b36b4153492b891e35b46c049299e3e248e797891f8abe1cb207cc0f916391c1e38388f68c0b18142b4491d8942128c105491784aa043a348c2050d21244e54c872492231fa458246f58dea2092487c95b10f22552486caa915462c7a485c8330b1d1a06104862f8c5e1a0232cc6590542193c483c32f1c611e6e4d18ac10f35241630a864e908321043c3490196160f5410748ff96262a642e142479b1a091c6c745cf9026173a47ec6f30bc123be228844d0aa223ba47dcab7163d103e4c8840e91a7349c4698b028e0f391c5868b0b1c660cbc38347f78de61fda469c78311a515be2b7872c91f3091c10548d3891e1ca43a647459c8e2c3471e8e4f0e891d7e4c085ce8eb31d643af820c918f36346cb48939402281c58f47df8c662b34418467196223c5478d86708c37186c22b45418a82151458e474d9aa2224c3ef426f918e3544449826e8e77234c39d41d9912635440ec465b9aa2224c3a642b591a60ad2327c8c70cb509de6a888930c9e09da301c8931aa2180a320c8c70c8111864638460855f224c15742b9918e224c6a8864f057119664498d510cb1183e4498d510c1d18064498d510c010bae4638d511126193c175478391261e0a302c8931aa218123bfc8931aa21dfa3bcc8931aa21de2171c89305c509264498248891f3544247459f9aa2224c2cf46299aa218a2005cd51001635746ba466d918e3544449864f0cd910ce469843288af234c22b48f7918e39ea47acd511ab523ce6a88d588d87231c73e453d962614f45b285348bcf1ebc361405b82b2179a020c04100b523be0ae85c6877303241dc42a19aa2231c4498e4705411cb6469861f0e5923ae51c8a228bb735444498783091e1d0c3bc40fd8bb603f2308c611054d06de5808049036d16ee4d185ba91cb2c4c54b85c291c32dcc17641b79602056426981b691bb28dc4cc8a2291b717145e3884a8f8701c401c87c282c72c2c43c8a2282ab058c0aa85e691af2c2c26982ec91a7234c5888f75159e3dda469cf750aca3dda463ce71069e39ca2cccd870b3123160b9856513ca1bf2461cb131346174245fca3f145122ee2a48b130aa206fc5e585c4848f1ed41238b068d2305643484769960e35e46c28768910b2c4c2a4834b0a6914ce58988850a6500de01b820a91670f5444d48b18f763c7a2ffc5ff041d00fe1ef803e915328fc51346a987be22a20cac1950d5122be30a86138c2615a2456c28f0a921142455c28f05ed22a602282f8914f0a3c22348a59b1a090c6c748a38582226a3b3c2471ac2363c6b5876691432bfc04783df01e5227e1e08b7b077d22761f880bf0779226e1f880bf078122664498ca30e460b8a44bc2090ae2162a44ac8e711be0f341e042b7856e224e63b80c718f122466b68d8110d5223e27c8e52911b14c42f5488b90262c7a444c3d1017e0efa443c87710fa0822442cb850a3921fe52d8991144d1cfe105828d07ad19de57f811b0ced1b6601c86768ad70a9c6cb8dac814b029410543f582b21122036c37f00da0e1a137c64f07ea09bc36c873f0ad63b2a153c64f054d15a632785688563193c15846398c9e18e213ac64f04e9196632786588543193c15044bd8406056435381a107fd032e20684c30979016e065805b006921d62a3822c8cef2bfc02186768bfb1bcc2fe43b5962623541da4873962621c646f85cc8fef26743fb46eb9b3616642d386ea90df13544db841f089121b669d876f1a7921ae6cc8d610c1919c67958f2d09fe3c1433840cd9cb63974066833490d317cc5cb85de82bb05745824867800a0832110c2a504411c9e0518450846f1c9c588406f80de08da432c9a108d5218e04d85f890c3025c3ed4323961a0c8c59d814890bf1f8c40285ca90bb28c452a8a2c90b7396c0548e5c90ab2c3427880610631214e37b85e090a3135426987e78fce288a427c84f1621129627984a51451213e27883c690972c4c47385cc909315442a485d0908b2c1c55c87b30bf1193e6dd824f1b71030632780c1107e34c2060c0c11a9120fe69d8d3d1a522d8c69344f389e62c321ddc34b07750e1605780b3070920f607080db07090c5e57f8203018a0c5a14dc29b04f103b604780ed00e20e1241dcb010fd216a21e3cb110aba0f1a41cc8791322296c51b8a2c8e3f065438f483795fe0f7c0248590906b1efc11f48338cbe198c10441e9961a01841f8831883cb07a40f28b1c906324545de8916905f3a9478f8ebb100e1eea416cd150c122c046a28d4703d6349c2cd482b8b4a3ada414c24104c91ffe40682b28c6f2a84114462d8c6e18b46c68d8f1b0a35e45b38d768ff7197c33182348c9b031c2f744e19cb6397419788c116150c1618284e085770c1432642a7854e0aea14bc2971a91193e0608d4a89c3138432747f389c23c3a173c3f51d663b2a172c2e50db20b9c722477585ca390227cc2e51c7d0fd61fa877486033b3c18044f389e62c4452d84f9160515965688565160d13ce2798b0c849f1fcc1278afe8fe72c043fd8b048e2b14343ff40b9804202e2389ca5b13461c52369c2d106921c4a083c8cd0fe5002652f8008820715743694025820e009408186768e3f)))) (q (q (ReplayFast.packedGroup 6 0x2b427480ab019502b6056841884672804582416182c212d411942cd92420e242e484b684672bfc50d8b13119a08cc56080af160908ce16681610156287a057c81d162502ae588817104ae018427485770afa02fc1f88465015e02ac08f823314090b364fe87e9160908ce2ab82cd122e07b40f0416195fe2c2c50f8a1b10f60fbc50d82931616256c51f823310f205842f4825700c22c4c46684e90a222c4451589af136208d43d483f1017e0c8408680af1172026c10f8593041928ae1da8b0490f71b1c1b34233961621ec11943ef962623344bf42598ac609641f74a2782ce0d6a50fcb0514361aec5834a1d9326042a50dc2d5143502ae05583188e971104795423b84761d2a50dc57f14351466333851894372bfc1b383f1017e1c82340c3590d010b2e0cc82ca8bd317a4585473582e61cd41324a19885a34a250bc7e90b951d963b282a481cf039c07485e4942b1c2419ec74312990ce6030833d0672245a509c8030b9523064608b1e9423059c3d54a0f82ce078225bc4b70a151b1e16a86c6941b04ec03c4a09960e15740b882308ed72c1c2ae876a938b1fa42f747098c12253438488f2816f0e6c3c340af938a02bc05b832490c304644304a05940a2c42503c0af016e0c6a502c16709021bf2501c0af016e0c8a166c199032e080c06482cc87730fc41dc40cb8506032c165c1970405017e02f82ca94031fa44fe45f79ac235ac2fb8b0493ff17145e585c29047046441149fd8bde2e9c2e5489192d222424fdcd97056127e60c5820a93ef107c510445b960e2b3422d469d8d3a2c1a4fac6330be9226657f8c8f113127ce00d8017003a1c024f8ce690c8127be30985a7160927b6582860f0b4e184a437c86f1441202640485d693d7202c12785ca93d300142f3421b819a086c42d43cb87961b123e0c92d1ad61f024b3cb0d1c8e0cbc4b341d983b21832170c7ed0b950ab617082ac93cf21e4512497f8cca25fa4f2cb0710161ad247cc61111f20a9a4b6ceb706010f1605f83c4918f1dd472948759d720c02103c96d10b5021e10380868ddb093443a46b5960e1bb43d786b48d73249c35c445d974611722fbc60b021114ae29585f7049e02442c845ad8b5a231a35ac45d17461ad24efc7c11259277616083c493af09242cd49899cd223d24a2ce990cb9247e02483d501dd04fe65c813f196d21ae718873a80af015c03c48359d4e3aea39dc56d11ee391c30a4373840e0dca136c119023a046c4c441f983f209b21b9cb0704ae0dca2d6cd79160e1cec2d6886a8f93251469d45259b1a363c29287c9071d1c76562871c86870afc1a182028dcb1fcc78f84411e5e195c48f40ed95fe03b2361c011002620d231cc12b02621b92172c63905c909d613a82e48c7718e431d443384ea18ea170c43305c11906361864093a31b0c74948f58d863a4214bc29711e9030606088f4856336cc15848f39a8e23ca4cbc7ff1611242e3ff8b0891b7242c584403f807e2c2a46cc8db162502e600f80b88dc3100c0c884c50dc11a462098690845b15d411644a589aa1292369c4070da51d8e3b18b0285232364148446b932e1bdc23549a18086046c0f3805500f115a64d08568939f126c24e835a935312444d44175901605d24e6c34b1111245e30389171639272e4438a2488532c1c318880b08511e7e08d879e88b71bdc22d49c9862611924e3c34b07a21afa449c8931e51116e583863308b50a6675d8e991d4909e614c8278938b0d6c08749c3849e17ba166c0990215010616680409383063c0c682028eff1dfc2b449bf85820f5445989bb96fe2272020c18f008124ee49d8f26936f0d5c4db42398462019c11c45cf9592173a4dbc3550fe21a424d9c80b056526b66cb861093570d2c4c2410982122242301ce991d410a9e30182a692ff25fc487478d959a179c1c4878c86230c44189810a9353221c4208208891f123c30549a19ac21dfa22bc55f08ad20665838acd0c66206437c8596837b2c042178435037706f459881ba84d309a4479482d905a23ca4cfc5cb174e17ba47bce6711ed140e28185ca932705dc2e5498f962608d447f47678d8a1d9a4c6c41f080a23fa4c4c11f1311262e3338820931310142a083d6821323e46cb40eb821203ac58e4987960634a40f582a0930b0f341e0488380a606823b3c5410a8916b624780050ece07ea096ccb9025a32da22bc43d08be10cc2d682e108ae0ab2440c88311021c522a2c45116aa112a116c4d10a8a0f64126822c8d2f104c3f886e70d2d260e02484d307aa1d5c17c47ff90661ffa4bbc4910b5d25d6104814d09b11a7e34f81cd041925b610f80cc91f3169c6bc487f946e21fa121cd8d1b1e090c47c4691831a1a42491c25702151cee6bc8d9710d625b420044a18942114227fcf1f0e76195c7848f0509fe248a4b9c8070f761cea4b8c7f31e3d25be7198b0b161a391c197890492db1bbc24749699a2a2c045818d2903d624fa01ec03d15fd259e727894292c7031c159495f818e0aca4aec1390269255e6d882b0929b35144794949944a2f1451049458ac234f24a1ce6511ed250630387ee927f166c247493d809601242eb42bd864e0af249dc91d1e510ad673486430d86192c74886511d4a0ad249cc48f1ad921be4378a24926b123c30644e19cb6397427088bd163d16ee2dd8b129267) (q (ReplayFast.packedGroup 6 0x6ea3a6cb13044a14420eec2b703b9196e32d874d160115962b28acf162117fe58582c30bfd0a5e14b8d3b01821e1468a8d1316c234f214acaff00960a52166c2cd16011d863b08afe866b0cd458648b9901a0aca45bc8b7160922a616088b88ef327ac58442a7854e04263bc81088eb704a450f46738ef219ca0bcc179160102de09880b68e3b237c38e46238816107c202875b1151152e311854a8dab1b54581459f85aa167a421c99510851bb65008b0887c70f8c376491f923e2bfa170c2e11611173e53085ce919726cc5844841919621023cdc8cd0f3523a62798a648f8f2c4c2e88bc30b850d4e3e38b06810f0d4c043431985b20c62183c24d060d1176583845d0bf51a8e0bb86a28d930b5c36448cf93fa2c2238fc2db0e3d18be467862e8c7323a431c42e985d23ab2527ca4f14291c26384882c892704ac09b8b131582124a559c01d002e02b2558c023003e02b2557cb11080a1622453c0490d190c7e2a8831f1706229a556c4d507f91a0e52986829553012c0774aa58d1606ea017c24f005d1b4657f815902b61b4418b445588e2115242fc85f16112a8e4cc8a50954316c45884a9f93322392346c68d160100ce2618032953b0c0475b8eb90b4a3a1432e4a9b8aa20dfa4e2c9c516112a564e28b08927f087c25748d389e628a20eec8d3127d02960ee802b014927fe4ff8b1295230a4c2a2456f9e563d842b74a8b962211dc5ae847295130b545374a8788161ac23b7c76f0a152a16146854485d33abc1cb82e892bb0644580437186e22bfa44fcb0d05aa2a121b8c8df11ce227a09ac36d06e21142099c13512ba04cc0d04a8589d207a2032c3f100c201920d6c16d040506ae0d681ab01dd2a0e20186c507fd227e05f8f3707a22a0c44f476187a2023453d80f3070601c43b04a8387e22c32540cb010322100c26283ff037611fc5224a7f823219d253ec83d070a11ca53dc3d1011a0dfa53cc27d05350bce26482f294ef0a14225497f919225fa533ca67162129d6151846e80570774015826487fb0ff45124a73817a29c65af81d694df0f4444d4a6d947228dc5808049161522d658684f100c222d442a4a15942a20b2535cb1311be05845e38754810f0234043454b8122152a18cc2a3063122ae58584c3115529a6588868f14cf0a744274a63960e1b3434e4a5d9d4e192432586510c320ab430d855f1e5e3c7c3dd880714af180c75e4a51946e288a527c94d0b6a20b249fcd2716062c0468985b5127d293608a810f01360fe456288df122924de4978937163d1ede588855d0f6d210e4218786850f0d6c135828694072c2c5868a03064e01d21c4cb110712082a3a5c20b05160f5a339c1091259115e49984570ce61d2c22f4a119622082c0d08a108b8f024431185c69497095c4304a4984060c8e14284488167280c3d080dd01660c8a523cb030d16082c0b381da948b2bfc0f1868b06b6290e04780f29483013c10145e985a617a23c4c4c507e917c604680f28a1301b4284424582ee17c211eca970f1102e605c823d048a2c723c4c8df0f1119c640288130549115e78a8f0b1e3619c47988456873f0e7c5894837849e1fa441b8b00946b2c342798241063222d65b9831a860f0f8c18343fd9792288a133c3fd116a099a50ac621160634a46988a14945f35ac3b48d870dd526a612785ee92470d6c079459f85b20b0446e8b0a82130adc3108d31129a35b42cf810916091cb62af872c91f30f441e248c19472288a0c0cb07101a0602448c891056122de30088f88eff35e43bf489391263c9a385c099124506ee0dd8b0087b70a34345421599461c8c3c141fb87b62bfa056cd3b1a7a07ec58085b516061c2c0564211842a084408546a381361a8c085420184022c4a0dcc141037200da3d5cb1311be1442372cb13158221ca36ac1e700b212aa183c4d1060d1b1e1a5884a89cf3c5c3728b108557005c00d801d0555017e16a805e87fb1b3445b8266866b04641ad8335053a0c6a1cfc55d07b9017e1cf8b13160a017c20f88cd11fd017e1cf8b13160a017c466841880bf2c143f4805f0bdd0e260d08287853a11da02fcaff018e2c1402f86c7018e2c4458287e9073e2c4c27488c1160e05c446680af0daa139c50285c10f560a8c14f8287073e2c4c58288cd0ff623fa143c06104ae0d6c430846508ce068440e83f90136026400183fd05960e2451f82868d8f2c2c2618075064e2804588839f160a1fa41f886c7132602bc1ad8565140923061cf8b13160a2a643638160917b22f446046c7873e2334589433f8afe1b1a19ac33f0669126e1ac89a8873f0e7c57f4495892a126c3034a2b86b6082c04987da8e4f1c9c2244a1f8736214a50dc24f13250e7e1a5857f017e0fc43904287850e1bec1cf405380a61fba4c9c0611326043a39ac31d01620c6205ec1770e6900d605e8034924b20343f0492188c2190a45cc3d506aa0f1243dc25d05510c9614e8327064920760c8881b8d1607822f4c71f0405177e3f486e30bbd05e60bc8b0a8b271c2415b42cd924a0b3225bc2a303d112d614e820a80bf0b5402f440f9042103a20ccb1307df2a644ff42338d8a11ca0b0c81b1625032e58881710f55017e02f8afe815b07bc105405f94362c4c466805f158202bc58240ab80b20c7202fc161143e08cc588805f04ae01841f8810d0132) (ReplayFast.packedGroup 6 0x34008830b0a920a4c53d4383816e0824510875b161a090458283f10705115e0638665138e2c321c1cb070dee2b543bd8ac6847f020c06389c71619077e16c8a6f1619020e2bf89a30a1e149c008800d018e020c5808b050f36023407f82d903be2c2c43c85a107e22c320efc3df051e0dfa07fc6e916160f7c2c34083960a1e6c2bf850f0a46149c29480c714f60f4411f828f1616020c16c887907820fc45864083811a0f441c1806914f60a344d1828f161616c4581868b0022004c2f8821301fe04a40ef8a21144613cc26a835b0106130207fc9a314f60a3c58585b1011a0f441c18069051a0a4c1098013001a031c05b820912ee288c46e84f3161a135407f844f02ba056c368875b0ec2067c36a8b0681ff02341e8838300d229ec1468b030d16004400985f10107040407f808306b50f6e5808159031a0fd41ed81ba887b1dcc2fd43cf960215244ca818f0fe229221dfc575079e0efa17ec159037504b67828f091e421c3432b855f087a0ab4499845f08ae0bf432e864f0c2a27b4096893b04163cac5968f1a88af3c14784870d0abe10f422b82ac965b3c5420284d695af26541ad4a71847a2c12415c661105525160ca8ad6914f125c4e745b38b66056c3464717849e057438b88a6924f15fc20c41f58e4e082a09bcb0303ea04da36fcb0309e205c4388825700c229c22fbcd29052e002c1348d710c5a0adc4b48d6d0b32255c172863f0c8239a472987750bee24b209bcb0304ae1b7a05bc137044a02da3b5ce850cc225122f8caff018a17c230ec7e30ed517b630e87b1124e17b2595cb13046a0ed2594c1eb160500b6016803908c92c9e4738b1291ef23dc7238614878b0f541e242a987ee13b41544711960601842788710909f2c4414f884e922304c40978b090f522bc22f9cb0102ba24442f948a7914e2c021ebc28f0986100c39383d706121aa2592c0c70565294e5298a311459253e16c894f07812c8e27984e512912c8658988cd015d099653882649637391c586863d0c7e241c27c49f58e8a3a3240fc81f1615175e14985d6863b2b144fa40b183d202c418e4b1987aa0b0444e4749961a0fc43a44b179606349c2da8af8962b28bc4ab403d8fd200f45804b0f8aca146c2e6484390ee210a0fdc1fb0d7d147628e8b8907b907760ee860c89530b6426a84a9144524fe42c8896878f24fc17440b596062c442c483c7016a00aa2cec59d1d592bf6588829d08fe2a2a31ec63d1c8e394a111c6e7143d087610e82230215166e15b859a8f170d2c56f44398aea15ec58e410d80c20fc40864431886210e40dd4711960605c43c542b589f218fc7298461056916b62d6892c839307243884af99a622532212c4251e4d2bb64108491159d0b3e58582cf007d2b7e3738a6e95972a5c081823d162123662b288e70a3e2362564c021004600742a48a848b6703c42d185b291c30b541608b0b07b3268c2d843cb87b20f2a0dcc0f100d606e2019c0331615122e584880d091521566c28d9a8fc321e4528418595762b2c0c240a5946e02923b5c8030fc1077e44388dc82bf057c0ef446b91d611ac410420f947228a20f0c5651229029653684d5041e2c2a033c05903ce0782015cb0702e200ac3b58a0900ce02923a4cb0d053e2152207ca5b081d09f6581816d09e20992107c8e1041d09e613e827881572c3418484f101561d2227bc4f70551083e26a8a6d041d2a8e4438aa28dcb107c3728af8902f358445b475f9592205c52c875e926f2b7c589482989e620a22cec9371d5d1006452859d08012ad65478ab50b892b3e52d8a20923b28fc57648ab83e22c7217bcb0b051e0bdc4558aac8ecb13542618a288d5f26c411a82250d5d1c262a885490f8d184658583df00921a221cdc39b159d09fe13f8278854f196c6b0860d056e1c242fb8b050c220a9c1238401000a02b21d8c3b10ec91f4674c85a51d423aec75b84e7900e1f64243c30509cd09ae1358487091a181a2b0cd3d1a7636346c782470fa21582250c549123a12841ff815b0415128614684a08337075c0cd826488472bfc12787e9084603ba57dc6e516212be62018b1095ef358430582b712d121c658984750aca21c257ac4eb15b62bce01089b2860f15dc1834af190160aca577c34b0d0900ee01d8b0c908326944204aed90f20ff201bc0a7006d2bae584866515292ba6584880d142d2b9e5848911119d020e04181d695cb268c52d8a288b6701ac2d986a4939f273c303444d82b210242264adf93322b7a450caff02322282001c4af00060ba2052c0a502ce082a472c28d08fe23ba33fc67f11c91e8e11287a295c70e6c3724ae187ea080a56fca970f8d2b761e889b285df022c04982ee95b713ac5324ad98aa215240b04a79846a2c4a1fdc5650d350b4e53c89b280ab079c02a811b00860fec03c425f85a6097a56bc203081a016a56acb070dee214c3bd85fa83a70a140e948099616256c4044ad396261524202839e95a32c442ae84050f891d263a4820a959f2b042e64ac78d4617e2561c7d9128b251475c4abd8afe0b5450f4ab982ee0aca55bcb13133214e2542c40514cb082c0d08a8481a705cc0b88596819f033c069837e94c308d43744a4380be2c0250fc34b11f1280606c80e1088d27f612b806103c127ae26284ea93672bfc1ad8a4304152656580815b03c6))) (q (ReplayFast.packedGroup 6 0x1e343b44863909a256c2f54859960e202c2cb485185160af2225c44f16da112a424cb09000e0aca2eec8ad0e4e1772421cd8113f5210658881710b1221c2124c249129a23cc41f89d6905b193c69888f3162e34544eb466b8c1224e468a85b51652344a314c6290cd519ee32d878d0c5a185433d48298cb61e3431687690cf5205e5408afe850f0a1c58842af8c9e0aba401ce6b11e91dd673589d08c8339ac320463d8eea18f23eac7751ca913e627c863c8f7313e472a42b19b320ac23d7cd9912590a5e14b8d6e8f330a5c6b8400b852e002a060c0c11add1e360608d708cb70304005460b8cb6182a306c65b0c19182632d8d6c856f0adc3044621856e1882124c2490c110f5e16183d6816b02d4583402b80562c0a084c109102d17c63d7878c8737004c2f841cb87362c4a0e4c1cb03911e1e5718b128eff285c584477b95e22c223adc109116d090652d824083bf21e40ef471b898a21422f9c15b0be51c3646a8912878b0b041e2470b94fe2bfa107c999041d18e655387b88c03237c3a045ed953e2c4a100c2011625117e0c6845e88630b6421843bb87762c222edc62b0bd9147628e8b128a5f21dc42042759b460adc31080c1194614b43918a4f0c02176c13a89570c7214bc32d842d1a291bae2798ad10711195e51f83fc8bb7180432b452f9a522c0c65187230bb5149e6d18d29052e2c1c6bb8527056e09d450a852e8dab09a469482970c720adc4b446d18ff61f52361cd3108022532358cd29052e09a46b886011aee185415b889105c91a266b08689056e1884060800b1b4635bc316827512ae28bc5278c8f0dda14b2344cda31a2a1e14060800b1ac235bc316827512ae28bc15b882c8cd718b4335465784ea195c4ab467b92ae09d2335cb1504e9198e51f86628a5f14bc4ab466390f2288a32bcd710ed1193e12486208c7335c46b685988c2b2c1c6bb85a710a910061238ab310da100203ac28b00e918060058d710c59161e11287548403268c100452f9ae23614375452d99461c8c15745279aee2c1c00586350c5a169c6b18d6e8a0b2c442018afc89ef1b4c06244c185820b5448e8b0a8963017c4ae4489849e233a22fc16d0a09115e300845e886313cc2588a2487771fa42f743b990d22c021c0c2d5113908fe1f8823e800f001c57f4241848213cc58181d716be20a20e9cb0302ee05cc53941c58d221b9a0a7c2c1135504b67428e8d1d423adc3ec812d051a28041c04007800e15fc58682d5143d03fe0e985e8816f036c22740738cce1ea4410878680b71ac45214007800e2c3201bc25d07ee13da003c0ff1346031c01b800713462b0451b8b0b137e237c3358b04806f288c16c898b07e20e741e84007934603fc03983bb006e2b0400380ff018e0b644c583f1073a0f42003ca23016e001c3d4800110b218e40308b0109aa02dc14986c90d2e2b82003c007077601cc01b84d5018e016a05bc9a31091016e0308b010d2e1e2c4e3818d02b20f6c294805b03760714032407381fe268c22b807301fe268c56088c1029e19ac582407394b603fc4d1807309aa288c4c589bf09122c2a039c9a301fe115c5608849134600dc03985230a5a104c2088431077224741e28b0a80e713cc07f83bb00c2268c01b80b705b21ba458589bf058a1ea442c8639052611240398b0502ee19ea05bc0ff000e0eec06384c109e6018406386670cd220843d4891d016e21645858a03052601d4393830906b6292c5838a4d02ee172c3f48b0489830fc41ce83d089130b64063891d07e20e741e844578b5e2884585898b137d10c616c82c503371ba458540ff877601844d18037025204bc10c843109e6296c22b8a2309aa03fc3cd8b0481ff1e2c2a48b05047a03fc10c86e681ff03fc10c871b033503fe5808a6101fe00fc59f808f0fe21e5a0cdc2030fe20c8c0ae88530bc22c1c0b982570335117e4f7877e81ff298407f803f0615115e10c803708ae254c4df4457961621e43c54431825e04a44d1897714422c2c4a989be807f2c2c147803e8777268c5818acf0b622c2c4a989be800f2c3400383bb16160b041ea80490d110eee58086ed16090e761e085270779001e331865f073a08242448001044a19943af89a3006e2b04063849b110e16c44218a610d0602dc581834b07a22c0414985490f4201b41c6892f072a2c145468471000e2c344e386c90a4610e410184cd07b50e76332803704322c343c54383896e20c211fc0610e15020e40782a4806f2c141ce808307f227345868ac111be021c583854913461e643348457070608fc10980c7047a102c01b83f9139a021c583879b0a9202340068011061602dc149837f07be2c2c4d188df0f322a4c54783ba806f1ea437b875b006e1dec43143bb94a60e3c3f188030b950e760438b07001a00440418457070608fc4d1830b04262b04063839d01361b0c2978515160a1e6c1dd866911be1e645388b0d006e1ea405b829314f50eee04180c7138e2c321cec083018e0e7404381d516062b041c1823f11be2454151889e873b271c5864037960e268c3ad83ab15aa05745808177101613143ed8b030892113c08c8191051a00dc21843839346023400680110616020c56080c705b20eec46f887916160f7c546839d160908fe11f879b160908fe0438b071346084c56080c7047e19a446f87990706) (q (ReplayFast.packedGroup 6 0x2c4a01bc57b0ab600da24acb130da61a5456941c9962213c41f88a67109e05c411f86df039227044fe422b96260d2c11542cf96160a3c16742ef82ce05b44ae820b05de080a09fc7850cb618d431d82b71c8e2c342cd89391b0227ec58d888f08c2190c32586510e5a3cbc78f87bb100e3aec752898914e61f4c4d6813f0c1d1146146849508a10fee588873f07f60e22241c48313a506f62018b01032205c434a853f128a28640de4a47801618b46b08296898f323c10a43e3898e0f8a436c96b0ba920f654082688e9334a4339423b84760c22381c70310da2d4227ec337107910ae4cd84fc884f10ac2138aa485c70b8c45645a38e921dd2095c1290256242a0dbcaff16022c2c02484d3036e0b041ea85a2947b008400f801715fe02fc56e415f831a057a509c32d134127a656787cb119522861928a46886f2c442028b23086e16220aac41d02a91ffe51e83fc858f0b1c141458589a6228456d42838092134c14189008b0316142c0474d936226bc3ff45f98fc6284a2d9c13d120906e65808aff16160f54024874d0b6506de5808aff07aa012426981b7018a06e20a3c20b13d217e20a1c0230042033209ec13d0286216a0a2c145028e216a5abc017003603325a9c17707d5034606881408b832c442e284030aca170219ec33d056d218e4318b0a96a3219c05645159c6221ac2b68774839b14542a5837e81f7073435180fa92c321e42f78667165d18e64b0863895772c1c72e84e104ce2aec0e941ad80a206b25a7c42d1a512d3649c86090f0634542168d289433022434548d7961601241ef828f0c222dcc46b43c586960f124f7c09b03a50056583862b0f620052306cd77160e24d430687831432345240dc999020d14ce16a88f8847308e440d448f936e14ca049c48f09dd022e049808b13de114a5a5c8f71d192d260438ade968f34c43f941cd960e2b340e64b458d9a1172527cd79149d2d0e30487431271105e58582c1065a105a5a0c6c9136d0ad6434882912ae0ad2312c7b10c4a1a72543c939056123ee16a857f150d07f60fe88fa822b02fc08a43cd819208fc101427d8da6019413e80c8808f1524269828f079a0e1c59482c10e4e0c242ee804705f12cfe0708544967b3a144c44b3b92861dd259cca3f1449016e16a805a966f03144e34b359c62223a0e2c23f03892cce06385ee965f28dc2868a22965b0d3c1a6834715b21a9c1fa4b1580da2b6a23cc07108a506be5028388834706bc0d18478829f0fc40a748e9880218246c042b19af2360458a82b08e3b2a5c38e487b8ab20fcc43d41c7838e23a2594c28f0a9201b258ec3df011a2bda455c8c714e510062b5840109dd0e5671d81e2871b3ab475783c7072a0e344554a4f9272293a479c939091d0e461c880ac893718bc24d41e38faa23ca0afc1e302bd2c566b08934870f0a3c2a4838695f7270c3464af7851e15241bf4af19ec6001c7b04ae385822c324b9c6451d1a192c753897295c3031c2f74115812e046408a4ad58fe21142179c2f316152b1e58184b10e212a9e26184d514452a7e27984e314412a3626a84c514452a06408867d1a2a0ada05ecd27160620b43c180bc8d4b1a945844a7f8ed228bc2168d6294e726243a3880294e316d449c8a618b6a368c582842d1af2293e6c084ee905720ac3ec406f960e025c0374a498ab2154c58e4a438aca1f12243cb1109c61412180cebd1d6e0b9c180848692e73c1441586610fb23af47848972942f107c2018afa942b2c24332858e941b368c5818b0103d609a449c8af709dd282e58084c5132919fe33f8b12903f221c40f47b98b1a2c0a26cc6151ac628ba117ce3b0f7108ae2a4853c80c7018c26c410b845608bc0854a0395fe1c8c6478ca31b462c042da8d13160a15a42168d789403214c104406f80de1f6a4fac75115fd27be03887ee812b2c043f4809482a7003c34a815293a3184c2008568935738f42b6482b90561daa4b4cb1108de2e1c239495d82e205b4583830b14d51a6634c8b12864b13c403083f106490a6e10183470535074e2fa835303a617e242dc85b16160cbc58640cd819a2c324acc7490c8124ce585820b0612105a497c2b7162e345220bc3d5082d24b62b6873b10063a34489482d9a4e20b2489cf1714b923ce40187499c8e393a0a4c14916ee0c6a233c3f10f3d0c9e588840915f902ee04c806106b602ec233407596160c9c03a40bd92721ca430440158bea02f42fc4013961a005400986e70e91066e16c82c1033520fe0bb82b2856f0adc4a688f3107e166a41ec68b141a082a3b7c4d70e9509961328b0289df3584582856b0f5e169c6bc893489bb13bc26e474d85822c321c2c83d070a11ba389c28f0a9229ea352c0070b7d19361848417808a1a921e4c5c90edd00ee20b83c90e2605dc5828b0d161212e45bd86ed0fd219341f8803a8e272c241f587e916090f2620b857f0e2621f43a683c9160900ee5868b0300ca00ea47acea50c92192c52b8ea114ba201c7938f2909fe282c3ec80031d6d1fce4a68743049113fe3f984fe916f25644aa4417961a0fc420b48ad926a1d0c30641ef8d16082c0f783b8913f27d452e4417947e268c511866305b22b0420b8aff07a21b1c1e04417818e0eec5824237882e0a7c11b48919622138c54544d980c213622efc5df160121c64ab8b1a90d3) (ReplayFast.packedGroup 6 0x4840e981851325071e10389430b4619140e38061162213c42b2855306720c6c151829d08b2291447688f112320a2404d8940838f07dc4c987e91a2a3a647528d610fa20b8c1b940538232014a064cb0d00c202fc5bb82d9160e054c0518b0b146e2c4427880270056032428c88630746288c28681c90cd219e419a8ab9038d032605f8b0d126e03241d089c68193054c16c80a3161628dc511841f004e02fc5868b77162224dc06485750af6072408e811f023609ac0fb85531492079408c8b1109e201845bb828912d2059c105833306350a2617d84cd0bc507de588826b09e20a1c0b386fc8393286c07840c9926e02fc58689c681472c4458680a3004e24dc02482c10192072450a86de83932c344df89368193106c588814f01920f340c78800829f02fc20e40a3960e028c0a78665101a0aca0a7cb0d137e24da051c15300562c1c2d38b0d065e1a240138c8f0c4216940f58937194614b439189bf129a1e3430a81f71b462d3468a895713be18f474c8e47118e27c43218d610c1a184c71e87450b463a94051802b004e054c5868b11126e26fc28c8879165e19a433c82a88147391c0158b070a321c8c0a9881b1ec6169c6bb85a51622009c0f58f371c6625bc7478ea106020ae469488810145037e4268a3715562c442418aae81571184322402b96222c3401386c9126e0d2c015899901be02ac015899d1336265a06fc495160d00ae0a780ab16222c3427880270d92054c49b834b07a200ac055814f0cca22e2015cb070836285401586c907a2063424480c5062e140c53687e68057095c01540ab804e2c34364814f126e08e42c4899b133a1ea44658937029e2c342c4841f01be2c44009806109e2009c36482891d0a323c310865b004e07ac296894d0f1a18b458680bf02a624dc2c4841f039218540558e310c7634a410a8939016a2c6c230814f161618e458880131aee26744cd87a90d9208e438e8f630b4e01841f88723194613c479b82b3138218744e18ab9052a28342ad880f0d4619dc08682651a2a0e543a28abb1d3201440b38e8d1d4a3a84177864908750a262b3815081bf01841f880bf162213c41a5829d0e6a281c18d83b301be0cc419980dd051212fc3d085530a8e245a154ca3d017e1b2402482a9031a270c1a14589829e054c0558b0b146e21e4511441d883a07220a8ca3d07a21a2c1ad8151091b0e6c101443b9c8e1c8c74281eb003a0ba41808d611b460baa055c027126e2c3451e806107e202fc58882c1078a02ac19085750af6059c1958329122e154c24684050df90aa627882c1142622820a7c0bf0876266449b834b1622009c58686c9092a10ec4ce899b160e053c41988b8829f054c49b8b0d1b461c8c01381eb1946323c58386210a5a25345a689df0f1a185405a814f1c623a142d38d770cb618d421984f908c20e54588843b13323d8c7618f37137a26e415486130b1224dc2a4806107e213c41a583d1004e1fa43bf842d0b8e27d44c9817706fe036451382648b1334546b082e28ab72c1c6bb8da3119634a44f6879d1a29106e588841b109d140e024818d09120d0a222cb110aba13c4364834b0d222b4424a8405014a0e24294808888772c340a98937069602fc537814f05b22c2c51b8a2285ff396c17f8aba83df345415b41db8fc61fb42ce4151831a05b40ed402782a62c0451c802702a20ff44a98a9482a3054c0138991161a2c0449b834b033629ba013c153160207dc58087e9004e031c2f7402782a22c1c49b8b0d160228e42ef86e30fd22c440b8834b07a213c42e5899f02ee1cc411f8a4b08ce0184388889b029e075c0138b0b14d207ba0fbc7e90bde1e944a986670a1a23aa0a8c153126e10ec2bd857506962c445868b011472177c41d87e9017e2ba43bf842d0bde05dc0a583f100c2264c08f811d04d605442ba8b1109e20b4416b819b083e1434109820302da075c37e81f714910546537829502a110ee0a9893706960f445868b01017e271c4ee829516150736419892482a7054c2bf893682a7054c205893682a7054c2ad8b0c814b1b2405241539602054c02f8b0c82a724dc58085030456152c0e6823d07a20d2c2a4837f050a11140a98b371619073658085031622139449b822b16220f441a5855d0b121a1421d81cc8b53259449e41bd936e06f202ac19104ae0152281c5030afe24da2b8cb13158a2c82281cb07161a0b541e88381143e29aa273c73710b111ae5a28b0686e722bc7474345960e2aec315885a85b71994063886085533a1472387451d1a3a9c52b864909ce1dac4828b570bba3a6475042958fd21e944b042898ab20974154403580c2066416d8034847301845838257162208e4583817106e508e65348b07162202940b8855d09e206341028238814b2c44347884f0405028e4a48a5b161a13c44058b250fee012449b83df0a06232c33486670fd6143426a8a39014a0a4c144889706b60a8c0b389690ef2028c34641c782ce09920a8cb010fd217bc0a886670f9611aa0a8cb010fd228e437181510bbe16a43d285ef0b960a54333880f0bb214341a281c7145101ce334857100e513fe27f87d90ed617745ab89048bbb1dac75b8905027a0f1a2adc8fb126d14fe2ee8386870b0b044c240b5960e35dc2d3884280572c1c2ae81710d2a282405a802b0d1e013c1c2448f891e))))) (q (q (q (ReplayFast.packedGroup 6 0x3454124878d0c2a18ec13c8b0d1b46255c27c87230552277c71d87d512b200bc2d2809f052a1454322864b038e3c54157857b11f63cdc1f8822d0f363d8c05f8a3d057219443968f2f1e3e1eec4038ebb1d323a9215cc0611e4e3ca424c893b093e0ae448b41c7804e0a1c13c8b0d055e2dfc04f81df147a071a157c0bf161a271a14acda3160e169c6bb86131ac203ea143c09f147e2c340734279813e2c0451f8b0d01cd027e0968e311aee328c327865b160e169c31a8723005e169476180271e0a2c4478b844104f215fc79b8da308660a545808d1503de1e3430a895709f20aa44ef8e3b161a1f544ac82af0d922c44278806107e215ec2ba8405017e14a428d845f140a0a1c3f7810f04aa027c37e846d07960a7c52080f2855f3d8c15786450c9619443968f2f1e3e1eec4038ebb1d323a9215cc33713410abe7188e3b0faa368c58385a71aee1c8c65185150c26358407d42a98c12323a14ac2790af615d40138b11080a2c1c05f87e90efe10b40bb8295161a0fc403089930346047408f81f70266141c52484cd089d0a560968e311aee328c327865b160e169c31a82791b4610cc2168d291a621fcc3c6861512ae13e401787e90afe3cdc2bd8575004e2c4422084051e2e02fc39185a51d863c1468989d7161a0fc44c9811d023e07dc74c851b14923d8c3eb893913be38ec3ea89590c86192c328872d1e5e3c7c3dd88071d763a9428a86131ac203ea0d7cb1109e206ba13ccb0d017e271a096c9bf161903ee1718c8e81932c1c56680fa805f00bc58589bf161900be58680c9025a2c04017834b0d222d220a8c28d084d00be0138b0d019204b458086c9052a38c401788fb1e6e34543c281eb1b463a147618f05160e35dc40c8279161a009c064812d160e00bc40c8b01101a18cc34e87b50d9213c43698ac90316054213cc2a9160e2034319869d08b604ac7b18af1134609e2154c5a703de34a42938f150f1a166c30a893912ae277c27c83951c7611840e18e8d10d62c040f586131ac224d214ac34b008e1c4c3f841c394ba3c9c79484a3038509e63d18777091500be58680c9025a2c0436483d11622101436982790aba1a4434a8aef014a13dc222808d005e233a13cc027019204b45808b07101a18cc05f818586960f440ef8a3d030904b63f488ce81cf0d2c0ef833f07f90326586834b017e077c1f8806114de0cfc4e383bf0af603240e28b4908ca2c0420986570f6e09ac58840c9804e2c341a581df07e20a0c073833f0cae071c78a89bf1c6202fc4e38da319462c1c0f78b0103d61c8c6478b4d13be193c3c6861512ae3a141ca85a70cb635dc31a843309f2118468a857b1e6e29bc16b82d1077e01842a483d11d863c141fe85f909aa28ec5188e4704f21d140648e8d1ec62bc47538a571346238429188491572270c3248807057616bc69483db101e1a8c0878677062e1eec279878b0b3a0bfc2288a2b01aa3a640ad812c85132cfc3d34279960e169c6bb8da30c26358417140c99c8e38c471d8e851d861d147468ea70c923a6406441c786960cfc0e384d507f9071e5808ac9080a15241e884d707b60d6c13c40e7804e0d2c58683f1017e271c2bd89bf1c620efc19f8ec31e0a2c440e38ac903d62c442208405137e38c405f89c71b462c1c2d38ca30c9e196c6bb8635086615ec1a5833f1e6e0fc41df872307a23a147618c8f147a29142968e47067a1e345a68615016a277c27c83951c76118472782891622396c72e80cd067228140ad816701cd0a264a18e8d12263d8c294851b08be07dc13c4283817e046404787ef00d21d4213cc39b0f15071e0138b110882101478b8da3160e169c651864f0cb635dc31a84331e6e3a147828b011a261fa42168249132634a43c681f7023a047c4eb86150a36154c524866f12ae3d8c27c84610fae24e44ef83951c76297474689431c8e393a0e1ce9911e906165888ac9080a1524244867713662bd40d08167031613543da84f506ba11d20a9c67715e9053e58586910506080a06fc2af129903460ad8308819f1fa446740c99c623a144358e8d1d42295c403830509fd030e3f488ce8153030c364834b07a21a442a487f1018a1b9c13c8285019e01b41bf868b01a1028e28c8820805726ec44d4027926e0d2c013802b05b2077c308402b804e2c3446b81530056264451b8a22809725e445b402b80562c440138153126e2c3436484f101462c2c51b804b08361a54029862f015203245bf8a2311ba107c21b839e8193054c49b802b16222c3427880a31616012c01380530c5e02a446e893716222c3402580270d92106c34a855d091d02a643e88870a1a1b6c06f405388361b24588814f0799012e1e8893701922dfc586806107e2012c583802b01462c2c4268a37162213c401386c91556226c464895b10f21ae419080130bd624f4054821f13ca014a064cb0d009624dc50f40539616213455586b30d720544295886680972c1c025815301462c2c015862f05b204ac597404b961a2ddc16c815300562c1c40d8f63191e188432d85a71aee18d40518b0b109a28dc7188b1109e2009c2d281eb126e3cdc651852d0e4602fc4a6878d0c2a18ec064804b166224f440485ab07ca3b0c51181c3083e391c02989c70aea15ec6d18b4d12ae277c27c888f1c76256472781c700c22c1c3d885db0c56) (q (ReplayFast.packedGroup 6 0x253c0cd816b14420904580407f802a095c05f8b1102e201fc5868467047e292c278810d0d920684353847515fa085c4fc4041883e1a9c384834d14f500665888a3d03420a3c2698041089a0d1c00c8041162228f40d084d3051e11341a383d1017e1614275854f0a9a26cc04f808d073629f408e811f09b901fe00a8b1102e202fc58087e900fe096c20184e5161a119c52583f10a0a0b540d7820b1326118c2ab85770972181c0f689fc814b2c4c46680b0813f1d5c14d407f9946193c689824900fe368c414886912ae00bc5898b010fd20fac79b8d79002a2c4405f87231ec2009c04f834f161a119c52583f11326047408f80b11d0a02d458881a100c20fc42788f371a26110478b8ca31d863c1464780a10c7a1184061841f15fa06bc12185630aae1bfc0528e311c761f5449686131ac20b8a061cf371a262c0476188bf03361cf439a8e471a5202b44558569113d02d65858e3305820cbc19284f9048611847198d131622110478b8ca31d863c1464780a11c760e5452e8e8d128615b43098d6105c502c65888b21131a15940d740a5899614ea050cca31a2609245808c8f113223a204fc3d1005e2c043f483eb1e6e328c327807f1a2609244348d79002a2c440b8802708823c5c12b80bf1ec23b0c7828b0d08ce08fc52584f107e2043444d86bf15be3a640d08993070a0b6419384090dfa0d6c5858e31048602b42b285630aae085c0ab8a3f1672323c59083ff0bca1cf4742811701ca0f241c68d29027d01fe00a802f16262b145868b11017e119c11f8a4b07e2018408581af083e10244258ade802b00bc5898b07158a005440686330bea01fc46189a30926116c3bb81cc80ff00bc583801516262b14319880d0bea01fc58983710eaa05843bb86d080ff00bc58386bb1d0a368c310801516261bb40f7878d0c2a255c33d8ac50c6620342fa8d611ad6277c31e8461025601fc0c0802716222c342208f170c4e216c1e88f611d863c1472388ab14ba3a344a18e4f1c76228c718409d91ae2c0203fcb13158a0d3c36381610ff61df43574019883e1a9c3848a7a802b00bc58386bb07a23a145898ac50b4e35dc7b08ec3004e328c39180bf002a230c4d185111526212c1b88b0d07e201841c2860111362a244a780c9161638c401d88e10d0628845808d151a521ac413486d51c8e13cc52c81eb13ae24e46c080b509f21184647860f135a0e5471d8b071e0a17e414a859d068a1cec4828972802b02fc0178b0707a22c4c5628027162200545858b0d07e201841c282c1082e235c58c8895069a1b1c5808ad9083e1fa45a98a1d00ca02741eb8797035e006426781230b0100565868b11017e0f4401380150d9201fc58680150d9200bc58386bb1622009c369806107e213c405f83d10fd20fac2168b53143a264c2fc880f0d46068c03282650236047408f81a1013e059c0b680a10dd226cc1018347083e0a3453d8889035e0ffc2a7854d024606a426f407f9a2a01fc544881702b20d1a03fc0271e0a3b0c6d18ca30c9e00bc58381eb014a1e3430a89570e460aa44ef86bb1d0a02fc58883f10d9201fc718867b0c7a118471d87d50882169c6bb8f611e6e24b43098d6101f501fe14784d3165a0e1200acda3161a01841f88b1109e2009c22080bf0e46328c0178b070d760f447428b131ec23c145808d130fd20fac2168b53143a264c2fc880f0d4634a429380650236047c2cd81a1014200542018a89070212e4253834f00fe0fea00acf370c9e09243c6861512ae2c442788b07158a35dc3748c8f083e2d0c4ef863d08c202c44f68d3b0e0602b400a829d038102c678b8ec31c7a1f540f1892d14ba38c44b38e8c8143009c0d0806107e213c45838b13158a0b640ef8319064202c41a7834d0d8e246448a820b02c22b6404e841f03a206740b38a93014222f423881d704e6089c042844b068102964a681ef169e34c204fc4c50322100c27287e9085a2d4c1f481a1097a0ffc00881b103660c5a017c09f005e030c0738b0d16021a445bf8b48805f039c0178b01161a2d0405280e7005e2c04586869105a22cda052c3f10b2900be586802f137e2c2a017c34b005e2c341f88594805f00bc0528b0d00be0b6432b40f7947e1fa443640a581ce2c440b884050aba1adc04f802f161a1bf420d8a6708fa06f4580822d0d222d0436480a5018a1a5404481af0d16016402180f70aba10140838537085e10d40da824f119d03de0e3857b026601e419b843904a2092c11880f6838f1a5458086910aba10142c1842f086a12240da40f7809e03da0dec6ed013d03f668a82b681972c04588855d080a032c37082df05ba11fc0de40e7813e039c01780bf160e2c34566845b0c6603f45bf812b09360d643408b0b07520f540e340fd960e2c34319880d0d3a2b3422d875f0c5e03f41ea82c107e20ef207ecb0b0a5e126c443883301fa1a7c2f88857108e23443ef81fb12f61c640c28a62838f0b041fc83c0830b1fb451d85d4825b0f44369848c81cf02fc013812d013e2c1c0738b0b0c6620340c241078e9a041a096c9bf1619039e04f8b0115d22c1a04fc09f161626fc586409f813e2c34073869116822d22073cb0d025a2c0451f80e6825b027c12b80bf162210142ae8b0d08ce21840d7409f804e3c147618d771946193c32d8b070b4e18d40968e31050e) (ReplayFast.packedGroup 6 0x159434d8a650316020415180e900c215742ac8b07006a181c52683ed04aa292203ec197035e159434d813700f9065e00f8af280fb018458884f1035e29942b2802310e601f44d789b10f522ae209bcaf516aa06940d3870b0b2206840468a771381038e4e081a5033e0c8a03ec68b141e082a034c45d0b7a12044624053961a2c4427880311602009c58983d1069608b436480bf07e203240298239050600d408d8187132500d60308b1109e22b242a481af15b6082c2b28553099a062c30387b513de1fba018c6ed00fa005446f87e9004e00c401a88bb161a038c0618b0b0586130c03a828f07be1c9c3cb835b011e2ccc03440e3806a005407187aa80f3107c2028754806b2c440188b0b051e01f41ef80150fd22b841f581db02ee00d4586886100f210242038b0b002a0b040de83cd154e00fa03ccb1109e2210457e848100f2068201ac01500fa237c0ed87e907d605dc58387551622101403e87e915c200c45858b0d00ca0aac01a83c480f302ec03c40358a3606ba018c07d002a00c43d28035077502d637d80b4806b237c33381ca8063074403e8b0d0062065c3f48015018613a40308b1104ae2ccc4308afd02e220743d285cb0bde199c09b80350595065e00a8b1102e213a43f485ef0cce030c57e806104ae2ccc430881d0b961c4439883b90dae12cc39e8a3f03b628b209bcb1102e2000414f820915161b5c0d083b90e6204da01ac015162213a40618afd017612040ed8840806300c4583842d16222c343f4803503c601f40e88015032d00d65a9806104f900c63f48b53002a01f4583842d03a22c445868061158a078c0cb80c30ec6110c0cc8031006a0c2c0ed887283332c1c56281af0a3e076c4394197960e2b140cc81970616076c43941e3802a2c1c03e8ac503a2078c2bf81db10e5078e0e88b0d0a65072e00381ca83c3130c29d41db8f4a0eec333823483a301f400a8a3f0cc612b44d887a90775071e147853e8387368c0178a610e9107063a18af8836b03f4156416d808a0cb4176406980d20df203ccb0b00c22c44278832d008a0bd408d807905da0b144c981f1099e05b41fb83ed061a08ca06fc2490e86037a034c069036a1f6a03ec01515d601f4589834b01c615fc2998b0c81c7005405f834b07a2009c2a4891d16160a3c1c38b29163a2b8c58683f100c2287c2bd8575037a0ff417b84d506120cac071803f15aa127448b41bd92a62a5203ecae7002a2c4c58887e9161a13c403e83b303d20a8c0de407d80c20fc436980bf162610141a58549110a14f450f8a1d160e0b5c02882030b9601f41a841bd8aea2c4427880c900c20fc400a80bf080a1fa43bf85ef13261a8c4a5895103c207da0dac1770b9506ce58082cd0dba0ec41dc41b186ce0dac3c4834683530da41b283f4834719540c084411e29055e7848156816b02d4106419d85d63ae4137419b9d6e0b9a0c0c7bb0ca5055e3dd8f2082833a9c75e413f9d4a191a096c65b0c59002e005862c82573d8430c41239ec2186a08bcf630c31041e7b1861e81fb3d8c30d40fb93fe1702076c8611619039e49f820881cb124450040cf819e2c22068c83d161103262bd887a8187102c50b40b587922c02058c3570e250046008839a813f2a5c18f407f8ae60f8a038c23716210106017860a807722ac586402f856e182200cc4d507fd005676180271e0a00bc589807f00321e6c56089a30a223a1442583d1002a2acc5ab8b0d1c8e105c01d8b011a2a1b240f38043091205040c8818d1b4603f42d885f700e20c5c69486d51ac2166c71882d1104e255c6b580931e2a38ec1ca809e802b00bc58980191346124c56088c300fe233c3c0801506be236a00ac02f162600643cd8e850a22268c58680270082235c01d8d15056e18843c68da31582230c03f88cf1ac218a45178957109612240388e3109f21184549875f151e1f8c27080151e2a3b0c7828d290b36283471d8395013f2c4c28883710f363a147b08e471c9e250c74681c280e30f44160804909a60a3c07682f901a21a3200ac02f1626006428889a3161a009c3cd804111ae00ec3848ac11096005404f86c90322131412c8403060e2b6c047875107160e4c03881e505fa04b204fc5b10dbd00ee3f4803b16661d02020c07f019e2c0200ccb0d00322c4403f86d3019e2c043648043008212244f9404187a206342448316803300545868b1100fe00bc58986ed1602006446688ff0ff6163c36f401980fe00bc58986ed160200545868b1100321fec2c786de803301fc3768b011622009c3848019098a100c51e8ada803300bc58987c700fe1bb45868b0111ae0f443648b1109e200540b8801917061024353804109ee0d1c10982930d7e233c2d78781013e13ec39b85e10d9e0894443858b161e29d204fcb010dbe2c4200cce47005e1f1c00c8e31161a01fc3768b0111ae0f4407e8da3002a3a6458881711e2e3b0c04f88110b1e13ec42f8489119e258c32f8781016216bc43b87370d9d02c658987c70f023cdc5478a93004e1c2446b8e850c4213c42208f611e0a21745468a2115b61cdc52f81db0cea023c2f086cf09c201c42c3822506fa0ad458782930f2a162a04fcb110dbe2c0200cc07f0dda2c0400a8027162205c400c407f802a00bc58980bf04ae01fc56089a30a22212c1e88b0d047e0fc4544889b15be))) (q (ReplayFast.packedGroup 6 0x27da01acb07159a001c00a887907fa28ec518803512f225f44a586cd15721874086890d054a2c7c04d8229108a27544ec8a20806b005443c8007160e146429783fd146228ec56688c9121e19a43d4897701ca1bdc2798a5900b205dc01a803680b30054003895b07e202fc0308b07021a043c04d812103a61eb413382210d9900d63b9845c8027004400a800711922c444c6801304ae05c42ae8b0d09e2106c5688a67071202ec4e0806680272c4458684f1000e0054583851911922634008822d017e004c36483f1019201cc12a806d0fea00d400d801d0086268408d833b00b21fbc2a086c5149214dc0d686fc806b001c0138011002a2324588898d160e2c3405f84f101920fc4116803480e72c4427880c907e201841168b07021a043c04d811b023a047c0fb85650aa629240e981e5099a1ed424289f880db19a455c405389a61dba01bc1770b95004658080150fd206f4008894b0bdd00460038b0100222c3403680151192095c086809b074a16e403080bf07e2043c08f811d1946344c124864f00a621a4013891d082e24ec01b84c11d322c2c19786891c661e6c3918f370b4a3c141fe84d500ea082c723863f00e601f44ed89e3144101f6278838280e73c5403e816507fa135412b87cb14422b3c27985b703ae12dc2a080a7010a245422389e105262094039407d92aa323c44c84bb005e0ac4230888f0c86262436582bb0ca2045c15680fd0abe3cbc458896d1d423a340e1870680db2c1c029cb01002a004400383ab01460ff451987ff0fd22ccc586806107e2287404d8053129617ba029c3ab159a23241d4891b0f521a8430e808280232c3400a800711922c444c6801115a2299c1058031817e119a008c01516021fa45868061162213c45838b33000e23244c683f11326287408d8121013604040d781a10bb615940088b0b116a0a8c418894b0bdd00465838b1116021fa4464895b147e21e407b89e709ce00444be81b312320a8c45a847302f205cc0b381468023062448d80b50366075c0ff80d2800f005403680c3002a014c3d5803116020d2c003806d082610441e880c500f9001e00a80530f5601b40188b01161a0d2c008801500622c0403680530f5610444e08087000d004600885490d9229ec3f84007802a001c33288b9160d001e02980150f5600c4580806d000e2c34030841108261efc1e8834b0d2e0fc40454007806201b400a80530f562c0400380870fe21b24586400780da005402987ab0a9200c4580834b000e004453d87f10d922c32008c1511601001e00a80530f560d2c1e88b07006234543c28ca304921e3430a872300da009c2028f150822152479b841f16023a1478289c10bf2368c15480b114f600445868e470cf6277c4ab8b0b1c620a34212835b052a018431e8e3b072a21e400385af043e21ac23083fd14a613cc52c8e8d147616741a288350c8a241415d86610ca225b4494406d80a600c45808015161a01b447d87aa80db01b4071801500622c0458680530f560d2c04083d1015201f2036c0310102005402987ab1602038c1a5818f0d2215241e8806d050a1a54062808913810166105805909f9038e040801500a61eac0438b0d00c2009c0188b010a9203e446b8879069604dc34586910d9202fc3738203142a1a4c14281150a92038c1fe867709aa07d208ac18b0956082c18189a081f302040188b01004e2c340298015031a131438f811501f206643d540f9961a00c4580818d0322009c505808101761c7c27484c504ae01840298015103a1c04105816b049609344d085e904be0cdc19d82850f561524185857915aa03e43d0418d806202045868b01004e014c00a87ab0a9204540c6834b026d0636040801500a6009c0188b01161a235c43c8050822b095c030811483172ab44ca405184ae018458083f1017e119c232820b02ca09040c58b01031a0ff451084d5134601420c5caad15ad02060c58081160d062e0cf803116020054586805303162c1c46f88fb0401067e00a80311602014c58688d7160e062c003c8df0e4a2a3c549887913461a0c1008007056618744078455071e22da0ccc5491602008409b83db0615062e589803116022c3447d802700622c045898549069604dc0298b0d07e202fc14183d1002a235c43c818b004e00c45808b130a920d2c09b822d017e0f4400a8b0d11ae21e4029818d07fa1354028817704ba2ae42e5878f1366056c1e783ff114e00420c5c18b0f960664105835b008607220ccc99509aa288a0c5c02706962c341f8828300622c042a48137017e01840c5801500622c0458688d710f2014c4ca84d507f9062e1ad8701048a043a028cb13069602fc1f8854900c22c04086810f023a047c1ad815b079e0ffc028849d092e10e429a4137851a0a22029c03116022c3402981371622005450a86de826f014c0408b0681d32c1c562880d0c661d540b085f5135e26c43bb81cc8103005433288b880fb023c23c80f280a72c440188b01002a014c20f8405170610242038b130f7e237c3aa85cd160e15940b88b0d09e2292c237829d0d1627f40c783cc80a702fc0188b01161a014c4d086d9049e0fc408d899280a702fc1e88b0d00a6005446f8b1100622c04013807d162200c458080270a922b2457a89b3099a134400f8b11161a13c40188b01004e005402988df035e) (q (ReplayFast.packedGroup 6 0x602084c88f1d0a2c442208f1700760422112c0ef01e20dec1bc81330a89088e065822283eb24844c481f482131c140c681ed0c962d5c084805084470aec0da80508443021c111421b8c4a2c1a10bc70f0771036e06d8b12841b1b2c07681a684130d1c47c41e986c62142022cb01133228e446985df008a078a02fcb1109c60b0c20184c3051e0f5c02f855103d10806135816883ff2c442ae84050f8a19340f141fb92420e540fac64b0d9607d20fbc64b03eb201c02841f19e0a01465888f1708820142022c753008907b64c481d683032cec0c781a7030105a658886fd112205a425a41eb8122043a0d1c6690cce1f2c0d14015802a1d2a01fc5490f2e00fc3f84041808215aa0e1c8790d8101d616c807480af35e45838d271602344c0e189d7080101063918040808b046c022832d00ad07a608181e281071ef45a581430105079651f86230d82079451241e783422a4200cc42b0e29000e58084af000617243a785f30a16120400c41e589e6078a0ebc18f0f7a075a0f1c7c50711076e58884411e2e0e54055864b00a2201c74c86ca83af032c0c041d38236046456d41d19a4e040458141c9962210142ae89490dd62c32034cb0d160e04f40a2821b10b6179c03440f780fa349c581878301ed024e6938b030392024a0e6c6670cd208d20e5cca3105a349c581821501ef03dc394892a83931c8c0ee41c592b6185c48141c3905a349c5818b011a2616d44eb892a83832c4c46a83ee837b03144e7400b852e002a0dcc799001500de01b8798833306643cc41b791e613ba0dace990365069e36580cb0b4a069a0d9c16b01963a8454e419f900e067a0d7c97d0b9d068e37a8aec816b358405a419f860a00d20c0c64b100e01420abcb3b027e041c3258e850ca216940cf4081831a24841ca8ead1d5e0e5c1c88a4e806b020401a412b93562d2a01acf0500690146458818100a100d60ab81a3022e00d415640518256065c028403581fa065c01a84411e2a1bc20d6c9ab16963a82083cb3b0f7a063c0658106834f3a143de418f9d32063a0d2cd61145d041e3258807020d02064b88655022e0ab407e8081032d067e3658117100e067c15641079162060408381970369067e458819701f906763ad84571c7a09da01bc621006e01f20ccc82d0c9e2d1a01acf310069041e7978106832f3cbc01a41919c7a1f5208bcf37022d04ae79b812a827f27c409f418f8c8204fa0c6c461027d062e4f8864283131904321402f805e16620bcc9390b3105c647b877482db23dc747416b92863a3a0b3ca991535043e5548afe81c7038c4c3405380a6043a0afc6591619013e0af804e81d303a4589402d805a2c32045c4c50115004e0098b06802f005c0cb4165915a0772004c981001105260a48b0c82c717e4584415f81be19aa084c109100d054614e8850829f03641f041479d3206720a0cab5162503963b28aa70e66209441040e381ca0a82036cb13153201b205ec0bd0f06038a06fc0df00f904de26984ea82432c4c4cc88cd0d3104566d189ec80233a64008410f95b6068426a85d70a8904364cc87e081f32c4c07c85cc82130f1c3654101854e1bbc08440fb903e2c2a07ccbc70b890396072890480ab2c4c11a805481ef00bc6c040938c2615842b4404f812616d42b08d15009d03b609e84ae81cf2c1c31587b106a503960a1875881c736042d640db8a86155428e40d390fa288a067c6611585032e3018140802325b4008887481930c7458340c5899a112422780db092e082a05dc3f1070902d6060812c8163107c5c480a9880a2a82016c02d0a2d029624885b0814705dc031408b89a613540b14085946229544f34083815a1812032cf2f00c9020622087e4802300441e3407d8c4224ba036cb13158a01b2039cb0b00921f72038c7990ed101b646685c480cf099c2fd4065830215ba030cb13158a08942e6405f865a1aa202dc999118101565898ac500aa2c4a004cabf0011016651f88871445015646f85cc80a3048c156404f808215aa01bc1c1056d00d679b855e804f001c584401582da2c2a009cd7910d21b0c42a40118b661972003c015000e00440098b0d0962017c0138011000e2c3402f88fb1601009e58983b50ae2268c5838b21162215944bf817100e212240db40138022005400987ab0816001c2bf805b1619004e0098b0116220044013805502e2095c2728007002a23244c680bf006a15fc065403596262a6437f80fb01da2842013c007160e1aec0098b01002223ec58640138022001c02f8b0c8023009c0038015002225fc5858013058e012426984890d1a056406281b8804f033c00840139602033c008c011161a02fc0328013160228f2009c7e9006d004600a80071192004435d8419160e2c3401880a4802300d401380150022004c58680610d222d0405f81c5047e1b2434b814f079a247443c827f00a100d60088013161a005401a8b0b082e134c02482c100ea082c0ad804f12a606f457d404f8022004c58680351616009c20b84d3058201d410583d500920bc4195832912020a4c16386c9017e01845838acd000e00544f48067021a057c02c82031296013c21185ee80b3056c1f886c9017e08b4030810d021e057c04d811d115215ec4e785411062112c151805880cf001c00a851900da1244073885314461c5c01b4059946a) (ReplayFast.packedGroup 6 0x24c4055890506f2063c0da816b1ac23a14065866d028e0aec01a405f8cee13ac2a481c48093084408f811d04da181c2a0814e805b2c240038b03002a039402480a91e0a00b446485a512b6061450a8ca3105a193c3918879010a349c6d18549161a391c02f83d90b62070c0d783fd0f962c0468a84d5121e232c15980bf006225e42928d7900e220a40bb88050ce207f4449895710c224341c78e9916362b6c2508c8f1e2a08a40e887cf118e02743e482070ad224c405581a70576194408b82ad01fa065c45880b90365017e0248b0d15a22c442ae85491612001c5818a15038200c41d980a106962c240038b0301ca285401883f1017e005443c804503ca017c03f40a19602071203fc83f10c1012601688c916120054072895b030a001c5818879010a29444a4842b133a1ea448782b3017e01fc33887390d5620541e889a903d500b601681c11d0a2c240038b0301ca2854651882d0c9e1c8c00a8879010a349c6d183af075a0edc1e883b301522c34018805f11960acc6bc8071105205dc402881312ae218449d80a10392070c41c83fd1a2a011c26a8a3b13ae38c4086859d09f23c5474c8081191e3c147428b09000e07440248b09000e368c6b0809280930e5409586cb0091028643c8b0101420c540f240499d420aec4b68048839315245888ad103922a1202fcb09000e2c0c0728a150062152400a88790cce19a40528b2f16222b442ae805f038a0174580846502320792086c5491612074c56d81870bdd00b6584800716060054072804516020f64588810d0382146c291850f142a0eb41db83b3147a2c3401687c51509011643c80450dd1071651e8a8483832c240038b03002a0394054822b06962c240038b0301ca00541ec8b110aba1014342820504422c32054c41f0151068e41680d11945048655889b280ff2f044268aab00fd039655e8b0c815724c405540db9c8e00ea05ccd6102bd02ae59d890702e102865848b010f221f2c4e2409d83161d1c0c4407f84f624240e2405f95a6209c34a4015802a017c03f8b1311ce144203fc0150695017e5868b09000e2c0c02f8b07085a2c0446b405f961a235c586807f002a2c4c473841716160b045888b01013a068402f8b21131a15940f187c516e224cc14582bd06c5017e58480071b4601fc5898b010dda328c581842d00ae38cc6938d130b2601c44ab822f16161a2427c80a100be3b0c588801511ce17b42208f051e2e2c341978e8503da391c38240a1961a01fc00a8b1311ce105c5858b110806028404e8b0111ad028658884e303c606840f086fe813b2c2458687e9166600fa02fcb09000e2c0c50a8ca3105a1c8c03f80151626239c2f68f0516162c3419786891c66349c6d18055160e01c404e8b0d01422c2403f80151626239c2f68b0d16161fa4599803f00bd028658088d6813b255c27c88d700aa35e45838b13142a38cc6d18b011406028402289ab045e0ed459d8e8512de063c5a5822280ab19e4488805480ff00541a5403f8cfa1bb401f407396121e943c386670f2500565868b09002a2c1c0038b03085a2c0446b4015961600541ea8b0d0582226a02dc0ab106a192c40380498ca222c408b819701fa0ab201fc17710c100ce58480071a4e08543918ca31606368c6b0804e802b2c3446b803f1612001c581801516021fa40d185ee802b2c34019801516262c2c5868b11057e2c2404383df0fd219f42df817705b607c2019c8d716010056019879b00662a645868049007e2c3400a88d7160101263e38045013900565888b0916160f7c0038b03051e19f43c9804500b605dc33382db15a210142a480e5002900fe5868b0b058600fc02482f306560ca401986ad06f20dbc1bb828102420f7c584871f106e0704589808700fe1a5421080db0af201cc30380b904a6092c0fc403f9612001c5818b01161a00cc09087e903822c4c0438b0b058619f42df817705b608cc58583df098600fa090cb0d11ae2c245868b1109c62c2c16183df00662c043c9867d02ee0b6c02f81ff0241070635281c0808b2c240e68792806700cc5868b0b058222ca019cb0d11ae00cc584800716062c043f48045034617ba022c0451626021c5868b0b07be2c4415f8b2903e32b445698309040a1a54162875c808b2c3446b804480b72c2433e8793041e016c39988651315011658480071a4e2c0c0198a15191e08546518199105a2c2c586832f1d0a1a247198da31602280c3c98a7f14e204ac4d581a312ae0e5411780cb09f2063c4b781b5060a07c40198b0916021e940038b030f26199c11a81a316222c3433e817705b62c2c14783df0aba152420280e5008a2b4400a41f1926e07c2019cb0d00662a22119cb0908d208da019cb0d11ae2c2458583df161a0b0c01982331626021c14784c3165217fc41d803e83f32c2c2648501047607e211bc40f0cce2712119cb0b047a237c14784c3018622ec2844033961a2a2458583df161a08cc5898b11082a15742718b0b05860a3c0198b2903c508ce586823716162c345848007160616343f4867d166605dc430823300bd08de46b8b0084672c2456589371616130c16783df15ee15fc58e86870a961a5458082c90c2108c654b85fd0f45089e580820302b21db425e413d8256241c3de40119c8e0aec750801100a104264478b1108823c5c3828109027a)))) (q (q (ReplayFast.packedGroup 6 0x23e0b68e99041a0aec750896d11620194378819b0cba2cac742403f95822c42002c025014e2c4c0028ac1162100160618025014e2c4c5628b0712a2007c5808b05000e00543d28b0916061994333867f0fd2130c1478005007e02444778481011e082c0188b0c807f00942b280a716262b1458380c3160a2c244a8801f16021e94333867f051e130c01f87271176035201fcb0901ea007c0538b1301862c1400a80071606254458087a50cce19fc0028025158a2c1c063820b007e2c32002c4c316122c0458287e9000a09c423f815d03c205fc10b40d58f8a2c32061c025014e2c4c2018ac11621029e0168b04811b2c0458185b51a4e344c0468da50cca328c64787230eb502365808b030b6a344c3c28b171a4e06dc2cd4025961225443338669004a00b458240258ffa2c4a00fcb0915fe007c589802d1609007e00f80ef011a00944938b04804b2c442018025011a0eb41d3801f160a2a6408e8103147a06840b48b0c804b03dc5818b0701de009456285cd0cf2038a046cb0d0212023457f88f8811b009400f8aff01de2c1447f841f011a2c3438f81b0811b009449b8b04804b2bfc0168b04803f2bfc00f802d1609007e00f83af06920d3408480ef032a1314061851116221cac586401f803e029c31880ef158a03e42e285510b9a107c07b8b030cf21e1c0878b10803f2c1407785ed15fe042407583d1160e2c1408683ad023a036404686e5147a02fc07780a70136131400f8aff07a20eb408e8577021203ac05f80d701aa03c200fc025161a1e4c38f8111162222ec070820b003e056c0c980fe822313ac16984bc804b024451e86650cce19a408884650f0e2c4427581a114ca26cc1ff837511ca056414d824f0049047657f80bf014e026c08d81870b7e199413081770b95043657f810911f22c32075c0bf0afa0fcc39040d995fe02fc1e88b0501e6047c08e86e5147a2c1c0778109026a1c842bb810d098a114c07586e513fe059c06c820b02a503ae58884eb15b62a0c3e180eb035610fa09ac3f11619043654b8147161903be57f88df162600b458240a7821a2c4c07b8b0311be029c0a283a7021a2c4c46f8aff017e03bc021813513fe1f1c2e2841f0aca2c3424387c51365029e58381d514d6029c0b08b11083e1544087c4c515fe03dc0878b02826b2bfc0778043028a0e9c08680bf160a154458986e5152e131457a87ab162103be0a283a7021a2c4c46f8aff017e2c1437280ef021a051458283a715fe02fc09a811b030e16fc3328031161904d60488b13160a1b942bb83af0afa0e9c46f8aff017e03c412785bf0cce19a43c3867f162213140a7813481df03bc079824f023616fc33386690f0e19fc58884c5029e2c4c11a87c6829f154457a4135898a2c4c46f814f11ca26ca078cb1311be01ac0788135152e051c5864135962603c403586e511be054c10581350aa2051c5864135898a03844938b1115e903863d380e10269054e262815b029e15440de844e829f27fc58889ea828f27fc3e385c51622107c2b28200828b051458684c502122c442018aff0e3e1cac0c98208828b04343d5410f817e1de41e88152821b2bfc0168b0482130b5458640f781722c1206fcca30e46037a076cb1109e22bf2072c8df162502ae39a835a814f2c4c56285cc80ef2c4c56285d080cf2c2402ccaff00362c1200fcb01098a056c0dd80a707fd006e02c841f1b46039476180ab1606202c6938ab1158a232c4d18999135e26c43b8842d034602fc1708c8f16223c14651821504ea2c0468a879913d604dc240872302f238c4339895709f2391c382801b083e26644d18b11026e38c44f580ab1606005427584d51c8e3c1407280bf13623b0c093887d0296272c52f801f1622120409b801501ca02ac581880b158a271c2a48ad10a36151437e829302e6019c2e9401f9d321aec084401b846a084c0be801b138e1e2c294851b00ee055200dc22f0036007c49d8f17043e02bc74281ed01da076a03bc0770df9016600a80e501562c0c40580f7021a04a4093805906960f4416a857f07e20f0a02cc3d900b22c4405f8aa30b96034c58089c7049e13542918034821b039407b834b002a02ac581801f0036152408683d9162210b40548b0104622b6c2548a6e821b0d2c19f40f7802a368c0728ec30156349c5818ab1003e006c562842d0d8e148429c85d11a2a068c7428f0515262a3c3cc893b01ee13ec05f8ca31132058c6478723151202ec0bc82750ce60f642d78e3112ae18f478b8e4714be08bc1ca870509c2075a07bc0ab1606018656285d11016172c3c088fd00c103960558b0310162b145828aff005a19e407285cd0ba20f9c47e87810b95039633c80e3922208d205cc00715fd02ae57f80071609028600387b8813b2c2440582b280ff15ac46381f480bf38c40d640419a2a0102013c027085a2c0a003c0071611014e482814501c500d605f805e805b2c240168b07002a001c58180350852014c5868abc80a716c433c8490806b2c340168b09000e2c0c4f28b07085a34543c28b011016169c6bb80151a4e368c5888f17006a2c3455e403590f2285448881ef0ef22c9433c82b31946323c3cc867b165e251c391802f01ee3c144ab856b015201a431e8e47118e0f4451e86771592152402f80ad0b0a06840298a8d13da38c42a2810f046a) (q (ReplayFast.packedGroup 6 0x2e457f872319460774309882d0d7a15ac7238930809303840c7803d01963b0c15d89510016198c02885c30b9a16bc68a8b0d1c8e073c02481f302be13840da403d9e0a3a1401e404d960a368c0618d610172328c4168a2f12ae03945848b0315fe001c0ef80751e0a18a4391801107a2026c6938e85003e270c04e83bb1d861c2c5838d79191e19dc68a80ad01260404121819d032218f4401803d81c2041a008c0bf15fd002e035800501d10026718870501ed001e0038b270bda2c12003caff1b463c140848b2701ca3a141a68e990a222c445828d610186002c05c81411606349c42f8055000e2c2405c8b0310be05042888da30b1a20442c788cf0dda03440048ec305c201cc0648a2f0b5e01346bc895714aa2c3472380d51b1e1af42ce84e100fd001e65180110e4620b420f86a700f228bc2e1884b0b5e35e44ab8049007a13cc52a8b0d1c8e035435e859d09c20fc402e82d71242001c558815b114a15ac463803b03ea1b2c76182bb0cc61c6c0288d15191e02344b6845700bd00460618d61160a2bfc5938f051d32002c02a801100622c32008cda30186358458280b9194620b451789570c522c0c57f8723191e2c9c7828e99001601546938215009e18f408480e71af2077451e8b090a222c441e88e85034204345888f051d0a04dc4528e310c2602041ca812b01960042086c9b314ca0ba4086870906c2270c002806b0f523b0c0fd8b0d02a238c2086cb09164e14445888e991e0a04247428a6505d21c241b4800500d6247c71881fb1d8603a63d4801e81cf2c2405c8b0315fe14445888ad9101628f42e5824f0cee299400d8b0c80ab02e46938b0316122bfc2888b1108823c5c6d18b071aee03a430a89e5015601e42d380e7004a0152073c80b085a328c4ab806901ce3b0c6478a3d1a2a1c8c17287c90c0a19cc0ce81910c7a0002084c0bf15fd039600a8b04810b0aec060404b82ea2c0a00fcb0501722c0c072801f002a16fc42f82b3028221e4042804b0fda222a00fc01f16020eec5824107831e032c0fb40938172024c57f410592d60612081c3d115fd03fe05c81a281fb089457f4001830200040ab40f783da00040834035806a2bfa034c0690029013e0278b04807f138c01f40f587ae2bfa054c40b0151019e0338b1281e32af457f40578172015a077c0250e1a2c4a075c0ab156d038e133801481c304f458640a181422bfa013c02715fd03661168afe81af2bfc34440d5945e18a443840c981560322060c8b1013f194404f819701820ab2064c0730b99002e6b08b050172349c00540c39ac22c1405c8d27052d005600a8afe8183048c00080fc80b30164589401b80362c4a030c061162502ae5628b1280b7000402d40a78002067a04fc001022d026e1ec8b12813303245894097919a2c4a004c0091625025646c8b1281232b94589408f80022b4a046c09f16250226000839e80eb237458940738ff62c4a037c0010a6d01ae4d78b1280932a4c589403d957e2c4a01cc8d5162500a600083dc800b26c45894001960a2bfc1e88005011e2c2c03980b916060f645888075161a00041f8839d05b200a40248a9f135e01cc584800501722c0c583880b0b96093c03a83f1073a2bfc0138b01045a0274562808f161602a416c803907b22c442798b7109da0c4c54f89b1007a041413581871106044a024c08f00e600a4583800516122bfc013800101722c0c40585cb16022c2c1ec8b11161a01d41f8839d015200e4024800500e62c2405c8b03011e2c2c03a83f1073a167c04683d916222bfc240847f06b6061c0e2404988ea11dc0b9829d061e0f4c04d811306b6006a01ec0b912ea05ec2cb4029800a01cc58480b91606023c5858b0d00ea00041f8839d01520b5c168803907b22c4457f80310d2a00f40028073161202e4581808f16162c3403a800107e20e742cf80a900720f643e28b1115fe1fa4580822d005213b426d83130862119426a813306b6012437e4029961a1f1401882d107e22bf401481e306b60c3c04b8112807b172c0bb880b00de078c0d083110f6e02643734001961a01cc58480b9160601d401c8005011e2c2c1ec8aff0b1e204446787fb0b5e13cc01e8b0d0002001403986ed16022bfc58480b91606023c585842b045a02a425684d510ee163c3fd88cf00ea02341ec8b1105460a44471834b138e162c2bd8293162a11ec0c3813902761d9a000c005161202e4581808f161602a4000858f0ff616bc27988cf10220f6403a8aff08da00a40b98262807b1dc410c806b07e20e74168803d01521f1457e81e306b6061a01cc0730a36147c35f402996222c34584846d02de00f40f18187005200e40a4406b81722c0c5838ac511fa1bcc21e403d9612093c035803d0d2a093c584806b007a0d540448202811f01cc57f89bf1619023603985130a1e1afa03ac0bf15fd01ce0128b04807f2bfc2798a9f094a16bc03a402d8b26349c6d181b70b3500960168afe800f02ac232400595fe2c3416a857f143d000e0128b05005a2c4c01f8951160a00b400f8b010f4a2c24333867f0882100c6b08007011a2c0c2168d130cca22643c28b17018229fc2da8a871a4e280c0c880051c6226ac0b8812d1b4610cc27c818f1af22c1c7828c8f161602543f4807300063c5c04787231946001c6938e31161a0a8401884870485) (ReplayFast.packedGroup 6 0xf601c8b0d16120054588800b15fe0104583403b85b2040c1e04039961a03c201ac4c50f12056405b40259612004412780fc8017002c0128b04805700ac01a8aff147a2c045868039160e21840bb867d160900e651e8b01001e2c1201ac0bf15fd00ae51e8b010dda2c12005c005001600e447f8b0480473c140114021800a1fe405c88ff0c5e2c0c27d8a788003231c000401981720064581400980122c0c05c8b04803b169414c401580122c0c05c8b04801b3a6400e400980122c3401d8aff160a0054012887f05b2040c0154009961a2bfc391803d007600d46bc8da3007e26fc58585b1134e269458288db194620b40048057191e0082004caff14b600d45838b0d007e02fc1f8803b137e2c2c2d889a7134a236c00680091e2a01061a58b49040a023a006c79f1e5224ec4ea811910c2028c23240099c8e2c3401d8aff007e26fc7188da3007a349c01a8b0b0b62269c4d28b0511b6328c416807112ae358406180d5160e291c2198d791d322bfc4df8e310e0a223c6518ec31e0a1c8c69380050012328c1cb82470066184c0ec4009801a2ac445280091a2a275c49a86130b4a00ca006c005019a16940c58b3b001900fe01d8025160900f605c8b048077026c00a8b04806b00142dd8b05161202e4025803b161600d4052814d119500ee01d800501de2c1201dcb0d137e2bfa01acb0d0df2296c57f8035161602fc1f88b09101610a40318131025e02a43b8821d021615240374035961a2bfc48889be806713e4117870502e20624006402f81722c12016caff0086079c49e40018e0a0002014c0b91a4e291a011c441018100866d180b91a4e02f4581401d831604fc2d28b3c80273a1474c818c800b0014586400f817210b45814005800a2c04007801316090036325800c8027005401280451625003e0028d130f0a2c0457f8e851d862c146b080c3017200545818d27162e28fc6d185b5085a004c06a8e47160e35e44ab80090dda00b4048859b194600ec4638c8f126a1c8c4e8803c8013005451f8aff0696003c1a580b9160610b458386d3011e002434a400f9622077c1fe4007960228e457f80150bbe1fa42e5872f03be2892002c00506962bfc5828025000e00740078b4916190076002801d16220d2c58686d3000e1a540474007800a368c0618d6115fe001c00e8021160a2c0c647807d145e255c0728b0901aa391c586842b004a3b0c6938f1706963a145838d770b4e202c3fb802712161af44af8d15194622642b58723147a02ec0b288c7007638c430987050106014c0c780cb019e029a010c0b916090076003800501ca008400e8b0280430d2c57f81df10fd007605c8b04800f00146d1834b16122bfc1e880e51d0a3c140038b05017200945818d271d8602c400e8b071aee169c4658027101607bc00880bf1a2a323c3cc84d9049e1e144ab867b0e46077c51e8677127600840028b09000e2c1405c8b03003a2c1c008824f15fe02fc33b8a3d127603941a581df1b46009c0f78d150f0a19ec693879909b2255c2cd880b0b4e35dc05880251d8615247828e85159200d42c281c5015a1354718821f12560ff427c856b1c8e3c5c117870500d203da010cb111e2a16c452d89a5134e0ff437c88db09aa25d465181cb0042086c2b58e310f9218f41178395022a3a1409589ab0196063c4038084803b00141a580e5000e2c1405c8b0301622c340238e31004a3b0c693857b0a9203647828da315fe0f44742872303be02fc043878b043208140ac8029011215545888f150b62296c4d286c110de236c68a80ff051a328c01887850f1a06e46478a3d006610cc017801c804315240e3401d818a24ec0568d6112ae18f41ca860708ae03cc095836d1d5a016a008c0b90f9a2c0a006c82f013d0026007800d004a2bfc3c58b0c800f2c14586800506962bfc1e88025017e1afa002cb051b46030c6b08021145e255c3148aff01722c0c00e842d191e169c0028ca3008218f4072809b162203ac2208f050092050c0088f17000e3a145868e47009a02ec4638ec3001100165828b0901722c0c010801d1016172c04e807300ee00143bb8098804302e441680ff0dda328a00ecb07000b2c146d180c31ac228bc4ab80490042008c00e801115fe0f4407280b91606026c5888007161a391c06a8937009a3b0c35f803f083e00140358afd14ca236c09284db0a9a153c303889b07e2272201fc049160a24dc1468f0500460074174814315fe039405c8b0301362c440038e850e1200fc3d38a7b064e3a6406e81f513062cd2026c0e5160a2c2405c8b0301362c44024847f051a2c34011801d0022001c57f8879003e2544005808b037e2a7c22687610dce02ca024cb05161202e4581804909f6163c03980610092013424480110ced013658286ed01a2368c0618d6101ca02e458180d51c8e28bc4ab8d271a2a166c0508ec300222bfc1e8809b1d0a2c1c6bc82430d7a15ac01d88c7007a184c0908934807b24c449b803c80932c140088aff07a202e45818b090092046c0c385cb10162c1c0188b0c8093012457f801107a226cc0338b0c80932c1c6bc8b0504862c146d180c31ac202e4651882d145e255c31486bd0ad618f402680e516122c0c57f800703be01d4782872300220f4442f809b1a4e3a1464789b303ba2ac4309819101b601245828da31ac2))) (q (ReplayFast.packedGroup 5 0x260078aff07a202fc10589b310462c040bb867c80032bfc00d800f1946193c64780df0f1a1c8c0188005001200ac5888f17003e3c1449d81a1008200040078041000a002401b87c50aca009c58240018416033414e80ed160a358401c8d2701ae00f401d8e31001a368c6bc816512ae1af43d7863d1d32391c000404180122c440028037131a2c1201cc00315fe0b040f488b2806b2b1c007401f806e0114582401d80062bfc16a86c714dd006e761800380062c22007cb05160e007457f8b0d001e2c045848003160e010416a83d1003602fc1f8871f1512168400c834d007200442068551098a00d40d48922803b0074002400f960e003c582400b9d0a1b2c065839702562c3407a8e3080072bfc00f8003001500860038020808f001c1cc401f800e007a022c0070bd9010e00380588037001c00d4041800e02aa01fc0070a2100f6003806c8073001c07c4037800e025a019c00700c900be00381e1162500b600389368053001c04a4027800e02ba012c0070831008e003879b1625007600386ba8033001c5934015800e1fe2008c0070b8900362638afe800f00e4584800b161a2bfc4df8b090072002c76180051b4638c400a8b111e2e001c78284051c8e00645838011101a2c1405c80291606349c219807d006e18544ab84f9111e1ad4034800d0c96008c403801d16761c146b087c08023368c71880191aee328c32780b508662c341f88aff017e1c8c5838e4700722c2458580151622001c20284411e0a3c5c0058ec3005600141e8834b0a9222240ef83bf0af600bc693882d033206944ab8b051ac2169c01380110f822c041278c8f0cee2bd401281dd09aa00b430988f11d5e3a64019403b817228bc03e401980722bfc5868b09002a2c440058040800f001c58180b91609001e01c8b091616005458880070aba00642b2803d10fa295452f8b07101628dc002803b12d623c415985cb01a6052c2d58b05136a038c3f186370a6100ee01c8019024e04a458480151622001c2ae8b071016001407d814b0565006600c803916122c340058aff017e271a00cc039007a295452f8b091616005458880070aba2c1c4058565000a213451b8b0d00162dfc3bd80c70b96006431885f503060fc4582810500761ecc071888c80332c2c01c80151622001c2ae8b0700322c1201ec03916122c2c51b8b0d00162bfc01e8b7f144a0b64537403d80722c24586800b15fe0fc44e6400780722c240028b0b109a28dc00a8b11161a002c0158aff080a2c1408283d106961b4c2a4806f000e00f44058011017e093c33b81df14de01040d0894905ae1bf452f8a5502e601ec23585a9062d) (q (ReplayFast.packedGroup 3 0x5c1134009805a2c12003c0070002008458240078012000401a80071609002658880231609001e00a862f09f6001c4c74001800200242018b11083e011c00e400980122c440018aff00022a2400c803e80132bfc0018001160a02e464780df1946193c3c68d61145e368c4ab8d27001a035c3918009156206dc31e801f1d0a2a2402180191af2036c009803f001e006c4528da30172077430980191d0a3a642408ab10882349c78b87c50aca00a4008869b1e0a27ac005802f0c96344c4038e31116204ac150803310561bc2004caff0006003c0008b0507e200c45448019001200fc243401f801e00dc01380251485) (ReplayFast.packedGroup 1 0x161a2c240018aff017e0004003800507a22a241a6834905aa227400c84b9094e002458286ed007e2c04588871f0912))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000804000000404001000000000000020086000000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000804000000404001000000000000020086000000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000804000000404001000000000000020086000000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 85, 86, 91, 101, 156, 170, 178, 206, 215, 235, 250] 0x400080000804000000404001000000000000020086000000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
