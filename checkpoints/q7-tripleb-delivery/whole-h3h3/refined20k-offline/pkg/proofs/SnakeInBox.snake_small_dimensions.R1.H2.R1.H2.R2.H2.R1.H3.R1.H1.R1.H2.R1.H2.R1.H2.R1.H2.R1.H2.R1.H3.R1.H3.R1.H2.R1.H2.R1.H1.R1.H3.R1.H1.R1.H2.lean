import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1656c3298)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xe615c29813) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x63e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x102145) (leaf 0x1161f7)) (.fork (leaf 0x1822844e891) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1528f4)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1642b847) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434865) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3a473867)) (.fork (leaf 0x11018f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10114b) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(finish h)⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f8ee)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xba15422815) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x106a0b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0xf21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722844c889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c43786d) (leaf 0x129822))) (.fork (.fork (leaf 0x105147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x15687c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642b819) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043e861) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61ac3182b) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x118a2f)) (.fork (leaf 0xda19422825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e636c69853)) (.fork (leaf 0xfa1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45582b) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1696cb29a)) (leaf 0x1622bc5388f)) (.fork (leaf 0xea1742c855) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc33837) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x110197) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842f85d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da39471865)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61b43584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2844f81f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1a432845) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x173ee02a0)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b853) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433829) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18ff1862e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xf21642a849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b45282d) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14d8ea)) (leaf 0x1622bc558a7)) (.fork (leaf 0xea15429815) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc33857) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844e821) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1538f6)) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43685d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2844f897) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2b44e83d)) (.fork (leaf 0xea19431825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ce38c63867)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x6d05a)) (.fork (leaf 0x1d22a453889) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 52 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x150870)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021e43a839) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xe21a433849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e2444788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c434851) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15787e)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xf21642b819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023045e8b1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc32835) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac4582b) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16bed029c)) (leaf 0x1622bc4782f)) (.fork (leaf 0xb215422815) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2344580d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1558fa)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b855) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219422825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12e25449883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45588b) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x176ee65ca)) (leaf 0x1622bc568a9)) (.fork (leaf 0xbe1642b847) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d232462889)) (.fork (leaf 0xe21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61ac33863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2b9)) (leaf 0x1722d44a835)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023846f8a1)) (.fork (leaf 0x13224444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be344678c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f821) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1a433847) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a472869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d432835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2f45682d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x165ec4298)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1aa1742a853) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ce39471863)) (.fork (leaf 0x11e23445883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227448821) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17aeee2a4)) (leaf 0x1822c457831)) (.fork (leaf 0x1ae17c2b853) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021f43d85d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x103163) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c63867)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10614b) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x16fed829e)) (leaf 0x15e29c4782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a869) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219c32829) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744680d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c436851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1887092ac)) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0xf21642b849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c871) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4e891) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235469895)) (.fork (leaf 0xfa1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 54 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 61 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14e86c)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa1742c855) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021842f821) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15629c51883) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x181efc2a8)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b855) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da374668cb)) (.fork (leaf 0xf61bc35863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca1b434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a228448889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1518f2)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c29817) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2744681d) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b5)) (leaf 0x1722d452895)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023846f8dd)) (.fork (leaf 0x18624c41803) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b43582d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a632c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a815) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d42a835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2b45288d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x168eca29a)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1aa15429815) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc33827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3946686d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1101a1) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xca18c22825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x73066)) (.fork (leaf 0x1d22a452889) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x172ede2a0)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434867) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18bf102ae)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b21642b819) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f899) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x202304588a1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x19222424809)) (.fork (leaf 0x17a2b45582d) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 55 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16ced229c)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722644a889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc778bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1857032aa)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043f879) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a23346288d)) (.fork (leaf 0xf61bc3582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xea1b432825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a625c49883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e75cc)) (leaf 0x1622bc56891)) (.fork (leaf 0xbe1642b817) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2bd)) (leaf 0x16a2944a835)) (.fork (leaf 0x10815d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b43582d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a472869)) (.fork (leaf 0x10f195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1942a835) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1656c3584)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1a61cc2b853) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x103145) (leaf 0x1181f7)) (.fork (leaf 0x1c22844e891) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x17a6ed2a4)) (leaf 0x1622bc54831)) (.fork (leaf 0xee1642b817) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10a17b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a432849) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c638a7)) (.fork (leaf 0x11518f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xf61cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x10314b) (leaf 0x5702e)) (.fork (leaf 0x15229c52889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 57 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16f6d729e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1aa1742a845) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43b839) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x122814))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea394628a5)) (.fork (leaf 0x15a2744680d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c436869) (leaf 0x1298a2))) (.fork (.fork (leaf 0x107147) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1568fc)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c857) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043e841) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3446688d)) (.fork (leaf 0xf61ac2582b) (leaf 0x12689c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1b432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2644a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1696cb594)) (leaf 0x1622bc5382f)) (.fork (leaf 0xba1642a815) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3345686d)) (.fork (leaf 0x117197) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2744688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16629451883) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1816fb2a8)) (leaf 0x1e22c456831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a32c6288d)) (.fork (leaf 0xf61b43582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1a432825) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x16228448889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x151872)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb215c29847) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d232463889)) (.fork (leaf 0x1d21e434867) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17a2744a81d) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234467851)) (.fork (leaf 0xf61d439853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b3)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x116a2b)) (.fork (leaf 0x14624c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b435865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d432835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2c45682d) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1686c929a)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x1aa1d42a853) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc2b837) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718c3)) (.fork (leaf 0x19623c45883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac3382f) (leaf 0x128820))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17def42a6)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f42e83d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b63346588b)) (.fork (leaf 0xde1b43582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1d432863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469853)) (.fork (leaf 0x1e61cc31833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x72064)) (.fork (leaf 0x1622a452889) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1508f0)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434839) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1151c7)) (.fork (leaf 0xe21a433829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744681d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2444788b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c434831) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1578fe)) (leaf 0x17a2d459835)) (.fork (leaf 0x1b21e42c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x20220430841) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023045e8a1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x15222414809)) (.fork (leaf 0x15a2ac5282d) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16c6d129c)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1aa1642a845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15a2744888d) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023fc778df)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x184f022aa)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a819) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043f87d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da344668c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b45582b) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1776e72a2)) (leaf 0x1822c4578ad)) (.fork (leaf 0xee17c2c857) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619c31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3a473867)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e234466851)) (.fork (leaf 0x1e61dc39863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2bb)) (leaf 0x17a2d452835)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023846e8a1)) (.fork (leaf 0x15224444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a233c6388f)) (.fork (leaf 0x1da1b435865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10e195) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 56 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(start h 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x165ec4586)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xaa14c22815) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334648c5)) (.fork (leaf 0xde19c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0x15623445883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844e821) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x153876)) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b435863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2844f897) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219431825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c71867)) (.fork (leaf 0x14224447889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec39833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1706d929e)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a859) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21a433865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2844e88d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436831) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x188f0a2ac)) (leaf 0x10f1b3)) (.fork (leaf 0x1b21642b849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043c841) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca19422825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5582b) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 61 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14e8ec)) (leaf 0x17e2c45782f)) (.fork (leaf 0xea1642a845) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e324638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422644b889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842e859) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16629c51883) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15587a)) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a849) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac3184b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc568ab) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee62a2)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1642b853) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466851)) (.fork (leaf 0x1e61d439863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x85)) (.fork (leaf 0x10f1a5) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfa1742a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023846f8d9)) (.fork (leaf 0x18628c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1b435865) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227c48821) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c31847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d432855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae15429813) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b44682d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x168eca592)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xba1642a845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce19c23827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3945686d)) (.fork (leaf 0x10d197) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5983b)) (.fork (leaf 0x10aa13) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c51863)) (.fork (leaf 0x15a2444688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10ea1b)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x1822c456831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1b434865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7506a)) (.fork (leaf 0x1722c454889) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1736df2a0)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0xf21a433849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2844e81d) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c64851)) (.fork (leaf 0xf61dc3a873) (leaf 0x12a824))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x18c7112ae)) (leaf 0x16a2cc52835)) (.fork (leaf 0xc21642a849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a631461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45582d) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f86e)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xea1742a845) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22644a889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x104147) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x185703604)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043e879) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da374688cd)) (.fork (leaf 0xf61ac3184b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1161bf)) (.fork (leaf 0x1ca1d436865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11620c05803)) (.fork (leaf 0x1762b45588b) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x152874)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23746d89d)) (.fork (leaf 0x102a03) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d236464889)) (.fork (leaf 0xf21a432829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac31843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x12b826))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2bf)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x10c15d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744c821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239464869)) (.fork (leaf 0x13e2644b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1541a815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(start h 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb440f0820503cd07862968d388383376c0e08ddb03c22f143f08ddc83832f046ee81c1179d09a676d8269179a0e6476c452d9a6202cc699452b9b1636343c2877f023d14a6349873a8a43252c523869512d514561c883b906e9144e5e58aaf191a2ac2285c9f3178d14267be8f7f144a2f1a280c4db179513f62e98bd089f3111c036844c89ef0e5c28844e18ffe2f0226ec9cb1791136e5b285ef17a113665ed833505760aca26bc249010d017635e805d1785134e06880d3022d134626084bf022d133e4fa8bc6899b2aac5e544cb94662f22263c2ad0566019c251c2bf0235126e3c0878317b912665758ae715ca2ba408f877b0efa2f72249cff915da3fea248ca21144e047a247ca37179112362bd8bce88d72f3c2b68c450acd11a628d8c1d0a29119652d8a6717b91186374873a88bf2f143ee88611135114e4a48118888b2f244ee8434886f411c30f9048886b252451744339792277c5174431a07e41045b48bc6884722cc44d441d871a25b220dce171c59105e72f82c31cc104b60968bbe882b2f3c2598589081510464fe8bc6881b162c20543e79792291c1f342fb85f62f12205c565179d102681481592055101e5df8c0102510f261e48bce880b3d3c7b243ef9f7a055c7df43e3a0960f8a1f6c4b30b990f9e4a28a30879b0f3482a43e3879a414a1f0cae715ca2f721efc5d7186a17321eecadd179904165e087ff020a1ff2081c10317810f5e12585d287ab21543ce43d392d632544b443cda09e060c82841038202040c3fd43cb90c6218408c43c996162c4c5e584a70acd0f1e4d389a917b90f0e5e087fd18fe1fea1decbd104960ef21e0c8b307690ef62f485d485f30be45e2417d82fa1ecc5e543b78ba22f421daca470e750ec65b38b4a87530914181438d9356269408f438989660e1630885cc870704cc09a811a870330ec440437f8c2617321b7c5cd06d710041ff811686cf41c4840426784ce3b121aec2671d850d661338ec08693099c75f434384ce3af20ecc1d91bb10cce0ec8dd6865f07646ea432b83b2374a194c1d91ba106560ca8dca863306546e442ef832a371a174c1951b890b7e0ca8dc283eb07d46d642dd83ea36aa16dc1f51b510b660fa8da685af07d46d242d3834e367211ac2351a950b4611a8d48859b08d46a342ab846a35120f3c1e71a5507f60fe8d1a854b07f468c41ff83fe34320f1c1ff1a15077e67e81df03c633ba151c1df19d50a665e48a2f193228ca13fcbbf0162121c092427d978620d4638883284eb20e43d5880284db048c37589c90dc109a676c89271db5099e75c813d1d75090e1068bc2805b2efc092802d025508166918d2503ef1bd45e341f59b4204c46d141959b7e37040c9c1930f8206545e6419383262f0a0f2cdaf182e36c20f0cddb1bba06f60de81cb17821f6c5e141d99b9a05446e741d59b1a362c6b08c0e834f069c6c38d78834f090c13382351a9a082c69f82051a5e07f469081f703b207840f281f503aa069c83f907d1961069e0d38cbe83ab075466641f583ea335a0f2c1e519c907860f08cf483b3076468241f783ee344a133cd4f1abd090e11a820b03ce35cc6ba8d611a9e356c6a58d3d1a56348c5fe8d2483bf077c66c812119b5077e0ef8cdc846b35040a78d428417079c1028d2c83cf082c11a81e703c6077c67f8d0119f233b46778ce919ba020466d423583fe343a105c1fd1a39081610281ff03ee3442102c1fd1a3d07fe683814b1a1107f668a81231a2d07de0ec81e71a0507660f081d919e507860f281e119c507960fa81e519a907d60fa81f720fa41ec65741f7834e32f20fac1d51995079e0ec81e319e107660f081d919c107860f281e119a507960f281e720f641e465641e7834e32ea0f2c1d51991078e0ec81df19bd07660f081d919a107860f081e320f241dc65541e3834e32e20f0c1d5198d077e0ec8ccf03be078483a9073194d07860d38cb483bf075466141d983b2077c83b90751951077e0d38cb683b333140eacbb91981069e5da8cb2833b0024632800a83370024631800a83070024630800a82b3002462f800a82af0024628800a82ab002461e800a82a700145f6800682a300145f58006829f00145f48006829700145f38006827b00045f28002826300045f18002824700045f08002824300045ef8002823f2eec5db8bd882372ee45da8bd682332edc5dd8bd4822f2ed45dc8bd2822b002c5d4800882272e2c00541119276001a085c935000d0426473800a820f1f3400341058f96001a081c7c5000d04063e1800681ef1e6c00140eb8f32000a071c797000503863c9800281bf1e4400140db8f1e000a063c723000d02fe38f800681771c6c003409d8db6000a04dc6d3000d0216368800681071b3400340818d0a000a03fc0070d02001203ec0030cee000203dc0030ce6000203cc0030cda0002038c3b5000901be1d8800480db0ea4002406b86d60002034c1a70009019e0cd800480cb05640004063818e0012030c0bf0009017e05d8004809b01c4002403980da001201ac06b000900be0338004805b0194002402b80c60012014c0350001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004600080110005003e000800f0005) (q (ReplayFast.packedGroup 6 0x1c14177c2ef0e163a42382c7050e0f1c1c73d47058bca1c0e3828e668bcb179437fc7031ca117962f286fb8dfe38f22f2c7650bbf1bec71744d9986a17942ef84d88ecb14cc194c3291c3114ce29982df85be3812299c533038307046f845f3908608dc2f943d58fc62a0c09887bf0f520f520fec1fd0e451be60fe82a39afa0a8c37c8d928a6707f416bc2d70a6635fa218c6f508611d8e38884308ec33fdc803475f9fea401a3aecff720091d6e7fa90048eb33f4c7f247579fa63f8a3aacfa10dc91d4e7bd8f908ea33de47c8474f9ef63e3a3a6cf791f1d1d2e7a78f668e933c9c79e47479e523cf239ccf291e7d1cc62ac8f1284cf3a14133472f9d0e099a396ce5b1cdd1cae72e8e708e5338d47234235846a3892393c2351c451c8e6be82d683fb1c7c0fe8d548e3f35446b44367a0b20d9a38ed05706cd1c6e82c905c8e2f415c82e41ff83fe38322cdc1ff1c1508d60ff82351c1d0ba61748df283ff1c5c2ce83330632166c0ff8dba8e2f0ba46fb471585d237d21b3d05b06cd0f3682683cc886340ec2184625a06e189237ad0130de91c4680886f48e1f403437846e59f5e1b9236fcfad0dbd1c367d5870d0a963eda386c3ef1f85177678c857b84d23c122acced50af512e676984b886bb3b441ae45579d9a0d62134c3430aae156476582691db915662ac8eea8aaf155c77c42679d32099a1a4ce9506910cae749832a8ac33a3c17743438e160d0c2b08e8d0bba3a822b0c5611d5d1c2e73b87079cc61c1672687039c721bfe71586fb9c2a0ca670082df838237b216bcd910545070637c81c106520b7c6d98d8f05ad07060e08dde8df335ec299cd511ac9081667482048a63339c102436786ce14c429990668a6314c4837436786ce1be429990648df314c483646f58dea409c29f901c8deb102481846f18de2409429f901a8de3102481746e58dca152c7dd46e587de3f1a36fc6df0a963ee236fc3ef1f8915ee2bd86df04d23b9236fc5591de515ee2ab8f00897312e42bd82691dc515ee2ac8ef08973155c77f435d86ba12e41348ee089731564777435d8aae3bf21acc35906ba09a476f435d8ab23bb21acc5571df5099e13383590bba3aa21acc5611d6d0d261ae83490bba3a9a1a4c5611d690cae1ac832b0bba3a92195c5611d650bbe1a482ef0bba3a8a177c5611d610ba6152832f0b360b666db82ee854b07046f142a385460cac17482d91b690a8e0e08de0840b0aac296820503c70a940f182a30af512b625c8bcd095a2a145e546dda03e1634810448b89162efa1b7cbd10c1e0dba36dcbd10c260dba2e1c131038a062c0b245099efa3dfc28485c28db304f44a6891f11f11b5e5e281bb0b751b4e091808d010d1b4609e85148937048c26b449995ca2b9c24d849884eb09d45e0440397a2100c1bf46cf978a0c341d4438987122f42366c44d1886113a136c85704d90bfe5e282fb184e0bfa0f7cbc103da304c0f74407880e04b2364c5d517a117362e68bd08d7b20145e046bb955a2f2a35ccad917991ad65708bcc8d672b5c5e646b191362f12357c9f7178d1ab65178bc88d4f28c45e446a389d62f2a34fc13102c900de09080368d37084c5e14699946a2f22346c4f1179507ce0f98bc080ef052c03b41e983d22f02345c1ef178107c60f88bc08adb15b45e745678ace2f3a342c56b179d1a06098879c8adf15bc5e74679955e2f2a33bcab1179519ce3fe8bc08cdb2acc5e5466b83362e52334caa91795199e5a68bd08ccb2d2c5e84127824e2efa092c125177d198e2e78bd08cc30bfc5e2430186022f1232fc89d1789197644c8bc48b4b2f2c58584db0999010602086a71781166e16d85a51b2a07546cb8d791afa166a32dc2a503c615ec1518ce717e233a22cdcd670b351946122864f86760c12324cbc51136320c44f41eb83d62f02323cbc914860a62321c3b90776045a27bcbcd0c362f340c884f68c7b2efc1a38055024918de70888411c2504ae0958bbe8c5304844a386b70d19189e50d8a2317b915ee2bd8cfa886310c482246258862410a102c2051a4d14b62968d348c2f02c41a382ac8c1b3df450b8f7e8c0b0cfc24581268c0725c435245f992a228ba2f9c849047e17ae08f85e182a6046a2eece9f067e3a722edce6d0ba7392c72945c99e5626b479645c3943a2f722c6cb210b1a2f322dfc21517850e161c28bd0869f1a5c4b5433f867e2efc1a788d517850cfe19f8bc48b772f1418882fa87bf0f7c5e845b783760bea27bc59909ed05f6090868c82f705ec0be8bc08b5327244e281188a5f2f245188c9b145908d62d485af03b206540ff8dbd03ea08d46a7852f0b67355c16981d51ad508d616981d5046a069e6b78d85034e367a2d7c1c11bcd16a66fd8df90b5207966f481e51bd516a60ff85a79b720c64199859d838237920ffc2dd0b4e16746c281ff046a35c22d3cd9b0b4b16742d0cd811af116760ff8d6d0b37353c0fe8d5283ff07f42978d5883fb0b342cb859b03bf07f40ff857b03bd166e1028d288b2f14b469b457b977e33dc02e8cf88ac33aac0aa8eac8ab33b9c0a98ee88aaf2f2477a89511ded152e5df8fb309163ec229fc53f1796405c58690148a7f40542469016886310c482085ef207d10c62188bd08a6741840cd90628a6341a40ce906a846b14bc105cd5d046a14b41058d3a8a5f) (ReplayFast.packedGroup 6 0x29aa565c36b076d2b262bc8684958f114402f8446958b2944350873a87632f444e383b08da7096420080ad0da52b063068f68895b12b45e74abf882e39a235ccbcd0d66328435c4abd979229044a2848e95770cec1564ab985820aec5ed4ab7857a06244e049559d16232474441ff92aa07fc559cab11c0d07fe0ff8e1e956338447098dff185e37f2554cf431e8213745e34aa597961ec448686698cd2328426644b7848e12dc494486f837e21ba548cbcb0d76322c33b4a859bd6292c53dcbc11c36387441b8a779bfa17724f5cbc90b5227aa3e7c2450f9d29c67c38f890c1a3da43b84a6f978e29b64e38bc894d72f1417d8c0d060129a65e885e90d911cae3958e4b1cad299631d84d10b99297e39e80bb0e751d66186867984a60c12089c4cd022619e2372c6e50eb11d5e372875692b30cac4ac459b8b36387a4aac1ff1c411d6649587589033255440c85598ab23c5252ec9551e21294e4aa8f0e91930c8c5e088c890df033443748e991d22f22206c40d179d1f2e0d587ca93e31a5c4f84917922e2f3a3ccc9c50f31292e38a8704947f2efc0968c0d024d28ee5b38666946312d425b8116944f21643324a258d3a25c234ccbc912a2290434c4a239f3a1b7a510c7a90d01287e06a80d7022d1d563aa87568a6714cc3858a1d883620dc6fe4a1b9f0e286649a8f990e19285e01080190cbe0cfc05284c6907b29042fc46f9907a1be250acd8d1b16284e0a08bbe94232f2c7ea8fdb1fe61d843b183cd11a20f8c31288f391e624da507cbc9140a0a645208bc694133cac6238f2c940b272c5e34a01979226ec229c94b08a51b265e88663189a1b224fecbc9178e272c32349fb851a018414949f99ca639a2405c9371256202a251c2bd094527de5e48a41138e23a44fac445023127ce5e488e7938e239a4f8c7d90c5127be52386a10e7927b65e489c713d7290c35649e78196033408b49e392563f7a4f0cbc9088a1ab44a583ca93b70494604812693b32f144ebc7cd0845273e058844c939b02c45df49c3915a1bcc39d49c1856a3004158469b97861a6c5f985be93772f244dbca470d5926ce19f89b181620ab24d7c7e90cb90f0635083c0934702c409347fd932a00b427c811a822325cc3fe8111023d26565df8133014e04aa1bfcbd104be0dfa11bce111c2608dc11f811a931b121c4c3c0b1088d259e52386a692c301c408d42e98dba37fc5e18bc11bd620dc174895f9c0e386a402c53110091d5646a87548e1b235438647158dba1c524aec8190aad256640c835c92ab206425c494390321cc22cdc6dd0b350d6636e82e883ff1b740ff42058dba206410283588bcb1b7410285e48af7081436e88190af63d1a385c6dd040a1c2a299c6dd040a14ca0fec6dd040a07f249dc2350e511d8e2988762886314c421849378a621c3a3acc8d70eb11d5e46b87568dbf235436f46e591aa3e8c372493591ae3f3a495c8d71fa1243e4878bc69253063c34f46cf978a0cec3674921872a111a01cc1eb007207c248ec1d103a6045a48bc685185615ba485c4171cd50bfe5e2830d05fd240e5e8861307ad23f630d8191055d23ce800900309263fa47f648739ff221cc7fd48f1978a0cec067866091db081436e853308361c2c475c6371bfd23a64a588e794821ab2472cf1f1e063c2a46dc3cd0c4a233e1f188d08e4f250c4a38118846b1b7439388db1bfa2364467823491b7166c11a48d9906e37a246bcbcf1f9212b47e546dd9b5e05ec6d845318dba2f3a102c2050d4a14c240cc819178d23567d38fa514ad234682f8366919f0ba40ff48cd8c6e37aa44ccbc1007a15e4444c17903d521ee513850a90e72c0457f811e90df015c436c03d006d21ae586848c90d32f0458587b1078512362468bca90cf25b4085896a90cb2f3c0dd885b8af2159a429c0690235204e409897284eb2f0441c87ab04ea31ac35e46f99072047a118ce110462384a0fec1fd03aa1be2428cf0b1e3d213e7fc8b011ff520de70882231c2520d67be846d1efd20be7ed8fec89233df42488f7e905b05e434640bf882202fc26748299c22210c70948199d8e243c764481398d625c2407cf751f1520365e2834103920be2405cfdf10133fc480048058ec61c3c1e686250e2e0f8c38e4801899a041c33647fd92d602144b947f7978e24345b984ce8c0318045e747f594a21a8437988c10e7518060e485930815140630085008fe7186c0c886168fe30ac460d82b28fdb04643f4817c881b06c420643df97a2184c1ef45ef96c22f442f783d68fd71a540be47e98fca1f8c08c47db836e045a3e7c33906091f363ef87dd02311f2e0b6818d0d3d1f160b681ab0d3d1f0e15f80a905611f065e386eb16e61dca3dbcbcb16e6243435d4773978e24343b947b595022a0c08c479995021e623d9cae915d6047a3cdc4ad093e12cc5e58b630cc91e6648186d88f2f07a461081ea8f27086c10f811a8f2311a45e6408d815e023424d478f97820c7c3bcc16d03d51dde5438a8902311dd67c68f711ea63d723b9cbc71482133a3b8cf591ed91dbe7988f468edb3c1c78d45619e0e3c822abc5610aad1dae7328e788ed3399473f47679c76393a3b2ce3b1ca91c2e3b28e2c8e0b37bc70445dd9bde380a2bdc3590bba3cca1acc3590af63c721acc2690e0a0d0e1ac83431d9d09a61348f088e0b))) (q (q (ReplayFast.packedGroup 6 0x2f5c4f98bd1179220f46628bd11392272c5208bcb121a2c2c650834f0f4e327a629cb0b18e92eae30883b6920f314c6588bbf00b60d1c48384a909562eac5e488b3177e016c5e889c718ae117c50f8be4920f314c5e88cb10b2632a45e48a431166271c62b83c119821a844f7845f0dde241c48b4cc997a22d84664490790d615e408284e10136047c48383d299931ddc3324cc789ba271c6474cc5894e271c5654cc197923302629ca0f179232c42f48c53094e29046478cc3968e2782629ccb1179232a44598c5319831f7c3ee85a918ad314e2538cc10d6126fe4df8c5298af2f2462b83c0998318ec3004cbf97021d3265ecbc9137e191a201c9c7080532ee5e587a715061332658ca5117962c2c4868cb0997306c43c98218996f21bc08b490397962c2c520890d069e271c4e487b509ba2f2c486890298ff328405f4aa596e62a921d8cbd110b20ec2552cbcb16162a922bdcbbf0af631fa65ac247165132ce5288cb18d420f4a114c22902350d3e4a5834e995f06c45644cad8de60f02655c2570f9532a65df805b068e2eaa653d009126d29c61f28945135a25ca508cf5f1faa29c47b88a191f1a288c3ab8a1092072f2c5858ca10f4e16944814ca1993627242d48453069d327e5e584f7191e1ed42d24c8f8496184c1db4c8d9c7e27e44ac4acb849617a4594861315952eae5df8487175528865b987a914421bcc456819307020ad2644c8ad0d613216734834884cb099413d83b698c3294c6304c7f828a046a637ca5118dd31ee79c8aa898f32f44250860f076d31de31d8a6d17a131d6486896a98df2e2c2d44be98fca16a45e448099faa30bc7ba87510eaa2fa2208cc3706cd044635b87ea817f02fc088841084d709bc135880898db29747914bad89a22eb2608c86b0af219b42668107022130366078c10896f06dc25b4af98c26273a180cbc503762be4606830097ab184c1308bd48c9f0c2c3274b4d969a1c72591c6131645193e50f864e98cb294434a89c298c707f42ee4c619e46317e79c8c2e98b725742b04c5398a62f2262ccf03188d315e3748a0098a7298455e4baf986a2eba628ce371c7e1d9455f4c4d9eee3e2a623c561188b17245f345e59c6e179420b895c8be717cc7084be99eba2fa25fec07917f920663978818987b099c40c49438e5e250a61dc267128530de5b4871a969b2da438b4aa9969a2aa261acb4d1ec530be5a68f608b37166c5ae41ff83fe2d721a4ce830691309e70e8b56982f25144dd4a6594ca2f42494c24712512cbe12f8b2e8fef1fdc5e346d381961b4a538ca71178d28464f18a1080ef00fc09a821f009e01da608c4990f661bbc3a14be99f163dc45f44c0f917222a41f0457b977e284c2bd4c0b867e0cec32e4b419cd22d02604ce4b164d0c065e2830b04a60c02602cb790ec92fbe0f88bef0d150ba61748b56950b2a145ab4b659e6e2d92600cd8d028a362a5fec07b13d52f965f28bbe93b7276c5df4bab97562efa4edc0b1068e276a5cdcb9b0e752f7e6f58bc1178637fc41b8bde97f33c7c5f34b3996722f425f8c03f03e52fb674083489243183c08b836b12412fae70d8b56925305b44944be994463e1c4f18a19142117ce2f98e12964710045914be79e6a2d925f2c34704fd2f8e5e48be194820a625efc5dd16f12f6612b8259022d123e245848e97af25445e446cf978a033c3674bd58316185a5e9cb791c812ef605987f0976713e42514bb196f21d9a563cf3516ca3d72218c9e3206a10c24acce7d12b125862288ac712c12ebe7ba87530eea1d54511875b13c610c67f89001126e10c25c2c0b10c7920264568b84900b1d6c4f18809100929c67af8f7114e23d4a5d6cb87022d2eae05889da9753033c1868650974f276c5df4ba5978a2c3456a4ba3921a142a101c20303dd2e6e041873e97271adc0be409d813a04623fbc6f30fed2e3e41a811b08cf3df42338f7e90f71bbc43d44b782da12da231cf7d08c63dfa5c5c6950e752e1e1b586d08c4b18945b34b858de61fd446d81ea8a672ccc6a78532942310dc50848ed9666353c4764805886e2012554caa90e952e0655484048bcb353c59985e48e17353c599870a83fb353c0fe4b799666106a49dcb33127508d6599823516db38d47244b69886e0f325b3c43707c52d965548f4a96bb2ccc7194b57966638c25a6caa91e99236e52886a50e751fde52887f68af70294093420596662aa46a782050ede28242bd4431886e10c446d4773978e2f2c4868b4d023216a404e8772969b038407b84cc96831da44ac4a2797a22d8c5134a3b97a2271c51d4a0994123c5a59dce590bb51d0e39f8c690e852ce61298a689667389c1268e289217392c72b890a8fb71f6c5df4b1397a22c4c2e64b3193c63fc23edc9b31576197a0dfc1bf0fb525763b5895c965f0cec0dd8311019e18ec1824b2982e2170a57fcd4f15fd2c9e7208e53157d2aee0588aba964b294c791482d979615e44164b23815e111a589cc5709f92c3642a885702312c062538a688d5f2f1c2858c9b0d5d2bfe0fe8d7895f707243e74af9978a0c2c5e282530b6d11b6053846c95ef01044b84ad5978a2b4e456864895a32564567ce691cf911b623686cc92b325544ac495d92aa25721a4c95506911cbe4aa872e84cf2554133420592aa08122bdc9550af52b365e28253061a) (ReplayFast.packedGroup 6 0x2efc08d83830092101a5d1cb73174533ae0b4817f09821a7a5d7c5c91e2e3c0c5298f231e722aa47b48f0b1e3e2f9c5d74cc98d42297a660c63b120d2d965f38b6514121db263ccbd10bd231e251dc1b10046007c00d858b19b50ec65e883b1194a28ea3dbcbcb0f521eda658c7471e06294a655c5e9191d31de5f18bc698a72f0c6fe863716712e9e4858bec93db31dc323480189fa31741db46e9948e10ca267c48b174d07de5e481f7082b2f1c201c94513d907de0fb8bcb178e24341f38985179207dc62982f705ea10545e6846b10d6148452382f10d9214042678801080602fa267c1f717961ed45418a4705e20bdc36485010b521ba42674c5398a625665e88bcf097e13044ac4c5398a6218c43089f7178d314e5e481f7179612b45df8bcf01ae03542688ca1178d105620a8bf98b122f3a20ac41517f2303625a8bce97f30bdc20a84bb802e005417a850886df005c0088bd109760dba20ac2f505d610540c6cbbf1786063450f4415882a16662cc8bc9148e11142198bbf17f2287a2cccbcf0b12166417a82f717ae102a2ccc599177d10565e8841517fb12cc5e7441597a2183c17a82f105ee17345e38bc9140a10525fcc1310e4d12f625e8caa8e8f1ce43a38a091e452f6624380b1072233aa5b7caff0bb92dae53083e693572f1c2d487f68f2f28944d5869d0f2d2ce67038bea95ef16a455e4ac589ba1ab2334c66917952a9678b85c917f1166606b80d514622f3a1f6c3ed17a1105641e8414831b016c5e1818d0b32090a542c6db13d3062c3e249e58f5a31d20fbc1f713972f3c25484ab12b3287c5df41f7978e07dc1e4cbd705ee0bc44f98a6883ef2f1c17b82f505e20b844048959179221945e088b3195a2b140fb85e9051a05ec5e088b319820f244e1c6a10ce525665e88cd69013033c5df472782321c9c67b4797991625b2377c171002e2f642f489fa8d9f2bdc4b9886b0f2d0c065e2863b06010fb630783ec8d5f3f9c2878fe88c4f1a5c62945ef97a229fc513451397821a844344509979e190c205446197a2271c66441159b1a15ec6c540f7978a2a9461586ce81c32f44253863b167102763c88bc9128a26ac4d480e112b62ff432383e712fe027445c88a9078e03dc3f585a908c22f2c5b587b519621bbc31386ae81ef1e4404e88b9179226fc4d480e112c6144c32385090b923c0c57f871503fe08d452889c31c6e390c3958cd717a218ec7398c3b07ce260478b8749128a256c62e8a0f12fe03dc542890b17da294c7918f39155227145fe90351f261fa48048bdf18a225647858f1f17ce11847b488091ea502762e480e11e062bfc38a81ff046a2f245288963138638dc721872b19ae2f44289863b1ce630ec1f389811e2e1d244a289bf12b631743238a0f12fe03dc542890b17da294c7918f39155227145fe8f69206a3e4c1da89e51efe3d4c04e87e920122f7c62889591e163c7c5f38461101102762898647179203844b183b513d2335c4a28bd10c760f9c4bf89c513561ac43f58461013a04545e540f7979227145fe8bd10f9a03dc3f585a88a272f2466b864713960f7c32380e119ae2f4425684a70966258c5e48a51128a335c5e8895b139627144e489a717961e444d58b07181a144c35345099efe14244f288a90769144e5e5897d12f225fc5df83dd0d6a064c30f824b0bde185c35d8bc301b61fb2070c0e108c1044e30f860f0d7103865e48bcb121a25145fe80e10a421ed2070c9a717961e445e489ab19fa3034323890d1352251408985130cda2dac4f483c70e8631bc08480df01c2228a3c8cbc914ce0f9a289c8a91172269c5e5890d181e1e441e344619792335c5e885e9094e331c32341158f3229442308a5f19620462089c90d14a2044c266851316de303408a8bc908ca1a9a33cc30b0cf133f65288b6f160e22e43354cb1871a1ecc679479196d619b22d2c79103dd03de4ec80e101ee323c2f485a491db2f040ba821b0f8114ce47685331781166e2cd8e1103fe0d64616cdeb1bd230b47094a2190aa288263fcc7f178d2b2e5658bd08c9f0914327470b8e1632c2662ccc5179d33ee6578bce991f323c5e84cf999122f1267bc7e502212fa63f18be8996b12ac65a486f877621ba67ac01d003208a25c2cb85177d2ece5d982b890a71a3442981f08f2f1e5c5e04cf38f462a4204ec0f70139017e031805f055d33c60d88bc090a700e44294cef84962ae41494ced96162f045e781bf19c932865b08ca099d7005c008836b0c26111a672c86b0acd338e24586a699c3190c20a4cb19962256266fc48b14c2113266ec6d3196d336e5e187930236061c34d4cd983220d1c15c4cd79792271c3234cb78c8632da3c8cbcd0436087c3c9838f0f213356435868499a733445e34cc58b263312668cbc9199f271c5f04bab97562f42663c9c7198e2f42666c6131319332e3798a430e7d33161a78caf17811e464b0879099632bfc38a8c099c0e2fac6044ca197a2271c3324c9f97821f5c13a4c758d422c2c40349bf937e2f225f7c86b03dd28964d58a248f832fbc5e0446194a21182118cbc713921f02114ce111c2608dc5e08637178608c41144c57830a185a44ccbc1063e2262552cbc5061a09144784907923a2ea2481caa517950d3e4838bc917ae20f44f98bd1069e157c25384b312062f321a7c9070776)) (q (ReplayFast.packedGroup 6 0x33ae57b875f09263fa265cc7151a7131e67a9823094972ebc5254be79fda1894801893697572cc42498baa901731b47858bbd1e3e1d545f3875b0eea202a63bc5c91a1931be2e48c7a97571d6c5d54c6180be30464df8bc6975f236459c44318ea23dc43aa8a210eb6288c21846eb8e9a203c3aa86ea97571d8c8008bab1699202e3b18a2310162d325d5c9370c49202e405862497473f6c5374aff9e2e17243a44af793c61d72537c9e31fe528867bb8f8c8ea33dd43a8493b9eea3e323dbc93b0e5908d611a872a8ec740d43b14625a06a18923cccd1b179114ce12b8cea8a5314cc5258afe84db2e043a742079e06081a02fcbcf0f6e017c2598bd110b21e6c537405f9792017c5e389c718ed017e5e8826d00be1edc5e784bf0982134c62e833903921d62136cbc90f6e2f3c5e884a717962bdc3d888ad0c26017c12f8339179a12b45e38b730f32290c3798529161a09b43e68a2102312bde02f8bcf17822f440e487b718ba2aa625f84c113d3193c5df47b7979e017c0e487b713d22a965d48bbe93d327a43fa8bc693d327a45e44a0590d615b24f4c415177e1edc5e78bc100be0dfe0e48bd106fe0ffc4f4864e8f6f1edc5e6805f11d30bcc2d247b7979e017c31d8bd10f6e17bc53747b797921edc5e348db809e32e23dbcccf00be0ef65e5826b81c22f3a02fc05f19a508c67818f170b92318202fc05f018f03ac5df405f979a017c11880c717a2184c5e784a70779031e5e6805f0462031c5e3423192062f1a063cbcf179225140638a41177e02c45e88bc918ba2b2c68980cd091e18f2103cf0b1549017e5e38bd1179e017c259860f1782031c5df8347016208c425e820684632f441258bab05023362103cbc908022814474405f978e40245e6805f1796124c7ea80c7195239cc6f583591af207f468e8bed177e02c41a38bd10c26343c7c98fe7178220dc81a8f0314a62ebc1258aa90c2e318c6ff83d5128e08242678af680bf2f3c5e081b1018e350c5e884a7179225145208bbf01620d1c3098bd50a5e283c67184cf1a82337c22387fd009e279c08d806b00be081c67d40c7818e2f22075c34711f9031e0638cad178d031e5df80eb0f6e216467c826b179608c44a289fd018d03ae3db8bcd01d61fde12685a58fe62efa075cbd10f6e27f44a2826b179633e45df80c7979e2f040d88bcd0966183c52388ad19c62f1c3fb8ccb0de6319446d8b73121a16a45d180eb018e304423685a484d709ac61accd7178d09ae3db8bc113fa2f3c5e6857903622f1c1358c788f6f1edc5e8885907622f1a3dbc8ad148e2f1c66586f317361edc5e38bcf094e251468989ba8f6f2f1c3798a4717961edc5d180c70f651ede5e58bc70fee1bcc3db8c6e8eeb3da43ba4abd891614ba3bac775157a3dd25decf690ea23dd47a989c8957b34346988c3491d32af424584cf00aa2482402cf1718da11862e48c5e84632f245e88bc70462271c47484608dd7288c81a880484db1bac136838187022ef2699cf1f19551ede5e58a830f6d2d965b28f5c9a43381c6904aa99c962aa2684cb6b179132ae5f38c34985f31b461749c99e162722554cbd31a8d28465e98c049393342c699470b9a8204522f2c27b057108fe6558bd0840b2f3c11f803500562efc5e483e7148e251405889a3147e18145e1820504fb11144d742059bd60d646bc81fd1a122efc6008bc1047e00fc6b08aff167600ac01a8bc907ce29840588a3f1ce62fb411a872b1e06250c67a89a31bfa1c2c52e8f0b1a162aa45e28bc3128e291c14c8a051ed23e4c5e890350c262f1c7a98d491a6638dc2f2824b1eea105c62c8d031c961d4c10285e92012284211fcbc7179200645e0801d1aae1e4c5e1804d047e00bc5df8945148214bc14c80b1138a272451f8605178a1fa432e827d01c61c9a4d7cbc5128e1ba41e589ae9aaf2f046a6c1f303d230945e74d4b9782045c0df88989a932e944e28646985f23946174c8d882e32326a3ce531a5535164e28ba48c1b18347b48f7099fb2efc0668cfc9a872f042bc88ec9a83122c53089cd09f120f641e8bc8993f2f044558c9e883b332420e4d3f9e1a158226ec4dd138e173269ecd071a772ec450a85f2955331ec6988aa89a73292c69bcc531bd534d631b8c63176134466fe8d109a67317c6178d3194123c7a697ca6d140a0fb247ec0b10fe630c447e4a4b94962fac6138ab116dd34b66028d2b882e2b42690cbeb11b207f24d1cbbf068e268a68fccd514e114a6459852899632fb46584d1d9a12242a289c8c10a25346e2d486469a331a84523896c9973162c65c4d179c96105c68ace531909344e4e38bd10bd2331a4d5c3d5135507f60fe8beb184e2ac46314d119a02381c6138c531bd6318a61ec93b1879343e11a8d09187930be79d8c2e986b3cec61a4aa99e762aa2686cf391869297652e87469a1729747924a5394a61d1a2cdc59b1c8507fe0ff8e429a1307fc722423583fe08d2299c5330ec9341e299876695ff14cc7204a4b95fe292a38acaff0e2907f60fe8a4a95ef2bdc5e44ce199c22f3a5d1cba3178d33ae0e28cea8dd31ba45e44b0196022f42682cbd10c26098c2008800947728ec5e14d0390022f424f4c24713d11bbe00786ee928f251c67b4c3d8e562e9c61e4d0183fa1c52678c34f19e11b3e40986ce99ff214c03786a299fb) (ReplayFast.packedGroup 6 0x3d541a78f168b37144c135c59b04d51bae3758bc491b7129c6698aca8c4b242c61e8cb08b37189420845299bfe2f0c2948e370b35189666986248d33334c34c426b99a609aa11fccd3047d21ee6698c8e90e7334c36443df99a60f7a36dccd30db51bbe4e38bd087130e246694679979617a425386ef178206dc02f8bc1063e19e2046c0d1011902fe05f805e84cb172478b8f031ed22c941328c78909f0344406c05f178e2f245e78bbf04a618ec6608613097e13745f1480b97962c2c3348cbb0f5a31fa3bac611156d14a6294805e8ec73c0c4e446999faa2f2c78b8805101e288c4288ac71ee2286c5d18ceb04d61a64208470b985e282462f40bf817e2f146308bc3178e1c2a36bcdfd0dae2f0a385c945178a251c6a289ba8d5f214435744679e06119a375c63b159a1b4c48e46d7978237a469a408d88020232357cf691ea6213c49d46998c4a0e161f6840d09263fa441740bf978e33445e78bc9128a2f440708bc7179624345b9825f0c760e145e48a410a522f0c5df8b2f1782327c4818b0b017e2f321c2cbc9178e29041c28bd1138e25143564385978e33445e7863b178e1a6412f8bc91482251440486d71782240c5e684b3158a0e1234ccbcf178e0384668449198c6124233ccbcb0af205e467f882c817f34bc05f460d989a18345104529977e2f3c63080f68a27288c27bcb3107d912465088d2a88cf34fc5b244318e2a292c65c44159a223404690440da006329a1f6d001194d0dbe7868d0a84d740243b1426598f61d4211acb810ea108c6367805e840f206457f4205987a2bfa04ecf0b1a65017e61a8bd104962f2402f8bd10829017e61a82311a12027402f8a0f1786251c3098bcf046a08c4684809d00be2f0c4a38207013a08c46848205178d08d6589863b040f081c5e3423184622f141354231978a02745e58bc9148e25145df8799178207dc46086a1161634645e18bcf0c76203406b80d5141e0f9c20e8a6512fa25e40818112840f2b545d2885706dd08166328bcf0c7629445e48bcb00be2f0c1028bcd13550816697829883ef144c5e0409d9e061c5471b8d1d175607fc11a809d179e40246698c5d0c762f247c98e73148e30ec1028f1704ca17241f38d09128a283c3a4848b1ed21e5c5df8bc7121a32cc6f5890b17da2c9463d8d1b191e184c57c8fd50a023d4c6a081f7046221cc1f684311eba081c725880a87db02c422383471fce1abc46d8bb2840b1c5471b82351e0602745e7863b1ce630ec5e28bc9148e3e4c62e8cd3201207fc68e8e4b1216105c5f68a53178e24346088f53170235e41f68bc3197238fc7298ad11e16342c65983e7128a191c512849117d2257462c820487db30445df84871af2358438a8e37046a3c0c04e8bcf0c7639cc61d81ff12162fb45298cd31ea62e043098f69178e392c5e28bc91f2631748048d1d069e03ac27b894300b60d1c62b8deb1fce124c7ea880b1e1627242188f5d16de0f9c4fe870a86df2f2403e89c5140107de43d8bc6813b2f1c5e7809d17562f2452381f709660fb4697836f097a10341b586990052122c5c2436f813a2eac5e48a47179e12cc0fb836f07da10040df8265125233820fbcbc90532271c5e3409d882e07dc7398c3520122f3c5f38bab1a3a1c5471b81ff178e3d4c725890b17da26fc5808fd5013a202c6598dea813b1c5471b82351e0630ec5298b811af234747c98f0b177a342c3aa852914461dd46238cb312ba124438a8e37046a3c0c61d8b4117da294c5c081b11a3a24347b48bcd09263f9c5e48a471f2637ac40589c90dd6251404e883508ce25cc301879317dd080e1a78dea83ef30d45e78bab061619e45e78bc717562f345f381f704062efa0fbcbcf175606ec1858be704ca07dc3288bbe8cf32f0c57d8bbf01aa035c2688a848407347448681bb1792291c1a0867907ce035406b8c9909a2343c04e89730c0621ac1018a0497cf1e645d5cd1d178e1f0a5b7c4171c9638dc6838c5b1889236e00c88da96831c5471b81ff1215250e5e885e9179e317431d8cb51a0a2f143218cc4909f3dc42e48ac6901738dc6bc81fd191908d60ff8234892337f45e18bc11bd62dbc4274265986a2f442488bc504ca1f6e31d8bce8f8732cc5e04799979e0c045df4529979a3f9c5d54491986a2f445e38f171c6e358465c8e3f0e2a07fc48582351bfa2f0c68e8f03196617244a38a5112862f046f5874916de09945e789ed18ba1e647398bc91f261f8c5f68529128a2c941038c6f07ce1e5c8048cbd040909965e389bf101508165e8824b18ee3c2c5df89fd177a338c3ba86131a3627345118d411faa3d4c22386e509221abc7f387db0f86270455b88c902360994102480b986a2f441258bcf101627f41f6480b986a2f1c68e8bcf1a363f5480485c90e2a38dc0ff8cb9121608d478189431e2e1d2471f8d17164a31ec7258e531bfa32cc6f58b6f17822f0c5e68fe70926202c20b8e37168234346bc480b9f26202a427cbb1119a3432248cf690eea3d745118f7108622cc44278ceb09221d8c50d84111fb62f9a68ecbcb186a2f3c68dcbd10c26092c2f489fd1a0514a66bc8d2d0a5217ce6c68d8b142a1dfc2f94cb3921a2c2c6594d0d9ac234345d84d0f91661f5c3508b0b1992107443386f913c934364148d071a7a33ee03f852a8a5334ac69688cd0a51)))) (q (q (q (ReplayFast.packedGroup 6 0x2e74005460d9732002a2f2cb97001516ae5c4800a8b5329e400545a394ea002a003c93f000d166e49e80068a6724e400345299266001a285c931000d1376497800689b324b4003400391ee000a25ec8f50005125e4778002892b238c00544918fa6001a247c7d1000d11b63e4800688cf1f1c00344638f2a000a230c725000d10c63908006882b1c6400343df8daa001a1edc6cb000d0f46363800687671b1400343af8d12000a1d6c68700050016003868300090eae003867f00090e9e003867d00090e96003867b00090006001867500010e26001867100010dce001866f0001002632b800886e31954004436f8ca600221b6c64b00110da6322800886cb18b400443638c5600221afc62300110d6e2d5800886b3168c0044357892e00221aac49500110d4e1d98004869f0ebc00242ff875a0012174c3ab000909b61d3800484d70e94002426586e6000211ac371000108c61b68000840f0da4000420586ca0002101c363000107fe1af800883fb0d6c00441a986ae00220d2c3550011068e1a98008834306a4002419f834a00120ccc1a30009065e0d0800482c7067c0024161833200120afc197000905760b1800082b7058400040c582be0002061c15d000103060ad8000817f031400240bd8186001205cc0c1000902de05e8004816b02e4002409d816e001203bc0b5000901d603a800480e701cc002403380660002018c0310001009e0138000804b009400040138002004c001400d80020034001405f97922f1c5f086ef178e26fc02f8bcf00ee18ec739809d017e2f0c6bc8bbf01d60bfa02fc60d121a2f24520823f177e017c05f8bc1063e2f3c04e8bc303fa05b42978981046102fe11a809d17862f3c1a78077040e031a03bcbc9046a2f3c04e8bc3017e38dc1368e7300ee0d3c1748873179202fc71b809d0a5209b4739823517862f3c03b834f187a242c5f68f0314a629046788bbf17823da45e7826b1faa02745e18f93040607fc7a9876307bd01de5e4860d00ee08145e684931fce09b4739809d0a5202fc71b84310c4a242c5f688731e2e3c0c59285c9046a2f3c1358fd5013a2f0c7c984611205081604e8bc3018d01de1368e7300be3da45e48bcf04d63f5404e85291786183405f8e371f262f040d8890b040a2fb41ac84b30b1625147818265140a290448685c90eaa25cc7a98bbf1af226b451d841500ee2e3c34c435984da39cc6bc82ff9e062f2405f8e37013a14a44858bed082a18345e684931fce08141358fd51f26166c7a9426d80be2f3c04e8bc3109e0c3457d423580be2f3c11a426b978e017c5e48bcf094e2efc04e8bc3047e290468988db091e03345c2423f928a2f2211ac09d17862f14129863b046902765e389bf013908d642782fe813b2f3c04e8bc500be2efc37580cf097e2f1431d825300be0c3417d81d303a21b6a101c4bd03f907fe5e0805f0da621bc0fe84d104ae14cc3e2806512522e3a0fec1b10b26017c5e486d300b6121c4378643196e2eb42688391121e347a04ecbc9179e02fc5e3824b0cf23f5402f860d1c6e07f404e81fd17922f3c5e38613049607fc5eb83bb107a2af426e84d107a22c8a0ffcbc90c1a07f45e78bc71482243402f89450a5e2efc4c086d317b209b44b9409d8bca25145078e730a5e35e41c483591a0234445e68fe703fe242c102887309262fb404e41fd97922f3c5e38a4100be1834236823f040607f45e7846d047e2efc50783db199907f60fe8bd70c8615442b1883d02622fa42d486270f1e01045c941fd9af22f3c236823f00be32a45e48bcf0c7639cc05f8e370e2a07fc4858bed1c96105c3db8819178e11b411f81fd10e629741018c5d0c6218d47a986791faa3e4c5df84630dae25741b7870b046a1d541358a2308ce12421efccbf07bd118e5ec80b1179202fc7a98bc70c263f5402f8f691f260c7c28581bf02da1a147818575139208d43aa826b1446203c23184d919dd080e02f86d3177d07f6688820303f9142e02f8bd919b911b65e48bcf0d5e2f0425b805f18ba18ec5e38a410c1a2434309824b0c8e25144e68a0f198e2fa42978bbf0a02122c6a086d30eea248467e8a1708da1ccc28546af97922f3c62e8bc70c26092c33c805f0c1a1f5c5858647128a27c44e68a0f138a331c2d4852f177e1404098848b1a821b4c3ba87731242302c066899519f919e65e784a70bd2283c43d460d978e2f2c5e48bcf0bd2129c6638be0892318345e344159bfe10545e08deb178637fc41b8490886337fc218426d961633b45e084c1196d08d611a8ac104d9027678b8c6d1f263c0c2e489bf01390f7e3aa880f144609aa1acc24b177e0d1c40680550da602c426883de847f08fc5e3426b9fce2f345e58fd5092609aa11fc9bf040f24ec71b84171c961edc3578deb06b207fc485863b1ce62fb41038f5300be3f9c5e68c5d1f262efc6bc86d303fa21cc402823f092619e47ea89028cf32f246898be2847f2f0418f8bcb0cf208fc1ff8d4a8d5f2f3462e8bc917c6331c6898c9b0a022f2c4a2890d1015166e7b48f17100a1abc11a859a92772f2405f409d813a240a439ce4b1919203624589da8bcb023440643df8c2621cc1ef836b038a062c2f2869e92530c7c10f8bf092073c5c78182650d5e166e3aa859a84d71d6c135459b8eb6166a135c4f704d51186655846110a2) (ReplayFast.packedGroup 6 0xccc18c82d1059a36ea2d7c2a51bed152e1528df4841740f4105453fa076082a296d0390c49102681b862487df403c37842d9a0160b620f1cce903c50cbe67381e285b30b64811853f20310b66204902c85570aac2a58fb485570fbc7e042a5854a0cbc16882d883c70aac29685af03c5266e54487a910ba1a021a6cb1f0699135e09180ab09ad129618581790525059609884a502de0592065c123019602ac04348ff857a05cc47f88fa891f123c5e848dd824602bc0434795827a1e52408c33f11b919160a986448cf704c433d42db8a66166c16d88108423035409180ad07ee0944108499988a2300c22544f189e22f2a419ca8d106503260a780c88baf175c5e845118a222f32418c831178523e609e88f8932b0564595496995b62f320c1c1831719257656f8bcc8c9b066c32646af94ce1aba1bac13d06e91c260598bbb0e11250e0ab8a7c893b055c24e45ad8246021a279c4f3179513a62748bca89df13bc5e544ed89da2f2a28dc51b1799146628c8bcc8ad305642d6420f841e2f0a0f6c1ed17810d862b48bce82ab05541b04941945a2f223fdc7fb1781200e4018bc091432d245e846e191422f1232dcb5117a116ce09186e08b2f0094015804285b7325c4b742d185b60b446ca81d51b2e35e46be859685a316cc4a085b31a9e0b446b48d51055614b42d7865a928335842cbcd670b2d24fe5e288b308bd24f622686cb08b21154115822f17b5226e5e181c50316090a3e3cbc9145a325c26547219786061410d82168cb31c845e5464b8956045a0cec19d0c721962316cbc31072192a105c20b2089189610590428b671f1c6c145af8c4a349a2d3c17703420a4a2d0cbc9148e1114517894b0231145609e83f30a2911e6455889a80bb01745df43f19792296c51642dd88f22f24169c70b053107d65af8b5917b9079e05881e58c360ab20f0c2bb056904be5df862d180604ba0ecc45908aa2f6a0d3cf2b07e23cb20cac1e50b5e07640ca82cd1b7a07d40d38d4f03c216ca0d3c2d303aa079c0d341e59bf637e40f285a7059b0b742d087c71b0a0b340f38d708b43366c2d087c7859a35b42cbcd4f05a3077c6a942cd83be07846ac41df859a165c0ef86251a51082e105904109b640fa105cbcb0f8d079e10581e185a2078431281e692772f243858119129a28b249ccbc30b1624cc3658215830e086c10a49339786087c02786c492633c9479c8f3b1a61010e3528bb5008508460488086841b2f0c1068161042124be3508a4707a524b652386a1129225aa494c6ed110114ee7fc853b1ff5042e5e5859b02162ab2490c2cb110a0f1a443c24117b50b2e443888b07190b1615a82ad0152046c16582c517b5244e054811a921f01dc05a828e8fc306f43f08bc49207091c1248116864722dc1918bc091ff2ffc14948fb857a05cc14a48f78bea0b0414848f5831e0ab2275cbcb0af212a427548ef8a46149408d48e38aea15f45ed48db936a26f408f487b8bce129c2ec482b90562f0a234cbcd071e148c234448f87ea123a3dbc6130f6d1e265e489df14591e1e3c3878917b920fe0b0811a8e17277c385481b96fa202e36d8bcc897b20745704435979212f421a403b807600d40138025080d16562c4881a8ad72f342c4856a869b2f0c36385950427306c109403b80762f040138025006a202c41f8bc3177e04bc43d834d113b2f1445987d71139206e1cb83e48e67249458f87328943128440d44bd892e12f44b5489f9792277c51a45418a822f6a441cbc3042e307436247a795b6324456f479d8fba1e9c3ce4565979e159462a856890f72efc19d812e90e7251451a486f9efa11747bf484f9ff23fec5798af5023d20fe5df8347025d20f60978bbe82532efc1a081288bab312c2ea45cf894e173a1d1c59f074520ee44f8bc490671f543df86d6903b2dec5ba8bdc9037179c2eb48118a66166c4b447ff9782204440d87fe85fb2f1417e8c3305f10df61be89111795041e0838bc08ba317445e64819979a246429985d195b2329456e448f8bce1742083c48f020e1fea405cc03177d0f5e2f683d6900b10ac61f842c8fa720ec41f8bdc8fa33fe42938ffa8f932f0440a881d0ffd1f1e81f85ff20811f164d08c71133d1ede12585d88f2b25244ee88fb11f11e3e4d48b0512d91dd65e489450e291dce5e2825f05f1085e10b8bc28ec7249c5e644f189de30fc2784733933232544cb47258e2a2f42390c90d16c22aaa38ccbcd0cfe195228bc5171886146238acbc913a6298451b470b93ba0462317c1830c5d0c0e5e2834106051bde1818bc48dd723fc4b54199979613ac27981990a46046a36dcbc30322162c12146d7826221743d2879c8dab061415b46cb88b6115c08d46c7963e2c84362c21117851afe5af8b1117291abe0ce8b1b16f62e8234ccbd116b22dd4341468991060e32343c99b1922267a341cb4f17a119fe5458a8d0231000e0018119151e2a345418bd11796179c2e7467d94b2298c5ee467b8f7e2a343ce4679856e307c15943fb87fa0fec08b4675976e244a338cbb70ded19be5dd86be87372ee41cd4657979229345308a328cab2f345be892515ad194e5e489d314c228b2325c7bd1065191e5e5890915d22aba322c90915d22502316c129177d18ae04780868c4f0fcc22b8387089d18966918d25013d002e5cf800a8c47)) (q (ReplayFast.packedGroup 6 0x1945c64b9d851a0c8c3918b999792305a5cbcb1f0ca91c8e5e28b470e161f7c3584557979225243bb855703b20d641cc87230a352e4608c867f1246252447c446f83021b2a18ec57502da076418b82bb052d05fe31d86310c6a16d42e085c702fe154c2a48b91178a04c45a7846f063a2e560b6869e972318ec5e28bc1013e2f24238c09907810c762ba8bc500ca076418e88ad05760a4a237c83b0c920cfc5e1846f031616fa237c21d0f2611c423788e2971f19ac24c4b8d8c922dbe2e18bc282ff18ec2da85c10b72171c0bf863b178a2dbc4598bc1036e2d425b7cbc502622d3c04f8bc901320ed432486a10d4a1ac45e18bc103662dba0bfc17f0d952e2631f8118970329fc5be8b5296a32f041918b5096df087c0f74b658c9220ec19f821696a305b401c4b4f90c62d265a385a0856b20ec324833f0d8905fe5e2817f10b205a42e182bd03022f0c149869f0fce0ad45a7417f978a2d245e088b30d6219243f0817f17852d3e191865e82ff05a40bf869e96932f140db81670d3e019c0bf8bc30c9222b445d82928ae315cc2b84b41851a065c1484b21826e04e45ed45cf97a2179c2e74a558c7619924afc0bd016e0a2a46ac1b903d50ad619f82b4884b235421248d781322c842fe88d59892109a36ec3f50bda109a2abc7770f3914c65278a5517b90a9636e8dff17862f046f58837054a257a155c8d711aa0aaa16cc53105b1152e36e854a84d32a142ab41e38dba2a140f182691e410d76542835c89732a1425c4731950a1cc2168c6dd05a12cae36e82a48383078c36e81c0859b1b7416643438dba078c1a142ef83c61b74177447983c61b7423c8e7886531b740f1832885bf1b740f182de83ab1b740f181d48e53065439443338a620cca105c531041514fe298853e87df14c41f741c794aa19aa0e1c1c3038e045a592c7e1178206ec5e74763979a047c3d9891907b90e661cc87629647083c61482168cf30cfc1258678964302642fe8424887b10ec21e82ac83bf3d5443781de96371ecc53f87a6962729fc3d9867691d72304339441b83c61b7416f841b065223aa588ca6114712bee04982bf05292a3e0c885be919f17f4547470f8a623fcc56287610a7e1c3c29bc3cd0812233a197caed0a6e2f3218cc593179d065636e8319065e37f446c8afb03290cbe168819483c7078c352832e95f70a941664ae196862cf435944a197a2183c2504adf88ea11dc5ed46ff84361bfa557caaf140a046a56ec38f08ae2662294c52912b92b6e02a8bbe95b32f2c08f899f1212166c4b94ad798e61cf2568c09f0de62012025c03b009600da566c97112e61a9443581ea8727249457140a387260dd2044c0a3011114a629486b294eb0e3453a811e95970e3408f890912e50fae1f5811a958f15cc5ed4ac5a002400c3e88fe71fd92a3e04c8a8e95832f340c385250a2d0a8e31b8dff0bb9077e7ae8f711f0d07560ef81d505452af6708884d1c252abe04a845b10092ab65e0811b0f2600fc504471d977e02c409247178e2e1c72555ce111092384a547c17905192a2e2f485d884bb096c12e811684a3093c1288116814b0294064446788ce12442e84a859d8e0df4764479f8f3e1a0253ec681023129e65df83410249022604485ac8ee70cec3b94a75921225ba1efc3df179929ce19d8bbe8e0f1f543ec81188b0b38fc729451f8e0e2f3a1efc51f0b0a1462042c69d12da02141ef8c730e81299637385b294bb2f1417c8c230cc11a46348817c94a72f3c0dd8a4d979e15e42354a4b97a2094c2f68662946f1a84585896a8ae316042b84a0f9166283a51ac6170fe6064c359408587be021439e4a3397961ecc4cf4a2f915628b63e688a2920b241436c4083979619dc3d9808301361fea50bc8ab141f1f5c45144db8bce136a504cbc103da30540f94a0586f6115c21749fd90c61f344d583ca93931f9c0dd865c938b1974640883a937b0c8c185883a936b0af40c287128f4f1e9c5e649ab8d2e05f24d0c11f071a24644d0499f979619b433b89090f5e047a470c6770a661332461ca3d148a0f823cec90111f108ae309861f11410896112822b0d951e360e481b117821f84211472392021b6238fc33f067220ea389c2b5180e0ada109cbc304261b12388c5ed09b7136c33247078ace30a42b7464b8952192a381c39506e912862508bd08dff05d40f846fb8bda024421343d787ae2f4237ac26304c2045a378c37906e91b0e10d821f0d951b060c5869e8d7f026421345ff86720c440d6830489b7136c2ff8bca8c833e2c437463f978a1f9432e419b948a066c46186be8c573f647f746259fb23faa155cfcd1f520aaa2efcf831f290fee7ac8f7286870fec7274329865238b20e0c1c11c110bbe0e08e0284d309a41a182ef0e0e11e638186ff07f71bec2ef832986520b7e0e082de85af048c00983fb0c55070616b81c081a307245e281b1039e11e45e0408782460344047825d010d18860988a8910c21e722d7c8e10e25167e53986c28b3b2e443c6435197221b0206ec35101b9011e2cf8046874318841d0439f8c820e7a022c63f0089077e0ef87228547077c15142d783be0b5a105c6f5041514fe37a853e86671c4429f4195832a389218cc1951c45077e38f81df1aa90b361668e0c85a30b347054195859a065470742a5854a37ca166c5af0b3a) (ReplayFast.packedGroup 6 0x23cc5a480c894f737ac3828a7a8ee71dcc5e24ba5978a0c3426982fa974302641464b9f8d4a25aa5c6c901146d08be1498bff0529089e113822f0d950b5672f82d51cc12dce2168bff085d17ee2fd864c950b1b2c36648f187f21f1a391c25f11e10d762c8872286570cac1ae42d185a2387a495c2cd1c411c364958fe08ab31c347c18f9a897312e45428558969712e4788493589723c3a386c70d12691b7e7cf86de8b1b16345e744af874a12ba052c02101491bc632181170c961bc258dcb1b17992c4e5898bca90db294443646bf8bfa1afa37fc6ff17812416540890496472f445b08a7f1695126e1fb80af0122126a16bc00d05ad028e1dc80a2819b015406640c593ba03120b3c54502cd1b4625483f306f21b424e2cb2317850be64e28bc484ab21543d287dd0d0106f612a81bd112e0be2338c09f0ce119d61be86748e0b152c3824a5594aa2f3a45ec3e1093222f439f4b6f96fa196a5a8cbc10d420f0c585886b1796192c23549ff8fd2228a436c6f3121a2dcc4ff40a3896a028a257cbcb0f661ebc35d41af895e12c408b412d977e04ac5f9812c819b03340d7886c969f124c5e64a1d85be0ca450e483d977e04ac5fa883c969301dc05a8290846738441198e1291e702e4031829091a302dc05e829087c71cfc6338740879b2f2c7ea8fdb1fe61d8419983cd11a20f8c20488f2968b02dc5a245df8fa2213c5e642ab8bbe0aaa5a2c0bd051d17065e181c90b812cfe6a781d51af12cde5df833b025506e60da81b9022d0d4e1a9811a91d72f0435088ea842b08545e140a587060292563c5ed0bb129062bb8ac6939f0fd4309887a9363091447b46f187220fcc3784927918227ba491c33b0582182c488c0b1056523e606b80368e0712d438148f58d6e1f6445dc69302f920fe245802c8d5f186c47a463f81aa06a22a0ce7505ee39ca29dcff91ff614ec2a045538aa6152436241b7847208f45ed41a9815a16b20b3c5270a862f3408d8af302cd03060588562816706a406085b50b7217140598bc9036e2f24098870b1296274c0e2c6a7038917062c9824285a722bc583866a816717042e285b5179203040d481310c7e18ec5e285c50b7216d406081a905a602ca31fc119129606dc35640b38f8e122c5e4829914c220fc226809f016517062e285b5179203040d481b708890b4e5e48b4713c206de04c883e835306dc06081310c762f142da85c10b72171c2e28b4f05a62f2c0b882d3178a06a45c6869f179622b445d88b305262f0403385790d1a2d442a1811a85a72f2452388f9171a23e45e48bc503521a7c0c98131115a22ec45c828d013e0b4c0c78299179a274c385863f0932188c3578bbe8c7f1a543a042d396de2f24098863f05a51abe3578ae091f32f140bf883b067e01944d84511979a162c2884519979a162c28c45358a6a2bb45e641b7836e2f245a18c16916b0dec1f8483f9492290421540b3816616ca357c399133106de0988bc9036e19563858b988ac71134620844a8abb07c401c883e88df0e2c08d43f1885e2fec21441e186f6046a0dbc38900f2030431d8bc50b72171c2e285c1036e01e40988b48836f06dc5e089d682d30e2403c8169178906de5e481b702da1a7c0c981e113a62cf40c78bcd12d2249c1acc999177d078609881e086470e641cb831d979a1ad463e896883c301e45e48573129e25040e2c48b177e273a0d4cbc5038a06dc5e18bc1034722cc324417f916605b45e0416991561f3435841678296047a060c0c10aba0c740bf863b178a18c431a85b50b8216e42e385c502ce05a40d1835903162f0a0d1cbc510b2068c5e28859138a244419f8bc30b062efc0ec804f0ac5068e5e08ad3003a2f0c2c1879303b211bc5df416982d216345e2819300ca0a34147832303521c8c5e18649168a2cfc5a387c7031e0a7c2458bcd0d66249c32a844682d31a7c0b68bc102d2068c4e2833f03c105a60b68bc102e22f2c585817b17922f143918bc30fae25145df81d9136615fc4e2865f179a2d1459b8b47114e22d4357867707e20f820b3cbc502d2059a458c92311f11c8e2c181d886b32f1442c8649122222c41ac446f9786013c19b821682cf1b2c5e2846f0d3e059c0cb8bc1138a0cfc389416990b205a436545739792194c530894f1275158e112821681830c740bf863b0c6218d42da85c10b72171c0608563179215cc5e080c112a204c45e48bc511661c8a399ca610e65031654380c482d305a434f8067051d15ce0608b9f178a216445686491786062c2b94b9f979225445e2816d0d3e0a3c146806703520c8c36581d9047a2e7c5e4895102621c8e39189ba973f1a2c01582b5168e26ea5cec16d116f0c7c14640c592921e72060cbc5018a1a140e281b701822f0c5e087e712220a3445b865f173d24465e288591156192232cc239047a07622b9cbc5173e20ec45640c5818a1a122abc02b025d0d660628065007207c40b086ca864f0c9c146431d82fe18ec5e286310c6a16d42e085b90b8e154c2a4831d17822e7434f835903462e7c4e2435997922f140ec857306b22f2c28c886b02f629fc32c8911179200041c489dd0aad24465cf89c5166e0f2c266894b12221b745248b470d592e7e19f89b193622efa0d1c85903c20aec0d18290973b0c745e0813117922f140328b9d063a2f045e288ab10b2))) (q (q (ReplayFast.packedGroup 6 0x9a2677c0970191326e64d8ff899631d547c58cb0989f39a43b44b6991fe17b45a44b67875e04623b5c5e70d911c3e7ed870e86870d0c20b876a8e2f24dc16c871696af24dc296431b86360cdc0aa42a5854a2d5a53dca7b16ad1b8619f86e090db3c2c674471b989e21b2296c20b05b22da4296871b16ce0d9a655c48708011b061a0830485cf0b9c32e41ab83561b0264fc147193d0bee67782688353023c0d441b983720bea344c1ab0d1132467f8870f0ec23f6c7eb84931955087610e8c9099fb1c347f8466f80ba19ba678c309060933be5d8876a92ab0cec13f41b59ac237ac0da8b7902a62552676c399185d059e57a81668b772f1426985ba99d33c7c61c4ce7977e0ea619d83a8990f171c2da828c905b321c5df432f9ff20cbc7fd435382f220b203ac07506a506d66b08deb17822de421b88290a5505960da8164880310046734c399e6a30e2673c0ad088d33860a1812699bb30c41574c9b99363fea669c28f18260a42663cc2f0462331a666c79303dd331e27c844707370e641cd4cc5848a1292660c6cb122532fe2968b66835f184c0d748439e6a30e47ae42379c22384c11b814f108532f60a9852a99773d747ed8cb99ee2286a489c451089a0e2c489432b9cfa0caa65bc0b1178d32c6511875b13c63fc4655d0010a6f24dc29b4c9f82922f6a0d7c1af1515326e2a185450235325e34e896c992b0cfc4d98c3101620aba381c3ff0e05324e7af8f7110de3e1a648c31b03d91a2613086c085970b2c3444c7f870620f25d6c6a917591dbe63f8bca8edb1db43b74c8f87321742646c1710d3d13ce2798bca990f2c840974c59849a097c3584bbd89f2131a5b6c05d13892c4e218811e8e2f082c296871690932f2c1d283ab0f5e2c4a421c8431092047a1f1c3e30e821a940f546638076198a577caef15e22f72599c05711f11c5e5b48b670e2d0fae5e68fe71fda0faa204c40916cd2876464830b0d6125565998c58886f2ccc6a78a1c879b10dc1e6470f886e1c3a20dcb331a9e106a3b7cbbd0edd078e5998d4f12aa078a3a5cbbd0e9510165de84048383353c0e043439a9e2ccc1a142ef9a9e0bba23ccd4f166611e2194cd4f16660ca216fcd4f05bd07566a781d48e532ccc3944195966606545b64c39977a3d2a490cbbd1e991ef618b821d03e11a264908689078d198e02480368baf2f442eb8c390cc516be5e687bd15d616ba640c16f0d3d31fe0bc85e90d4531f60c0869e8a6f10dc29f853698f7140404c842498f314d404c47698ed20caa63bc7cd135531ce02e824298e305c45f34c6f87f2271c2164c6d8cce328c4954c6b872a112a0d0c0710342046a039c0bf00e60d4a271c1910e25137e26f84e3084d089e0bc8be6844b089411381d889b7179c5e8850109b632943334c1997a21a0c335881c8d8305bc36040e381c62f22279c4f3183213ba3c5c1450f1525360a2812689b325344a78118874f31ac5e840e389b2038c1d38bd098d7129c5e88613091d319e365842881c7136407183a70cb531965e58ae90cd9318e47f829498c31dac1344087815e0fdc0434a5d978a0cec50f8a5c98bf253c47a4529963e24644a786b713390a56251811b012e0a52071c4dd09b22f345bf870b01c62c7c2944c5b923226722cdc44f180e114226ec4dd0b360c724a8c9510fd531666a78637178208dc50a8a1c989738dc20b8e3f13f120b62f482928a17129c2f4882c800f142c003831c97071e4c299c1750d150ade25182b689b31364299831c8f2b24d479145cf8bce129c2e78c390bad0f5e0bc8bb4874f01fc5e683a707ae0c743d98bcb0b362f3c1268bc9076e1e5412689cf0c762f141db8bc907962dfa1ebc91917990ede30983f50bda0edc62e83d696ff1a544a58a4712e11c265e585fd0af205e45f7864b0d1916be1ee8c9312b9105620a85ab0e122dfc2d78b8291ab2f0401e88d483332f2c08d837b0331261e30d898698930e5c30d898c988f116c05386cc988b02c46174acf86562b3a621c04d005e049a620ca49053130fe1f98116987b067c08d4c3b87ea308a61ac15b055930ce50c8fda985f111c624844887532f1418583a88d5f1abc4504c2983be2862611c6cb15ba1134053811a983f01cc51f4c1d82de1a8a05cc427017210ba0b2c18f02c90cae4aa832a84d3255413446af990e196a12dc25b0d5d306e30d80a9089530561f98c11870e0dd20b0c16102be07c2601cbbf01622cda470ca9111c2124408f4ac9979e127c564451d832214725ffc06702351876307861d0d052fee18587ce97eb21ac2bc88670d422f025f9c70b02621bc25f8c3f905312fbe0bc830b04a202441464be997a2274c4504177979605dc292868c97cf17f414645358a022d8c146432f8a6a0cbc08d43eb9ffa3ffc2498fd70c49069e7958f2d034e0faa401c6bd18d6200a5ecc7bf0e3115ce1b980790ae52f1e19d82b300ce0ab25c0c3cb170114465e681910a2121ce5e48a6110e527060c989c09567217442f811891b73cac46d8f2c92570fe4450478197860ce40e486da8ef71dec3c0884e859b24ac55982cd1c3d2ef67a18f4107f12eee3bb8a7c9773026c08f4bb78b1a102a2d8c5010b621a0a5dac099063e0a345d9cc31051501b6135806d08592eb64a5869085af279c16b4bab844208745ed4b498236128c04b88f391a2) (ReplayFast.packedGroup 6 0x2d0c1ba839518220e6442c82c518ba18ec5e285b50b8a334400a82030c6a18c42e385b902ea0fc45e181b1027a30445e482cf1732277c1ba845b0452172422c84191ed20e547f38f171ce63e4c3e6847f0a92087401f811b008e2efa162c6b10cba22ac45788a5067e188c19f81b108aa16e42e386310c6a16342c1821d15c200fc0c982c48c4716fc0c986b312d2188c6578bcb07c2230c2edca5b0d4d11fe4378f55167e152c1668dff1c0e2fac7228bdf1c8239642ed81950e562fb425c8749080a1d348048bc3195e2f2c7ea8f0309261d5449a875b1e463ce43f58f751f16288c4f18ff1200224dc1058411197e0b647fe8fed1fb628640ef8c391e3e3c2c21fcc09065508762a4821d06b910e65e181b106cb06142df417597322f241ba8bc5072a30441cc8ad306ca2f1442c88ad10760cfc5698bc3072a0e6421c843f08ba089423f8bc915a62f0c0d88bc502a20f9c5df80d9179605d4275447f88821b2a1b2c429085e027c524809706ca2d5a220cbc303622efc499804f19c20d7206cca47128a0364376838d0c8a047c0428c8b144910665e489d3088210bc32b42cf802e00445c342038b722efc1018bc9128a194c0588c2f058f122c1f340a5814a0b1c1678bda870f216408c87770f5229f218dcbc510b222b415a404783621e4c34287c10b060d740cb8b21063500562e285b9002a011c101841908fd011e5e485c50b72011c523829913a6115c1c38358808f16d45ab863b1792005404c8097013e16e42e38c5d008e291c0358399178a2f2409e82991686277c59e8b47072a0d946b789cc808f17142dc8c5d06ea2f5c32983e7008d11fe5e48a470eea0d621b2cbc905322f0c0d8879307ce2efc06cca5b14ce2f0c59e8b4301b2163451a40d9979a2cd459e8b430d36064c3d38c0f0d0a1cfc4358b8e802b33442e285b50b72171c31d8bc90c6218d4669801504060f9c5e489450ca6011a00ac42700c210a452480dd128a1dd45a18b3d168e03645e4845701ba277c1ab8cd306ca0e6421c843f072a04f46b78bc30f2600520ffcbc30362164c6a440dd9792310206cc6a7008f122c021c4471399005609e89d9002a03c407d812c802b06c45e48a490022005423d847d08fe011c06e80d9025a07fc47181ef006a010a6b7cbcd178a2c7c3f486b30cba0cfc6b44d6d8f7e29f25abcbcb02f213aa1f5cfe71fba3fb41f5900316ad35ae5e1859300b632c205fc0bf013a1132151c54b178637fc70382a29ad3064c1564d67803e006405386cb089901860318061085135961f983951331358e22d80a7026603226afc5790dfd302659f854b1811087610e8bc09abb0e544c345b390ae16ca23cce4b08f12bbe5778ff89263192c498491f979e127c2c5856c8edb3c0c3b647018e0216ca3cec91f0f39356e04885ac91132f0446488889ab3187c05884f8936f10a41fc89b69aab2f445be8be89aa70fe46a8c45707e1353e36583f0932f113424589969a3f347c5e04d49843e014c109453397821b2c36185329a7315e45e74b1993522c644ce41f583ea34e2525cbd10c76292a53cc3cb045507960c881e4916f05e445b46e194f21b826a3ca8d0d0134d619f8d349a8b0f2c3324607880a1d32160c24b0c0e0b041594d3f830a046a658c34711350fa61f48568864f23241934bb983261ae2433c8671771024e251809302352ca615082a9052524c608b8903165114665e681910a311ce678589311e4a1fac39c8f750e961d4e3a98cb0864f2ecc1934ac983622b22370c6e1024934f61a386da9a73060c5ee4d358326208c12142b9830a0ae2151c2a31a6723645f5449d82721272697c1870a3123ce2298a368127024c4794b0d91562c3435849f99c7e1eee4fc832a85471c145f582a3184d1d6631d80cf0eb11e7e3dd879e8eb307241a08758994b199c65286649a5b0bdc35841118fd2044261bc935186d348e59f8d229a571a7439e4d29875e19fa556c01b003200745564d279e721d2a692cbc10af2236a691c70517d5236e5e0830b11b5348650a8c9a8edb3c5c2e4876c91b705e40f841a7834e053c46d4d1f863e22225d2c251174934765e2830b04a229aa68dc57902f217f427a44ef97962f040ba84ef00d21a2a689cf870dbd34464bc86b499ff094c0678cfe9a1b0fd45254c9399261b7a31ec0290c79170e0b685c28a530e34294811e9a172d2c79140cb84c6032a53ec7e914f9341e43585208f6f17b41fa87b6899b04643da87a909992b4e5e2885915a53406129830b0d83287c3604cff862206b43604c6d83aa177261bcf2310db3ce43f540ab815616b2312c86d1eb90d9e7ee8fed200624dc1058c3706ce32fc16c8ffd1ffe1f447ea8624982b3c0c3974bef87ea07642264b81816204b211dce110476384a397c5610b9230e2296cffd0a590b5e00a800d17dd004e009801505ad12e639784b884cf099c25c47318e5e1cc2490c2670e611d2e490874a96bb24847b147eb92423d82168c2d116b90b361668b5c835f092c0d747bd93a62e02391c7bd17811aa66368bd08b9f173c5e843b7876e2f42344c723178912be1d584ae814b007c05243bf97ae0efa261c4ad098512c625886888a2f252c3f5450b8a162f2a1bbc37718290d0e28b8bcc8343018c0d04269868609a2348c6a90d212bbe5778ffa97f706b45fd447988f2)) (q (ReplayFast.packedGroup 6 0x18c431a803b009200dc32c8af8806f07cc0f7817b04f215d42a8803701722f0c2a98337023a2fba009cbc9138e274c056837d13be18ec5e28b4713ba27642dc85c5148e1a9c2458d670166010c01880150b8a16d42e386310c6a026436983f10026279c5a086dd037e116422a86cb036e198c2a880fc808700c42da85c70c6218d46698c8716821b74214817b02360d5c32c804303622f0c3f489c91366064c0888bba8087046c245863b178a2f244ec8a47002a17142dc86310c6a11ec23e83a3008615d455c404383de00ac01d80350086111c302865d0fd22f0c69e81ff0735036e5ff869a81732f144e08a7c815b2efc5e48031002a17142da85b90b8e18ec31a83e70916299c52d8101015a036c05c89df178a2d1c4ee89d9148e274c32487e90222232432e80b115f20cfc4d98679058211540c982bb1776238c0bd8a950635036e4e98bc5166a2d1c59e8b430cda2a445818b0702f61fcc5e18649119222a457c829317ba11740c140ad82023f540568bc90c762f141f38a5b14ce122c4ef8b4713ba27642e48f171af22efc4e98b35167a2d0c00a85c50b7218c41a9866d15221e9c435817b0326036c38581210222010c5e1844d03621c8c361835d0d35060e161818286a72f342498bc913a6271c4378f691eaa00c471b81d50a960b3472189df0c762f145a389dd13b229ec48587290e5639cc5f684b90e9210143a68f930eaa3f9c3ad8c0f0c922f7c628900906562d2c7918f390fd63dd47c58a2313c63fc480089370416104465f82d91ffa3fb47ed8a1903be30e44724101977e16e45e485c513a618ec5e283e70916359c53389df168e27744ec8a47166a2cf45a18031002a16d42e38c5d0af205e40fe8353119226f450e8649067e2f0c0d88365179a040459e8b430b72171c54b87a70326185a080c1c702022bb424c8d1b0e7a0dec3528ccc8203291c55a87a701be04043858695073a25ca1a9c1790af2122c11383530636024454b81bf007207c4566819f12f225f461186b4873b297c1c64365978606c42c58add1266336a056cbbf073a21ac1b28bc9148e2efc1ce8b0b0b72274c5a38b3d13be27745a180150b8e18ec20c817b02e610040df81b1195602b45e18399072e35ba200c63b178a2f2452386a7177e0e74585886b0b7217144e98b4716860054318863518ba1004021856308b2115436581b703de260430144198d4e00c400a85b50b8e0a3404881bf13022b321b2c63b178a2f2400a89d30b7217142438b470c6218d462e88c9137a192419f8bc30362164c02d83650d0910064ef89dd02420eec3858cd50b2616245e18d6d17990e765e48a470d4e26044b94365856a08341dd804312790c6e1468091037e2e7c0f541fd863e2e82018c63b15a62efc01885c701731fcc5e1404589062f6a018c04500622efa022c63b15a500c65e181b1059e00c41be863b178a216400a85c50b722f24318863501720d940908169008622b441d8d07073a089418d8b650b0607641f38605028607f4022439d889a0b1a022c1610d95004e02185c50b6a16e42e38bc90026011408b844d0166122c04a86a70a5e292421543758cfe046438586d886cb02e45e181b1059e00c41be863b178a21642e285b917923224456836507ce2514523848b137611146b3870b13b2118c1ce87930d860dd21cec63b179225144dd8a4707ce20ec19f8bcd0aa61b1c570897903de180a1bac26b13310d965e489df182d02e600a82cf1786015402185c50b72171c1f38bc3009e122c6b384f901710b3e5e482c594c2274c3e3421d93a62e42101c1b11abd03fe10d836481fb03f407f81ec82eb1f9c34240d9979615e460e8bca8087029c0568042808b171c009845b008500c631d8ad3179200c46674013815a004a018cbc3036218ec00a85c50b6a16e42e3804517ae156c06c8031178a21644568bc910760cfc5eb8653178629243538bbf091624cc6b380b998ae046a018c0b901661e4c18d8031043903660a98bc510b23224456865308ae0fc406c8add177d011631d8bc510b217142da804502a605d42e285b9177e2b74684417582ea17142da8d5082eb3224456845701b1011631d85c70b7205d45df8045178a2164456820318ae2f0a101cbc300aa2f2431d883b067e06c42e285b50b7225141f38a470866122c22289d91ace0b3c3c9803b0aa607ba06ccbc9085210bc04f8a490e762e6c39f8299075a2d0c59e8b350e16118c06f87a711021244589404598ba18ec31885c70b72171400a8bc302ea080c5df8bc9178a2164456883b067e06c416289dd13be27641f3848b1ace02cc3c98117015a1004226839908ba24e42208bcd0236054421c858d0a92164c570839b03260e7406c8b65008a165c27742cf8d96046c04b8428858b16d42e2801517920a6452480b90166087637d811684072f0c00a85c50b6a171c1f8845b01662efc0d4c9e7019a06a408b40438166045a00ac20300862f3400a870282eb2f2409ec9d3182d00560218c5d0c7616e400a806b0a22011e5e18ad2808716e42e28bc9008e01ac1f3848b14c2010a023cc5d0c76171c2dc85c5002a080c5e28859027a2f241ba8399072a2e644ef8047163e2efc57081930f7e26cc5c4404798ba18ec5e285b50b8a334400a82030c6a18c42e385b902ea0fc45e1822503622f244a28b99167a) (ReplayFast.packedGroup 6 0x1c2c39386cb0d2a2f0c027873d0af6049a1e4c6730791294e33982f705ea0bc41708bbf019e0354529476b8ed62f42529cbcf0c862f242358a5310d62f0427083c1013e31c2283cd09177e033c5e78bcd0ce62f5c17b82f505e20bac54785790a0d2a3e5eb8a690a0f15b45e48a471376338c1fc81e70a0e261a534cbc9148e2f0445986a114be2f5c435896d071a29a408287dd0fbe2a0638589ba8d271a4c0be873d00ba15ec3024a79942a2af465e822883f32f042bc80d501ae0bd417882e1143e23bc098816f0e4e07c40fc8bc294e732340b88b28946b1b9c39d4867844a084a432c5e707ea0a5e30985d880a72f0c10f805280c317f40bc809700c20a5a3d5cbc10fba10e2339c67305ea0bdc4328ce5101213865e48a4717821a8445589ef0782297c3738435148e2f0435088ab11621f343d587a509c2114c433467397920bd417b88651782339417882e10bfa0404146817b179221945e088b30d42291c14c86730fba1f7c3858a68944b27ec429416b82d631f2434cbc1115621a24ebc1c90f1a2f124e4c5e7155d27063d888b0862b0d040e480cf062a0c121a9c9dd13be2f143e68352937b35545e6456b895a29fc2b541cd9786073402a86d88e733d5443787389373114c35349b388ee1232423c07908a603b22e2c9b9108e17124b9cbcf0c8618024b7c0f901e610922dfcbc30b7e2fdc10b4969862a1932225c38f08ae112a0c3c3a3030e046a4aec777144d1996098870a8b5b2d0463340a187ea1992045c08b014216b249ec04f025d0676244819c91ff25b447dcc8b12e115a62c1859117b509b6136856884f3187c3718d6704f123be08b864b190113ae5e5837909d5239605882b68b6b14042da86828d572efc19d8c7e8d1f1a3c355817c9137017435b889a919f253c3498c5f18e605f2156ccdd055903b63ef89aa815302a467740e581ca03b421340bf977e184c058834709f2049c05f811a91871dec57740c994260322458cbc10f9a19ca038c34f00e213a210cc34700b60862457c07d00f605ec0bc8bbb179503fe07f86ca914b2f0c2c58a8e883310644b94889873224942cd487b8c2608ac3f8c70b17a1098e18f88ce84c309841318642886f09141868afa8837106c21b8bc08f731924358883b17860cfc02d82430fc206cc5e047a788a62f223d1c05d14e604923cec01310f512461b9849085a30b4470882cd165630b2109c21317851c0e1b98d6c899b13345e54701835a340221fc81315990ca6194843e8df7274c1fc8d668dc72df46ac416390c2058a36ccd3d17851b1e6a48bc281ff03fc5e146b595021e722eac8b3111106de54081b68b9b162c56445c399622f0a211c42317890fae12385c286cf0d9c1f543fd97a217542e6408f87fa023a088c7e302210a8e04a8d628407080c5e0427784ee0a8a1e2c023003e08a21d0c9df14c90e6e1cd83a107890f8e39f88c907c51a6e5c08bbe8cf72f3430d84688cf314045b1866d81322e72335c70b14f1198e30c860b1755195e1e384650d0d188e37187008adf2f3c2058c250add17ee5e58a7f16c628ca2a9cb0916b6154a2e2cb17132916e653f8b6e82bb057461a45979a8a2f421d1c5bf074630f22adcca517a1154e463866a8aa32f143e68b0c81270264213842b16820d3c049452f919222cc330452786fa0f4a288c7b90f4629f2277cbcb0bfa2f2c1bc8b5689232f343df8d6d15362572200c527080112362be85fa88ff0244124828c88fb118c5b3447b82f217f45d9822688e3127c08d88ef06f6346a220c85916c61a0a029c0530d8910e65e087a511d51066634896e880305ec2784213842616fc0298d3e874716fc0178242841f34d4610820e873b22b439e873f0d3a1bb43d9435d812e116c2154357849a216447d42a3854629ea1a9cbc510b205a458643378eee2f42065c81d0fe62f32047c08f01950c6e5df8487024d0b0e28085ed0d050b06122830b11fd0ae6587848c84f32f1c08d427797d618dc53d41fd83761f9c5e241f3861a17b41298ba0836f24044584183873224942254167977e04e4241812a82c71f746a3411d979a2c7c35c411190c219ea009c0131731040604f847081fb2f3408d88ef1a5d036e7c48a18817306142df819f0e2502ce05887f0815b0af415c4049806a00ac0934043978a24fc211803b90c6168201bc15f02c62712009c013178218ec5e28bc913ba277c5a389d68063271c1bd8d52802b2efc4f3811700aa04ba009c5c50b6a16e42e3863b178a2f2462e803100262f2c285857902f21dbc1be806f002a07f45238445198619245e181b117322d0c4e989df167a27644a283e7177e122c6b387930fe607bc5e686a514be25c40b3897d1a21005631d8bc5002a00c40098bcb0af205e44648c870a1631743b7806f0b8e16d44fd85a7023623244598091037e00e2009cbc9128a26ec5df8bc913a6171452386a70916004c22b8af8802716e45e489c70b8a274c056837d148e18ec5e286a70916359c05989df168e27744ec8031002a16d42e386310026232418f8c13137a192419f8bc303621e4c01b8bc30f2606c418b827708520d7449980da806f334c04f80910e76045c35280550aa61a2a009cbc9148e1a9c24580310b8e004c5b485b9179217144e98d67016600540488117024206fc4ef863b168e27744ec8b430b8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f342498fe71faa3da45df8d7901ae03540da8f9309a22c9c81983490972030c71b84170ece1da45a5819710c621844fb815a832f2f2459f854b059a00a401b8bcb095a0c646fe8e0704ee39144858e4b178637ac2ee8d79036a2c9c1a48bbf0186105c71b87670ed22d2c0ca872b09722f3c06b80d509a240cc7c98d09031a2f3480484931fce3f547b48ca102b73c0c39c40c39a1200dc5e580b107ce122c42c86a90b62030a000cbc9000201f44ee8a0081870bac058815d143d00a60148074817302e45e1407581aa2efa039c8a911722f72014c07307160e64256818d006e2f2c17a82f105c20bac17b807510d62c2c5e7836100520f3c5e4813102b6030c260824300720cf42808b63032d01d6039838b073212b40c6803717960bd417882e105d601d401483cf0262056c0618243179e2f24260854f067a14045b18535052627ec08083a280eb2efc17a82f706c22f3c039838b04620e64256818d006e2f2c17882e105d6035c50f84d1179204c40ad80c3018a084c220807505e2084c0678bc9006e2f2c17a82e105d60f0404f85350cb61a0c3858897119d01d65e0807502622f241758863112e0f2c2298695113605f203ac6830586228403a870b063a2a642904197852627ec0cb43a38072065e0cb811a867b00dc5e580c5179a0bc413287e5175a20245238695177e084c341831d111e297c3d942658e16165a109c61f157501d62df81dd074501ce5e48bbf097600dc5e5818d1a12301c1f3848b05ea0bc417580cf00e6301c30f848b0326056c50f802904ca189c2cd845b097a2f0c109805b136a01d41f240738e260af403981310186166402886cb067901ce38982bd0916287c01482650c4e166c15b805100e628fa2ccc0371796342460383e709160cf41f3848b05ea0b8417584570d9616645e7854f147e00e42bd88b313dd0cf622783f9067a00ea2ccc48b183e0f92039c07307c912f64c5811c897734241788bbf157626340ad8265143d0ff64c886b287c32f341f084bc831b2fe40c68c0d05ee12ec0c6c2f505d606341fe859891232f2444b889113350ff65e88bfd05e20bdc1fe451b92c2146a4e1c9d313730fe462449b78c1e30ea4cdca47088a10cc4ff497388660e1a48dcb3f0bb903ee07d812e92130e3464b8aca90ff29dc0da432b957e0caa43ec49907391146135834f08a121e637383b490e707641f8451186e601ec03e88610a211b5e53f8d548d0304c436b899b0d02045c5e0817b09d51aa65b185bd8c362f3453f84dc867b187c1fc85bd0d510cb6196833d17b509061208841178121960cd83c6909b3c5c2e48ce889432f441fa84a080c702d4031844c900f2d8463d478b87f2158a3b5c7af0ec51bf6323811e8dd713443db46d58de61d120e3c8b9038d05860cb81610e2519ce40e8bdd16aa2d4a338c613157512162428bda8c9b183c5634647979629fc484864718ca05ec29a43fd97a2183c1fe45b1872230ba2cecd0d17a1137630f86130d05067e0c2821b0b7d05fe5e7817f0b26062c2844007979a246c00384dd0c89065e0cb819f03e1141e4568aae82db2e540b68b2888432f2452388728433270c5e0417f88d62f3c4b985930d3e35ac10c817b02fe07745a844139ad6287a111c223109a2f021d1c9fb07460a4a207cbd110c235521e4c6a7193a1ab21dfc7b1100d0e6e5e48a4713710a5e390811a846b0af436a41f982f200e20fac61f0b6105461d18712805308d40148116806f00dc4e540cb94a21baa030c5010bd2156a01bc67317ae26ec17882f71a120f243b58a53179219cc01482eb05c20fe44ef89dd00c2223c43083cb0bfa20245238727151e186c30c803680c32f2417882f71a120f243b589dd13be0fe433982f505c2032c5e48061148d032e2fe880914d20f9c52d80cb02f2089c25289fb0202236c01c819f0236281424583f90842104c27a82e90b35032e5df85fd05e20b845e083c1116627bc3e686a1020202ec33888a317ce31c437e810902f6287c2ce86bd040a026c3c585ac80c32f2417882f707921dac4ee89df07f2141c3398bd70d4e299c52d8bbf019e22b453485fd00c21a545e78b8b19ee1cf404f887d10f22f0c0658bbf019e2f24030867317ae141c17882f70ed62f3c2fe82f514d21a9c4ee89df02f207d453f86a309de15b41be81f902a2204a0facbbf019e22b40308b8b10fe2192065cbc111621f34517819b13562c14084897f019611944b8837d073610a4578845d03e901861e485fd05ea0bdc28382f10ce61dac5df80cf14d22f245eb86a714b6299c24589dd13be0fe4170870b0cfe2f3c0988a1f040a0e6c14b869900c222b44ee89df13de28bc0cd86a10f1e04245ee406197823494030817909de01a401c8b6302361b8c341439b9a362a6c279415192fe31da01bc6950e7a2f0c5df8bd70d4e122c058894d17ae1a9c2458695179e2e2c52f809f07362a5c36585770c9a0544101840f071a1f7c4d5896d00ba2c2c01b86a287372f245eb89b70b360de41bd839b077d2abe376874290cb0bdc1788865151e187c3414a9b97821f34475cb0b0f6223aa534cd3914d12a5e5e1845b08ae089408d8203030a1f7c5b689aa929b2efc027894c951f34245df80b1019e19cc5eb86a709162f2417882f70ed627744ef83f905ea0bac27c8cdf185e01ac50f813102d6) (ReplayFast.packedGroup 6 0x327a065c453019604623b3cbbf179a2f244a28a470ecd219e12f83a690932f4c46686008827104c235421997822c2c10c484790c6108a40bcbd104962c0209acbbf026a24f2401c8b3178215e42ea47cf8f26046c01a81ee85cf093419f82e68a97152c5f58c271562246a0e1c1c3061a1f3a27ec50116c613f222bc45717852006630822917611fae602832a8fcf2fac46c8186879b1c3464883cc88af116c22b886684cb2f0c1a082648ed32f24229857e854b2f0458582a48ecf1ab41e489b88d2f193448546118c22092c19e42a58d2e0a923b2cbc914c227544a0474b89161f1a3a3caa1154e0f4a0c3c18717d6309c5588c6c8e83165c7038c2718a637ac6364739978237a431b8d22857f37ac31b82bf1bd116c639485b08d27191c32685b08d030cfc349430386062f42061c0c3178519ce42e8680892329fc339427996fa09e203ec07d09211c164cd8bc888c32214218846111162f7423289428383165c0e047039e761faa37ecf3b16b91be679d874a8daf3ce45ae46c996961d1a360cb4b1e491ad649a87468d5f24d479242d185a2390a332c2d11c8906561688194859b0b34721464d859a3912323c2cd0329106e20d87648c07106c3b34601883639022a5cb3f0e09075659f854a830f075438240ab830e2f0a006c00d0155065e0cb8bc48bf70dcc45745e580fa1c0a2f0c7d71196229c451419f93a6067a18eca83063906d64e981b4874f0dd41d341b983722f122dcc5b917a1008600f80208bbb1b5c5e8444199422f421a2c44117a106761a2819c85a72dc4169448d86421232192c325136517665cb8bcc8b9b0dcc42340b38c3e02ca20ac61f082917063578bd08a232a2428843c987922f222dfc5cd179d16a61f3848b0d3506de4a489d1036d0d0e4a28b10854b2f0445589c084cf37fc16882a5068639cc13385a917d916c63958ba704cd16a6722890a8b33392c20b872c8b2f07542a54343832a391439541e98092310c0f4416d82da0d0a2bfcbc9148e0f222b5c8031781083e5e1833f0326083a038c37b00e210a22abc7d70fce29345e0454f8f7e1882290ca1518021784295438391da0e0a28ac38d11f6242225ec457116912ee5e08bcb09de226408b44af837e23ba235cbbf00b62f92227cbbf01620cec65b87fc87d7092c54543e5867624421dcc3f51a9d0e8e5e58b6314fe17ec08f8c8b095d0afe41b8bc281530afc22d80a886eb004c4e74361928a277435a4349806a155a19ec5ed1002004c25985d886632c2c53a43239202046218ecaeb19e50c0e2b58ca085d712cc31d82ea85eb1bb41e042eb84a609da170c83313e20462161c09911ed0a5656b874085272f041c4807916161a5c458427787ea1932132cbc300b61702055c25d015508ae2bc8179051a027c1f141b9835a0c0a0dac3f908ae166a0cfc3f9089e116a0cbc30b037106365e68bd906e905fe1988cf082db15fc2c38bda82b70c2c328407586fa180a014c6cb1982187c01440019792067c201800105ee1edc59f854b059a065401b8bcb032e067c00082f705ea11ac43582770e563c0c20b8e4b052606345e68001032e2f240cf8bcf05ee0bd4235886b148e11140ad8417006e2f2c59f82771e060f9c2458d0905e20b8472b8e6b00ea065c0cf83e7112a2614448407582da22cc5e08deb14f60b046258349126a06d403a8e1119ea077414a86cb07162fc42cd407596f2177403a8dfc82db00dc5e5819717922cfc0cf800105ee0bd4235886b04ee395c0c68bcd148e11140ad84171cd63c0c178816d0d4237ac53d8c4b06922efc6bc893501ae033c06a817f10fe06d20b6c18d179a00040cb8bc9033e2f3c17b82f508d621ac523844502b600dc5e58a7f1a120bc417083e704ca140411583f914562cb44b5837d15462a645df851504320c8c50f816d131908ae0cf8037179609945ad8bc9148e06345e68a7f00020f9c2458d0905ea0bc417582f70bf227845db822b114217945df80cf01621cf46178d690932323a149ce571cd61cc2010c01900422d2203ac60107d601d432142659792291c0cf818d179a09940008bc9148e0bdc17a846b10d60f9c515898112d909964f0855a82b7291c01b8bcb14fe0bc41f382f7115a0f540ad88490bde099451587e5175a1a5456c8bbf019e297a13bc54b059a39147218a7b04ee38dc45987d70d420efc70388591146205c6fe41b5a0662f24523819f088a3c0c8048037179606345e68a7f1f26065c00084931fce3f546848f6905e20f9c17b87390ed21d9c71b83d502b617bc1328a2b19ed067e00082f70b39065e5e48bcf05ee00045e18601148e0ee45eb82f508d621ac17882e107ce16744dd898112da2efc34a86650d81056e2808b630d91000600089588187067c30983f5198102ee0cf8bc28053244c2cd8c0707320e2c5dc82b680030004014858d031a2f3401b8bcb05e20b845e483191786030c58587d702b6223c44983cb0c5a2eb45df80cf078227bc08080bb0df9056e014803717962f2425683191786030c3eb8b0b179e06345e683e705e20b8440483c1148e22cc3508a0f013e2efc2a989ef14be234c465864701ae03542d484990df2134463a817b0f5a14d408f85c51831030e4048b3f005200dc5e583191bfa37ac2ee8bcf1a12152c16681951c0e09dc722872b121640245e18e4b031a)) (q (ReplayFast.packedGroup 6 0x291c01980e903660ebc00e86c308562014216850117960df416980f5179e183436d8bcd0ab629fc38580df152212643a286ed0f660f6c0aa401d81d20ebc523804d17a2007424a894502762d8c16980f50c1a16ac085413b80ba0cfc413894501d206cc3628217032616344418bcd075e22b40198a47009a2f4400e8bcb100a075c37688770276156c4b889dd103219d439089150d960d440a5866e83af251452388ad076a1d14218813b12e20df435f410b878e23fa074c8ad0066291c0268bd1003a209c67c80b30dda21d443b80e90d862014216837d179e05545e5805d07b61e045e683a314fe042a0aac94512e103a65e78827035a0cfc02e86c50b1a220c5e885830b22251409d897112da0df464580e9084904ee1c6897b08cd03d65e883450cce277c3bb40e9979620142fb81d90612017439082c90d9605540a18bbe809b17b402640b3948e0cfc02e83b50e8a2efc09d80cf025d01364568033148e109c1be894512e200e64bf83e6806b280c35c402b84960eda00ecbcf00562f444568033003a1b0c402842b179609cc1408035067e138a01acbcd14fe0d140598bbe803b00ac5e888ad0066291c00e83af0366209c19f805d11061b145e689450072251452381b30af2201422c84550bfa05e4213837d12d61fbc0f88723006900e65e58b630bde1c2c06f831d1252145201ac3210ad100ae0158bce80670cfc02e809f076a03a407a812e805722b401586c30bda00d4215402b80662f2c00e81b3104e0cfc456805d138a220c362858d0b22160c01a85ed06ba00ac4a28193148e1b74215837d069e07641e98a3712e20c5c435897b12fe157435c8113147209bc59e8d028067291c4568033006b027c04c83b4806725142f3842706fa25c4017c97f0d4d00ae318848c803b33e40d6801d179a2f3c413833f00ba1b6a00ec02f006612b4413805d00562f2c1a2801c806700bc67c8bcf098212fc62e8701177d00be5e7805d104e00bc67c8a4b19f218ec4a28a4710ce2f2c00288ad0a2a297c67f8bbe805f2f44017802b948e33e44a2802a805f2f2c5b18a7f0d06007630f8a4719f20cfc4568945005e0bdc00e402f835a1c841f38bbf091635045d489a30af61cf2015c037115a017400e4005874a0eac00283a2803b2efc67180b10dc100665e78019006a00ac5df8bc907ce291c4a280b1134628fc3028bc304fa006401580351792101c1f38a61148e0a641fc8bbf0162049c19a8a3f178a2f0400e8575007207f417383b68033101c5e4801917a22f3c5e08d57009a00bc11c823d07ea2dac00ecbd1177e2f0457c80b108b21154093834b03b2238c2f18631007234142eb803309a1006611f865317822f3c0eb803908de2f2c2be8019003a355c3c98bc3009a00bc5df80b1147e049c19f834b06862f241b089ae868702c45e68bc10cb21b341fc89ba83d3274c1a141d7979e2f040dd8bc503fa355c0eb8019003a1e4c5e18bbf016207a419f865d10c621843c1cbc914022774393440797821e0c6a6802f009a101a3c1c02b006a101a3bdcdfd178607e4177884885f7392c20b82fa8edf1dec2ef878315dd1d4e20b89f88e83394c19547039eea1d4a37cce370fd50666256849f137905de0bb8198885310bc1f88429013e295c456873a8dab25745e846af97ae122c4a046ab8dca30a41e646619e161aba328c8ad0da9179603d83730f6a1792247c3f5094e1e742474343948e0d0a2b8c5710b01163e2bc876e8b03004c3db4571894e2f2c1b08bc88ad70fdc61f451d8c0634ea28bcbc50dee30ac33044ed8c32067226dc58b0a3907f63f081cf178207f45e1446f978215e401c440b9ff22bf47fd43e99a4e34c437c43e58a9634da187c3970c36121c622427f8c6e31b45d841f99bfa1d020b7c86d0e0634c205ecbc1061607e2016cbbf016200b2057c30f05e60bb40008057017a02bc37840bd8ece2f2405e830f0c7630ac17182f3177e121c05882ed000209fc02883e5076212ac0b586cb026220f402e846b17862f440b78bc9061e18ec61582e305e62efc24380b105da000413f8051017a0f94255816b026201742358bc317a21d9c3eb840b0d560e2c1f481b509b50fa61878c2b05e612ac0b58001177e02c431d8bd105da09fc02e813117920b8c2438051017a0f942358bc30fae102c355837b107a04dc0b38767116618cc31c80310bde0364237817b00ca15ac55d88410c162c8452085810a720fa2237c4ed0c161aa423744ed89da0aca0b7cbc10af205bc0f58517177e02c4355857101f203cc1bd8c6f09b515c65df80b10d560dec4b74517915a291c35284450e761b9c22987ec89db1a8c2768363148111be52086a288172f2428b840a87cb12ac0b5876718e217f45398b4907160dec61785dd01b204045e040bd861e0bb40008bbf016220f413f805100ae1b4431d8bd105e60b8c615885910c6218424d81170c9617f453987690179015e5df805704fd02f624383e5178e30bc05e846e88172f241e08a470dce27d21ddc1bb06160c120adc1bb02b50c3e5e48817048a000436880af061e2f5c1dd86431262192c0988a47088a1ba45e18557023225445df805d12a90c3e3688001048a02bc48e8bc9177e121c058833b17521944092883d11920c2c18780571782192c2b8840a815f02bc1fb8d5a8817102c49189ef0b1e) (ReplayFast.packedGroup 6 0x2ce5df804f028a02ca140c04f110509f678b8d0b047909ce05c86ca8307060c4cb42718d0e26742458cec84df015412e42618f0a0a52050c3f90141039e0ef8c3281cb109407280e7141108fe5e6891f093e135428c423d8b9221b2106cd330a9507f67818c150ac21bf20e2ca4505a504be4558b0b077d044e08f82db133d03a65e4870b0d5902ce5df8341006e04ba019c03317a2216404088ad00ba2f241f38a47128a20ec245898f0dd2228c222847d02262f2c01b81c480ef2f2452386e9088a28b2019c8ad179e08e45e581fd01020174019863b0cbe34241f3881f016500ce01984ad0f6d00ce0198bbf068e02c45e48a4704722f2c5e7861307ea01741f380df131e133c361820d00ed00ce11c8bcf115a2f2c5e08033075e2f244a280e9137508e65e7824b074d07f60fe81b100650896309848f04c2159210bce070fcd083e54a8a9d0831083602e8193104a27120f6ca4717822a6c3d5890111e5075e42c8bd0838b2efc1a3871c820b392c08241b3816209e20a5c48b0e3902ce2458bbf068e02ca074c7dd0e1600aa040c003049a1694001885917a20fd442b8855179e093419f88ad00ba2f241cd8a470916263c5df8613074e268c4ed861718ae340c6a0857b02960a540c985010e86020407440f581ea0e720bbcc390df905be61c8cba82ab293c4d3896c81eb042407a41439e1602da092cbd314f21802082cbd30e8103ee71f8d1481eb2b9457384990a620b4a078c1b1179d02fe5df80a71426049a001c003179102de360816e809b1a8451a855080072514001402f8bfa05da001c02f00062f0441388ad00ba2f3c068804d005e017419f8a4719c6000c5e080b7006e1c72026cbcb0066225402640b797a20d4c4dd40758f1e1e1a026cbd116c61ec419f88ad02d20d4c07a855b0daa183440d86e714ca10544404035820a1072019c0b7178100be026800317820cfc456805d00ea2f2c3d88a470d422c2c10c8033112a00bc4ba86a106fa24044ec86e70e7600d436e40b3934618d43188bbf07ea2be422c8455044a1b1410b8569030a050c05f4075979e01340018bc1067e22b402e85e700ea18ec52386a1137600cc017881306fa125c21289d9006a21e203ac003178201745238ce30d422f3c1fa88ad13b6173c43383b508be0d4c3738a00809b000c5e088ad0de61a840598075009a33e205bc7b1043101363ee89ea8007251400140398c1e0d92005cbcf094e216a001c003148600e441386f300ea19bc2cf88df19c622b402e86a70016013203ac8ad075e1a540598cf8809b20444ed8109199500e61e883b30ca1000e0018a4717e1000e4a28002803b1dfc283400380722f44001821b043e007452b805d07921a9c24580be8073007452b80030d86111437486a709160f2419f805d0072166c38e861f0c361aa41cc8bcd179600dc67c83af08fa19fc4c786b280730f240e2400380062f3a01ac0f101f5000e00e8a57104e0cfc02e81b1138a1b1444181930b1a16442c1894500060da401a83e71312122c4a28827115a1ba405b403597a2184c0264003803a000c02e8827067e06c444189c503261b142c6803514ae22b41f389890d72187c0898bd1067e0f9c2458a57177e25140d886c50b06164439080b1134602fc4ed804d1a8215ec024857d06da27bc0f640039796173c02e833f104e0f9c4c4848b003a295c5df802f128a26ec2bc81b10d8a160c2c8858d138a220c45686e90e4202c400181250bee0db401b835303da1a9402480750071000e1f3848b177e25145e68193009a268c4ed861f0c160aa464f86b300061a5439e414b87a234aa09dcb0b1a31044e1f3848b179a017453f89db00ed02de5df8bcd067e017402680b10c3e04943598d291a5900d65e68925006a108203bc791179a0f9c169898910fa0f72026c33f0e420132017c977005d01363538bbf0162181466f86cb0286076201cc6cb085100765e7805d104e013419f880b00ba209c00e80810d4a0ecc350803900ee02dc361850117a2291c2ad870b13ba277c54686830c1a044c2fe807682272f2c16987a916e62a441be8499073a13344b18957050a0a2436740b78a022f440268a47067e22b43628883042e16345e681930ab61c2c5468bcf0d06183408982d30f5202dc04f80e909be139434541138bfa2f2a03bc039009a291c00e8081104e01dc08986c30f2610bc502826b17962f3c5e88b6301ea187c19f805d10360d62089cbcf104e0cfc02e804d042e064c4418bcd0d8a163401c8bd1003a1a8452383b30d4a0204456811305a62d8c53f85ef01ea1c2c30687a9016e027c074842509be139c3454113803a1a8402686a5179615e40f7410b97a229fc1a240b783de220443585790596238433b8ae508c100e62f680b70d860134523842b085e0df44a28283050e10fc01c40b7816e2f3a074cbcb179a1bb437387b30f6a1dac54840b7816e007435086a5009a07bc2a385490f6d01de22d8077085502de5e785ed016d037e66f83e6816f22b4413833f00ba0134362820d01d22f2c361820f148e10ac217837d128a0a0c1388287087e260c4bd897f022628e419e8ae11a0501de19f805d00ee02dc06f40e98d86087c523833f00ba201456885e7139228143a18793142601dc06fc127128a338a026c1b3035a33e200ec827067e22b402e804d17a2))) (q (q (ReplayFast.packedGroup 6 0xdc0e4891717320fe4076400393be136400141c590b216a44a281c5124e0bd4546879f0f0a0a0a0a0c00b179603fc01b8c1713be27743e68bbf0162002c19c8859179e07242d481c507ce0b8449382f5151a1e7c41f81410f0a02e42f540ed97ae2f2c5e081ab177e02c419c8a4707ce338c41f8b850d96166c0358117011603b41bd82e909e5000e42c89df13ba1c2c51780030fbe22ea0e2cbc9128a01de4558859148e01dc07480030b9905a65e486ad086627743f440ff80160ef207ac01506f20fc421d8443025903be435857909c103b65e0811b0f260a22059cbc1006e2efc059834119c6029c5c1811a814f2efc05381410255002e00580c681cb127c30d838f0a46136a01cc919134a1912015c1950b31002e5e48c17009a0d4c5e48fe7179a0394249886f1ed2002c6548f171ce635e42cb8deb030e19345e08837009a21640158bd316762fb478187950c8e1cac25c86b50b92349c3a680391faa33447aa80d11eea3e2c3ab875b1f26288c4f18ff120020414785884d03be28647ed8fed1ffa0fbc1058411197e402416c4039979a013442c800b179e2f047c9886f1af2165c6f581870c9a20dc0158bd31676191c3958e7317da12e46548f171fce3da478185c901da1ad43ca8d271eaa00e43a680d120663dd40828f8b1e16288c42690090d5503965e7800b01ca2efa076c945009a239a072cbcb178206c444c8cb5013213bc25d856b13ce135a01ccbc1177e12c4047803881a33c0c78b85c9186d030e08d838f0a350206785884c80a7120c24e402b9af200ac6364039977e0d1c01c404d979e016201cc3f5177e2f040d885791a86179c25e8383002a0de41dc8aad043e04d407780e480572b546ff400b97922efc015885900162f34456883b067e23f2015cbbf00162f340618d6103aa191c45686491bfe381c106864d0e56014c804883b067e05a45e7878d17a2002c1fa8bcd0966183c81a858b1fd239cc7b48f03007232b45238945009a24845e58fd71eaa338c3e88ac1121611a4437802b136e311c6bc8bed045237a414c8c011f260f9c24b832901020a1a061c24d0fe502064c0881280a72efc4a28bc101022b4c5e781b100162f342c58859115a20ec19f821500a62f2c523893319c626ec1fc86a9184502060058bcd0fee2f440058945115a192441d833f177e2f3c5e081b1179a162c10a8a471266338c4db4053979e002c5e6858b093e2b045e081b1115a014c42c883b15a60cfc4a289bb07ce0fe42458bbf188e24cc238405380162f343fb800b17822f3c5e6858b093e2b040d888ad0c9220ec19f802b97a20f9c5df848b126626da005c00b17a200ac1a98c168057002c5e88859115a20ec0408cf900a603b40058bd110b222b441d808119f2014c523894501860eb414a81090056042c35481c516f62dd41e380d081db2f2c08585ef16f62dd442c8bcb0d522d8c53f88ad148e25140e280f515221ebc3d4870b075a297c14a838d0212034632b8b15139a09c2061c00b17a221645238bf1128a2f04456883b067e33e45e789d715a600ac08585ef0d522dec38580f508c62efc0588ce30df611346178365073217442c680c280573f5c0058bd110b20ec44378f691eaa39cc0ea8ad31bfe381c106864d178220dc6f5891b17a62cec5f68267020a1b24202874d00a609f47ba8f8b0eae17248198f171e063c2c78f8c3903be1b7c4f18f93143200aa061c93301fd00ae804870e8017002c56981ce8017030c43880c30dce002c5e789d90ae200aa061cbcf01a2093406140d1979e002c11c8bcb0c261ec445681cf06a615c45b189d904960e042d94039915a0f0452389450dce2e342a887cd01da020432f400b90de3da402985c91e2e07546ff8e07041a19345e088371bd6246c5e98b3b0c8e1cac7398bed09721d2478187951a4e1d341fa8945148e2f3c4568bbf19c6073c42c883b067e00e47f3810515f23c2c78f8c390592002c5e58fd509261d5c3ad900901a2077c36f89e31fe2400449b820b082232fc16c8ffd1fda3f6c7c98a18839f00ac5e740d194da1c6a005c613148e25145df8ce3016230bc5e7801303620e9c005863d00d61bd205dcced15c100e61fa8c470071014e5e7805315a601665e8802a80a7014c05d8059179e22b40e780d118b2030e42c83b681772f441a9893f07821b9c2d0405980b22f2c0298bcf0176030a060c3c1148e1734373832311e502ee1e08b0b0dce07b202ccbcf0b26016442c801301a2089202ccbcf0da20fd42c988ad0c26173c1d386350c62093437a80d10e3e016422b8243054e158a029cbcf0b2622b45e081b105a62f4442c883b067e014c05d86cb01820b4c5e88859179e2f040d88593115a20ec19f805301761b2c739883703aa37fc703820d1bd6246c0828e4b177e35e402d86d901623f9c1348fd70bde1aa43c542699f262f4442c83b110de3da47aa8d6103aa381c106864d106e246c5e98b3b17da191c39584b90d9210143a6900920661d5413440c1979617bc35483f901822efa134c86f1eaa3da47818f0b02863dd47c58a2313c60f347f88a190ec2077c29b8c152002348413442d397822f3c0d880c383fe2efc243834701850b267b4864105923dd2165cf690e9a21ba164c6d71a621bf2144c34914110a1e364827d080a1c0a142c231022d0a0e1c68c5b023d) (ReplayFast.packedGroup 6 0x172436b40db9eaa286c06d8f7d1efe20d43b8847310021db20a8c75502a105fe0268bc902c70004162416190de1d3c62681478eae051a0a0c0fd02810576099841082b71d3c62681368067061c46c8032826b3f6c0968a6f158a03f409a4151901e051a0a4c20b0ebe2bdc3e88fe6828f1d6c51180fd166205062089001026504de3aa8a230eb62cc407e9001026b2d34099c93701dd04be7c38558825b1c343ae41258e1a3fca089c7290e59042e323872a81ff065439540fda0660cca079d0330a7d03be819840881db40d419940dfa06a1022066c9410b461ab2061c48b0d0101f60618bcc80f701ec03e40c18ac6060a059c7cf178101c60388bca814b061c092409b8b1e2f2a04ac4a70331022603c82a4810b211c5e240818c660c5203bc63301d901d620d804b8a96180201cc089022d00ce0e08bea802b10143a7400d9e060202005c8c30efa1dba001c69d04c100065e4800d179e00e4000800b096a2efc2598bd110b2162c25681c90f36277c4ee8003145e095469a826f0fe500365e78039000212cc5e8885917921e6c1fc8bc1177e0f9c006848b188d0036456800b179e00e40008bbf068212cc5e88859093e2f2c5b184ad0c3a1e6c1b289df13ba1fa44a383871046228a000cbc9000200540524001809a00e4256800d17962d8c000803301362f32006c039179e00340058037002a12a404381c2801b2f2401c8bcf001600045df84a9006e0f044a28a47013e338c5f8800d170a192a00ac001009a21645e68039095a2f3c005863b05da0bcc17b8bc900ea00545e58b630f62026408585ef014223744ef89dd0f9a187c5df81350162084c65b815d03261b2c5dd899902420a1200acbcf00162f2400080750072157c5e6804d010e072417b864b0096048425584a910b218ec1d8855505e60bb45df8015170a015424588f901f203cc5e489450f1223c449d8805106609ca03ac00b179e000401c804d10b212b45e6863b0d320bdc5e4819b124e1a845238791128a01d42d44001979201345e68bcf001600e45e08001010e01dc5e58bbf019e03bc5fd4077977e033c19c8bc10622072462a84a90956192c00a80cd170a23541c186af099200c2000c00b00022efc0588339009a021442c8039095a291c0608077148e2efc0588bcf001603d419c8033115a013442c8039095a2f34042869903920b8c179863305ee15340b0846b17e21e444a283e7053216a40358ce30d5213745c28bcb16be192c46e809f0e7e051c04a4077948e2efc0588bcf001603d419c88ad009a02145e08bcd007212b40e4803718aa12a45f8894519c604b40168b850c96097446e830502fe09e404f83130b820ed439f86a5029202cc27c81b50c16198c5ed856900ed03065e58b630d5202840ae894519c630bc6638231073e13142614001800211aa04acbbf09163264514883f025a1cec39f87870d4a05240ac8b150a662f6c3058182810b01340058039179e12fc2608013178207244f4407785d209b2035c945148e1a9c06f883f0d9500e65e7800b039203fc5528bc900d6025401c80fd128a2d8c5e487b116161a8417a8a4700ee02145448621022611b4548409b81822c2c35082f5124e28cc3ee809b025d01ae07f800b0b3900e65e48945148e00e41fc86ac80732efc0588095026621643548bcf007214645e68191128a002c5238ce306821b343f982af05e200b40d0403997922f04099809510b21aa45df80ff179e25140058039165e17bc1fc82c7177e0d0405880cf02ce17fc07a812d170a1134223813704ba1164471806b0a3d00e65df80b1012a21643548a7f16c6002c1a080fd148e338c3cb80a1089a117401c83a30a0e00744a6869b0d960bc40564133977e03fc5e78bc100160dfa07fc0ff179a056a077c00b05ee2f3c31d8bd10bde0fe417682f3021603ba07fcbcf001618ec5e880950bde0fe408582f705e60bb407740fd812a2f3c00581c910ce2f4442c8b6301fa16f411f8bc9012a002c5e788670bde2f444ef89dd012a2a6c00580fd006e2fea07ec00b06720bcc07e8bcf0016219c5e880950bde0fe408582f3067200dc07740fd979a07944e640ef87ce122c5df802d036502565e480ef012a029207ac59109d903b62bb85f708ee25a2052c00b179e2efc0e48ba8812b03bc5e78bcb177e002c19c8037026a02c40b386390c6603b45e6867b0c36064407e83df012a116c05240ed80162f3c5e589ed0c660bcc077808706722efc058803702ce03fc42c81c901da305c1fc800302621e9454681631066064c30b860b03ea00c407a8133026e15a40a840ed80162f3c5e582f305c603bc5df803703922f046a1857903562e641fc85a901da0e0c1bb81a881df2f2c0058bcf039203bc5e781c50282162c0ef40ef979a03bc48f88e8838b05040adc00b11d105065e5800b179e03fc05780370066305c4ef89dd02b61f340a0858d038905065e5800b179e05040e7415b977e05045e78bcb1782002c01b815a808b14f41748539008a06d20efcbcb00162f3c0e7c1c901de15b20a0c0331796002c5e780ff015e00dc17981cf0282163460b89df13ba1f340e241cf979e002c5e586330c720b8c19c80370392080c0e7858317320fe45df80b10b52291c1f3814b107e08043658a0901be1a943058c9f0529073e00582f317960b8c5e7820301de)) (q (ReplayFast.packedGroup 6 0x9145df833b0a2e035c09f80d50c96160209fcbc100422c2c5e489451a32291c5e28bc3048a1a843a383c3177e0cec1f389791f26392c20b892f1526402446388bf153e05543c78f551c6e07b471f8e751bfa37a448d86370fd600347ae815b03aa0b344858bed01a216c457f840502c22c7c40e813f1fce057457141619eaa075471b82cd03da242c73a8bed01a238fc6fe8de912362f0c5e086370fd600347ae80211c96105c804815b0b622bfc2028fe91f2604fa0aec19303cd056e3e88b4e827f2ec47aa8c610eda0fec510886f0e9e286c0f24021979e008402c40f3928e2a02010c02101e621844318bc30f0503ce5e78bc501e6058409b80f3179225143298f930026075471b82cd03da242c73a8bed1e2e3c0c3ca8f550b622bfc2028e3f1bfa2f0c5e08de90c6e246c80487eb001a3d740ae40f3804203cc5a38b9881e72f140798149027e2f22079cbc5004209345e5813510ce03ca09acbc5061616da079cd6103aa38dc16681ed121639d45f68f171e061e547aa85b115fe10145e28021049a38fc6fe8bc3178237a431b891b0fd600347ae8bc91f2625145df8d792012057453080f30676056c17e852f037a2c7c49282030f8a18b44d2852b08f21db47aa81d51c6e0b340f6890b1cea2fb40688e3f1bfa37a448d8bc3178218dc3f5800d1eba0fec51085b115fe101409a8bc482bb3c2c7eb8f6905960b244378f710eaa288c50d802480432f3c02c8bcf179600840ae8161178a2f0c32488b3178205e446489470bfa15e42778bc9128a291c0c641619eaa075471b82cd03da242c2a08bed01a216c457f84051fae38fc6fe8bc317923e4c5df8c1703d23da45e7886f0ea2004c0a4880f0eaa18dc4f88a230e16402401281311436287c7b884ef1eba37a4006891b0fd505765e78bc302ba251c0b08bcb178205e401080370bfa15e42778bc90c92251452388c9031b03a423f8131037e045c01385d482c32f2c010815d006e2f0c0d1415d979e2f140108bcb02922f24433813e82932f2c2fe8bc10af205e427781bb06160b5c05e81eb004e192c38482510d46169c4fd81e0827f3d540ea8e37059a07b44858e7517da03442d88aff080a2f147eb8e3f1bfa2f0c31b90091f260f9c5df8a6101ae3da44378751101e1d5c511802514363dc47ae800d0fd6246c6f484ef03763472012cfd717963f6c0928ac5126e03bc0a4841080432f3c02c8bcf17962f0c010857902f213bc09f8137128e2f241f38945148e122c5df816901d2126c50e8131037e11ec08b810103d60094605871c827f2f3c01084ef179605e42bc8bc3014e251c5e483e7128a291c5df816901d2287424d813108f606fc3278117020219740f5833f004a052a09bcbc51856339a053c5fd178a091416b81968043105c5e78f550b923c5c78181d51c6e0b3408581ed12161cc43a484051c7e37f45e18bc11bd218dc48d8c05190a03440ae8fe7014e04dc4599009177e3424058864900262f2c2fe8fd7048a0bb417180211f260f9c0a8883f193504de0098f5501a2105c7eb8bcb178a39d412286330c722b3c7c98bbf001a0cec7ae90090a2e0584183813e814f05747f384171c6e2f0c5e08bcf01e622cc6848f690c9221bc7aa81d5059a07b44858dfd1bd2246c71f8bc3178218dc6028c8501a2203c2e48f171e06042c3988749080a1d4480488b31fae2f2c4338bc91f260f9c5df89cd13de04dc245833b107e029c64d413f816214ec2418b37005a04fc64d40f397863f9c7818f17082e075471b82cd03da242c6fe8de9123638fc5e08637180a32143ca8f550b92042c3988749080a3f5c5e58bc51cea2b3c0068f0b1eba06347b482cb059221bc4338f710eae344c598875f01e63f6c097877105f61db2079cac501e62d340778ca6831b2f141228bcd163e2f043508925177e0cec2978bc9128a291c62f8a610e661f1444f818d0e32256c3ff415d97862f040ae88b30c9209145e08bc30c36083419f8bbf196e02c4105420d91662f244a2870484172f245238bf100d505765e587d11e063c5c20b81d51c6e0b340f6890b1bfa37a448d8e3f17862f0431b8c05190a1e545e78f550b92042c3988749080a3f5c5e28e75159e00347858f5d041618ec5e48f93128a194c7b482cb059221bc7b887571446402450d8af71fb603f40928ac502b9082e7aa8dfd1bd2246c71b81ed1c7e2f0c5e08637180a105c73a8acf001a3d745e781d5059a242c64285c91e2e3c0c08587310e9210147818f0b001a2f145e587d11e2e1e547eb82cf1ed20b2c164886f10ce3dc43ab8d1315ee402407e8b4d01de24dc8008a6f1fb63e4c50d4203964a2c7c5e5849f17821a845be8bc9128a291c62f8a610e66227c41088150f9219fc35e82b908020e4a0adcf55001a3d740688bc520123e4c0ad413597961f447eb8a2310de0bac3a78a1b0eaa04d20adcfe917961f447eb886f05d6056a100c86f02b507b60ea83e483cb288c0efc6e503b304b467e814083873d5457f81c2839f199448541c5822e15ac63541c384fa10140a841c1828605420d9cfed0267104480181328307087c1a0828082a33da4437874d02a1051e7818f69001a3c2c0c183e905921d440a341a981fa05720d0cb31200224dc3a78a1b0eaa3f6c0968fed0a5906660ec8adf085906565d7854a83233ff47ea882e8307) (ReplayFast.packedGroup 6 0x17240938f171e06075471b8043059a37a42a5890b0e621d247aa84051c7e2f045e7803b177e0d046bc8f931fce3f5c5e590091a2e26d443380b101a2048c0a88e751ff23fec01b810107ce22cc2a1883f13de128c04841239fae172478b8f031ac2075471b8043059a242c39887491eaa10147b4886f0e9a1d547f38bcd17da0344407815114463fe47fd802515ea2bcc614852b02460032093cbcb00762f3c02bccb500ad03860708bc4824738dc6f480750655032671b8d790191038618581b88193061c3a940b7871606d205ac90f168a049a030c0b50569010e166810a80772f3c01d8169179500ee5e5803b0086127c5e740438076010c00c8bc31a122f3c5e28bbf18920fe4030886310c22802030cbbf18920fe45e587670b12186c5e28061010a2f040bc85790322325432e817517ae26ea01dc03b179d02d646488b303e1029e3af8ac5035100ee66b8d79012e35840ea8e37059a07b448580431ce62fb42d88bc31c7e00ec0428bc11bfa37ac48d80db0d92004c7c984171eaa1014725813f1e1a02dc8048fe71fae3da4437874d0eaa203c5118b310ebe2f340218e731796006471b8dfd178635840a880fd1ff23fec208854315e6151457a80ef046e14ac0d3893703c605bc5624097979202565238774810b2f1404240438076010c5e887da80872f3c5e58019008612ac02b4043807630ac5e5801900862f245e580191786015c0988c5f0ca901e61b980790b41015e5df833b0da2015c04a4043978205242bc8bc106162f2c0bc85fd0d460dec42981e1012e257c172828b016a20f201dc03b17962f3c02180e0812b0844378404380762efc19d8019179e010c1228bc9179617f436880af0162121c108891d05fa29ac06b8a1f1192192c0b88c8d148e1a844f7873b00a2027c14784a305420e2c0da8421185d010e5e580af014d00ee5e5803b09422f0c00c8bcf00762f145e48bcb093e155c0218bc9148e2f2c24f8589177e270c2fc856e80872f0402189c3177d00ee5e7803b102e2f2a01dcbcf179600ec25387b680772f145e1803b010b1f5c042893f0f05024608d86cb019101465df8051028a0c6a01dcd791ac2075471b82cd03da242c7398bed0b6238fc6fe8bc3178237ac48d80db0d92335c7aa84051f2604fc78680b72012048c5e78bc5179a2f2404884ad1796274c04a840f0075048e7b4886f0ea2203c0c68f71182a3d72048cbc517923e4c0ea8e37059a242c7398bed0b621b242028dfd1bd6246c5e78bc109de2f2c7f380191fae2f0c2ab8f03148e3c2c0a18445201229340df8123012204fc23d8c15119228747ae88610796080422986910d2a297c2ef41e197962f040bc8a2481372f2c2538bc10136142c037857902f217a412981bb06162892022c6a10fb2011202bca1f00ad06f650f802c83472f141e58422832f30bc1c584c6832313ec281868c831b3f5c5e58fe714462cc4372875f01fa2d340778937158a3f6c4378a1a80330064026416997a2184c12585e907ea340a0a0c4171909036e6bc87eb01b617ca00cc01919ad04761d48bc4814f2f2c5e28bc1029213bc05340458faa032a00ccbcf00b200645e7402197e2338c3664019808a2f240108f551e2e38dc0f68e3f03aa0b34485810b1bfa2f0c78185c9148e25140f487310e9240247b4840510de1d346878bc11bd6246c00c8e7317da03444078bbf1af2392c09f89cd1ca61db41958771001a3d746498f71023a21bc7b48bf10c36112c3089009128a38dc6718d6704520bec3b68f9302810476372812f179a3f9c67e84930ebe4004096801304960e9c0c8871680332f0c01080451792291c4a28d0f1782251c00c8bc3004201145e48a47128a343c5e081e917e2251c1f380e9091604c45df89cd0c360b046ae833b02c100665e68361079627341608bbf048a2f345e0830b17e2251c67180e902d21efc2fd801904f21b2c444811c82c3287c0354141901e288c372877105563dc450d8fdd024a04b43e884931faa3fa46758366827f105c7258e371ac20bec63088290c06147467d4045979e011402c4133978a0c2c09941378ef2045a099c245067612dc50f8516825b04b40a040db86561fac4668074808b2f3c5df8bc5082e2f244a280451faa3d540ea8e37059a07b44858e7517da03442d88aff080a008471f80db06023e4c3298f6910de1d4440787571446402409f8a1b1ee23d740068acf0ba5036e5e284171792251452380451faa3d540ea8e37059a07b44858e7517da03442d88aff080a008471f8dfd17862f046f486370d421e3c48d87eb001a3d7472582fb0eda0fec5108f931446402409b88bf118e0f9c53084651ed20b2c205886f0ee2036c3ab8af705563f6c315812520063ff409980130e2d04fe7ed8125026504de5e086a11616251452383c30f5a1072099c13309262bdc0a04133979a3fa4175875f1fda03f40994045979e17f45e2813f02f20c2c16b857903762f2409b846f048a331415d8c6306f62efc19d8a6b0a2e18cc31c80d7182e192c02284f4826f2f244a28a47178a04fc185802117862c2c3508c5f146e1e3c0aa8d19152611ec04f815d026e194c60b8553177e0fe4385873b07ce338c09888bf14ce25f44bc8a1f1aba0f820aecbc5048a06ec1858a6b177d04fe5e086a100422c2c5e18bc9148e1d1c1e188c9178a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c3688082818b2f245238005178a001c5e88bbf0676121c0588bcf037615e436880c301aa035c50f80b50c96060403c8bd117e60a62061cbbf178a2f3c05fc1bb075101e6523869500f20a5405b8051023602fc0cf83cf07b21a1205ac0d501ae12ba041c4131785009651186e503ca124c012407f9eaa21b45e68fe90fa20542002c00717a22f2c5b18bc9148e00144e9807f150e01e43bb8ab30742199c50584ca80ff001c5e4800517962f1403f8bcb010607dc5e7815c80ff2f444e98b6314aa01e42e0885d10be2acc22980c5140e2502002cbcb010607dc0038bd11792291c0028a7f179e2f344a28bbf17e2338c6ae8132800b001c5e88bcb01062f245238fd51cea2f146b081d51f262efc6bc833b016225143cb80b51c960f9c14c844513e6299c52d80bb179a3f9c00284932012030c47a85291bd601fc2a5852b0d2e1a4c0258bed0e82070a061cbcd163e00145238bcb16c61c2c55987a90f7e1aa4548876305661bb44468881118a22f205dc945148e338c5f880b10676186c12d8d5d196e058205acbc5000e2f445e48bcb128a1ba45df8a47061e2f341b083e717e2260405d80b516fd02ee5df830f179a121c058833b17a22d8c55981190d521a0c098898d04f20e440de40a3948e25b420c86a50d2a0df438580a30262045c3218b328173038c34140839792001c041808597a207a2041cbc9000e2f445e580bb179a020c7c985c91cea3c0c0ea8bc31bfe0654326810b1242073c5f686b51e2e1e54693894509263f9c7ea89f31eaa0344804815081072f240038bd1179602ec5e68a7f16c6020c0038bd101762f345e28bcb178602145e48a7f06720c6405c86c70d962f3c5df82650326121c0588bcd148e2fc41f3888904f20ff2041cbc11182291c5e58bc10f622c2c4938cc9010502ee5e28bcb178602145e48a470672251405d861b178a2f0c19c8bcb010a2f3c45286c3177e359409940bb9782230435087b116161fec5e788a504461072042c1cb035a021205acc8b0d2a25b2003c007009a2f245238945177e1c5437480b5000211145e18bcf128e2b4c338886703260e1c5e540b5809a2f3c05d804d0f322f043508007118202d45e48945148e2c2c4dd8b3d0166107205dcbcb06e902d65e78bc9128a183c4dd83f9067902ce5e083ab074a2c6c5858102815b06b40c1404597821a8406580450871029e6b081ed0ef62f4c2f9408591d62f02003c007179e004c02c407382b63f52038c1011bd5001e0038bcf096609da003cbcf000e0162024c83913c9001e01380a700e22f3c02481bb03622f0c0428bcd14fe2f2452384450afe274c00385af1296132c4f08b1d162e1ef452c864916aa01ca024cbcf00e2025c3db80b3015a02d402440ad80e22f3c04b80b30109012630983f51792291c2228bbf01620d1c05683e70532350424589df168e1bec3c9811b13b20124499854703dd02d63098bc9179a291c5df80b1068e35a4156820903f60f9c14c834d091602ea042cd6103aa38dc0218f031ce6248416681ed12162fb435a8dfd178602146f5891b1c7e2f3c1d38fd510de3da48048027179a124c7f38f9300e235e406d8f0b0d820fa409f8c1503fa0b2451181a11ee23d7466b8f5481671edc5544007979a2df45e48a4713a6278453f8b5316aa132c52c8a630c92001c0398c0f1606171458b811f00f6188c3b440a78f3201c65e7805900e2004c5e74071804e2f04585807101232f043508bc9148e10d44598945006a1ba43e64071979e2efc3db84c1097e2f14108891d178a287c3b9403b867209144da402780762efc075802680c30034614403597821a8401a4027804e2f2c0b48bce804f40240488cd71eaa39cc6b081d51c6e0b345e48a47088a25144dd89df00e209344ec8deb0a96242c5f6802701a2010c78189210d6a101471f8bcb01b200ec41b8d091af22efc7c98fe71fae018416f8a151802326c125815080c33f5c4378f690e9a1d547f3880f14462cc45e58e370fd600346148fdb0496029a013c071049a2f2c06c8179179202445e2894513762f3c2fe84eb1a7200ec07883e709160fe46848bbf00b6164c030821f0436164c1268bc5177e11ac4818cc1004e0aa440187b880e3024473981d51c6e0b3401d8bc9128a2efc66b83e7148e11144dd83f913be34245e580d902f234e40388deb12162fb44378bcf1ed23d540218f0312423e4c7f385c91fae402405a8bcb1792024406c8d390076251407889bb13be291c22283e709162efc4c980b3178a27f44ec40b3868e02ca05acf170e9210143a6875501a2203c5118b311c960e9c06480a7001a039a038cbcb0bfa2f145238347020222cc3e680710346197c4da80b1018502ce5df805b179605e42fe80b5177e016c4da89a3016e02ca06ccbc9128a02445e289bb13be291c22281d51c6e010c7818e7312420f9c6848cd71f263f9c5e68fd7059a2f046f488b30f9a27648048cc903462d1c4fe8e4b12161a3c4c980c917da213c0e14091848a02445e58d39179e0c2c5e58227013e17f40bc89fb094a2f245238bbf00760d040d682d7128a048c5e581790bfa13ac04f8a470d42040407080d7143e1cec32580d90ff2149a091c0bd11b61bfc0a4811b04420eec1bd86390c661a8c2748ce307c6192c1b18c9f15b604a2048cbc9080609145e48a470eea) (ReplayFast.packedGroup 6 0x17400e8bcd00062c7c08887a10505012e0058027000e2f44002802910b22b540578bca801700a40028bc9000e2f445df800b10b22b5452384450d522aec0c98945128e25ca005cf031ac2075471b8043059a242c39884171c963e4c5df8029000a2f240038bd1148e002c5df8029000e2f440028bc900a2012c028800717a22f24523806193a6132c506803317d1012e187805680173c5c00c85c9128a07a466b80f3068e1d246878f69201235e47aa8511080a37ac43787f3136a14843a68bcd1fce012c03a86030926345c62780d1001a203c0054057979a25141f380f3163e26044c587bf0bca083c2e84051800a2f240038bd1148e1114014886310c21c9a024cf5f1ed2050c40780488053001c5e8800517922f0c014802702c500a65e181d51bfe065400280071792291c0288061000238dc71f8bd114fe015c4378f691eaa124c7c9864d02163c0c72581cf0e622efc3f98fe7082e394c68b86b5080a1d34035883700e22f0c0358bbf068e00140038bc9148e014403080b1046a1fcc0ff8487005101c6068880f201205440f28fd5185200341958c4f1ce62ec4185891b00e2089a014ca4707ce2fc44c8802880d700140038bd117822c2c048406197a2274c4f085dc80af2f444e389e108810126649877107f61b94024405197862f342d2401d803a04aa017cb5b160e071a010cfdb024a04b4675849301fa3fa40d94005800e00bc7b48005004e00845e08e751e06075471b804312420b346f4890b17da1ad47c980511e2e00642e48cb30f2a349c7aa8bbf10de03443a6880f14461b9472587f3019201845e68fe7092640240ec4051800a009c0108bc117922c2c4a28d1913020f9a024c12f03b101165858901125900ce6518666805f2f244a2800717a2291c38a40219cea3c0c0ea80051c6e010c49082cd004e2f140038bd106162f245238bcf03763e4c0108f17003217244a28749177e025c60b80e10682271c06a80d719c63d54202802f0926242c3f980b117da3f9c068900902a23f540bc85fd126208bc1158627129a128a017c00500420064012cbbf01d62f32010c00717a22f2404a8bc5179e06ec5e48a47000a0c2c5df8487023a0cec058802102f21b442fe80b504562ca40cb805080430084017800717a200145df80271792402420b8e751c6e07b471f8e4b1ca62b3c0ea82cd12162fb47818f0b0d82010c49086b507d200947f384931f263f5466b8f55038100be0038bd1177e2f245e680259386305a010cf93178a2f3c5e480051cea3c0c6b081d51c6e010c49082cd004e001c5e8900900422f347f38493177e121c1a0805b1c96242c01d841717da1ad460b8cd71af202dc7aa811500ae10140198fd502a238fc3dd814280432f3c2c98bc503762f240038bd1177e121c070805b01aa035c51887cb0c86251460b8cd507f2028c4d685948017288c61481de800b2f245238945000e2f4438a8bc9000e2f4401080251782001462f88330ca9001603c8f170b9239d47818d6103aa00946f4854b0c9a042c49087491792291c5e088c10d42001c5e88021179e066c5df80b1178a0cec6bc8945000a2f0c6ff81c912363e4c0528b3b17da1e546938ce30fea249c66486a717e23d544a68a6701a209e4804800b005e2f0c058861b19b203942c58c47015500be7f381511fae1e5c0598330804b2f145df8bc9128a291c002800717a234e45e781bb004a1ab401780d501ae192c03e8007179201e45e28bbf10de3da478b85c91cea3c0c0ea804903da193408589210e9225145e889f31eaa10143a68a47088a1ba47c98dfd004a35e4002815b008a392c05d81cf201237ac7f38bed12360344053880f1ca6105c03581e480fb05e418584ef0bfa287c351813106f61c2c34a8c5f052a214c50980a880d72b3c0304049978a2efc5e78005005e035406b864b0356287c277800717922f145df833b179e291c4a28ce317a20094017800501ae035432581ab143e02c431384450dd206ec69c80451a4a02f40fd88e4808b1e5c46086a119920cc43838048805f2efc5e280be804b2f145e781bb00422efc058833b1af22f2403c89450b923c5c7b48a47000a39d40038bd11e0635840ea8bc31bfe20dc0ca8f930c9a042c490874910de00bc7f38ce313e63d54202874d0186035406b864b0356287c313804505de40245e98b3b17da034440780251852041400640459b162854600810f052d00be5e181bb01620cec30d8165015a073451d80e5127235942b5811b038a287c0454021977e02c45e2833b1af22f2403c8945148e001473a8007179a186c041802117822f3c24f8f93005e37f466c858b1582338c5f8892700c6253403e402f9e2e17247818d6103aa1ce4326810b12421d245e08a4711821a8451a8c5f20122f345e7849f03ee3f5c31b8de90fa23fa448d80a516762fb43ca8d27028e01fc1948045142a3004435802e80432f3430d8bbf01622f1419d8bc9128a291c0028165179e127c6718bf10042357422c845514ba287c319851700d60c240c4852502d9020e5e6861b177e02c45e28005178633645e7878101ca013c2514079800e00145e480c517a22f043b38bbf0162121c5e2833b148e23043508a3501062f3c419845319921cec04f86d1088a1684383811907f209d45d681210c7e047c378864b123a2fd40b580788107)) (q (ReplayFast.packedGroup 6 0xb0c1968ab90c720c12032c065179d01a64e98bd080cb00041228e131c2208b41198339177e2024491808101ea01a45ed405d8902121201cc4d30ad600e2026c001005b00840f9817b005a2f3c5df8759178601f43eb88b3165e0862016cbcf177e2cbc5e04017834a0d7c1b88bda801f105c7258e370b2e0b344858070800b093c5df833b013e2f4453f8bbf067603dc067804d012a18e43198bc9012202641278131061a01940498095009a00845df80f700ca2f4453f833b019e18e45e4809101320c344d881d1049e005c007813110c6136403480b10e26084c55d82bb012e0014447824f061a31e433c817b0525001632d83f9005a29243538ce3099e300c02e80f913562f044718004805b093c5df833b0e2602640e8802d04f61a7c2aa8695172605f402e85c2812701a4389821315762ae449586830b6a21ec0ac8b5b16aa31e433c802d129e05ec5e08a490d4e0a4c4538464805b2efc19d80cf00420c34049842b087a00b204bcbd114fe1c2c16e866b0cb62414403406597a229fc5df833b1792008404c824f02620c340c9818b00ca063c5e1822f0a6a2c7c2ec82a1053e025c43188931056017435b84cf1275025e5df80cf17a2093c098855b0142277c385844f09b22e4c6718734809b2f2404c8bd1049e04c41868bbf01ee0cec44b809f012e062c0328bc30a6a1f94026409f979a063c0f34097912e2f4453f824f0262084c55d868310f619e43ef8bc0812b0744552409199a22f42033c06702be08ba045c06702be0a2a039c07300010226464830d1075021e1be88d680e3061c07d403f807e00f4365807081070084127866c8073094401c407f827211d4086407b8c660c9203cc24f18e1014671b8597059a07e44858dfd17862f046f4863718da0142023cbcf008d01066fe8041178501de4a28a3d0bb5011e02c8021178a05fc02340698162059a026c70b0ab501065e08de904fd00de31280788043008402682ce80432f240398bc3010e01ec0108bcb00fa00dc03f8bcf10b201dc4a28b1f139a2efc19d8083062234e40dd8041026220cc54687bf02221f8c0bd846f11aa1f0432586730ad613c42f881f506b601a436587fd01821224045404180e62f0c03d807d00422f2c03f8bcf10ce02bc04181bb1a7200dc04480910fca18a40208d1e812300845e5807f17921952045c05d105902265e48bc3139a2c7c4a288590fae066c50b85e113e2234c385855b0e9603345ac87a30fa62f744328831160a2c64561899481072f244a28bc1106603ca03fcbd110ce2f3a010c07b179201cc5e1802117a229fc03e83d5144e1c2c4a3407d979e03dc5df4021979e00845978bbe80430fd403d8bcf0c76097c30984fd10ce01cc5e18bc10f622c2c334804d106601f4010886912a62594074407d979e18ec5df830d0d1101ee5df80b1019e0cec5e6861b0416091465b40799ed221bc65c4075813221cc2fa819880e72efc5e7817f01ed01c66b2811680d721bc7b48177001a288c37288431ee2286c67e875f006a104407783ed081a20bc0398fd680c30b4407f405b8cca03fa02bc04b0cc90126024823c80a328440a0404b83f2165c10b40499e1a1b02021d00901d900d680480fc806710143a840299a4e1d32013c8c9061a1ac2010c389011100767088e130476221a00ccbd116aa2ddc32d400b83123252002cbc104220c2c09b4003928a04ea000c00b17a22f2409e800100062f44002824515a5000600280031786000400e400d9ed221bc4074005800a2f44005c24b0005001666b8033179200144a280210016291c001824d004e2efc671886f1ed23d542e48f171e0635840ea8e3700860b346878deb0a96242c3988749080a1d3471f8019178220dc804894717e2392c0758d17048a092c618841701620d1c7298bcd1fce39cc5678493163e35e400680290092187c371876d055e0bec0c28209022a0b7a019c021000a00646ff8bbf201200cc41b8035179a3f9c0028bc9004e0d84249800b10de3da47aa85c91e2e3c0c0ea8e3700860b3400c819512161cc43a484050e9a38fc010802f128a291c001824d1c96345c122824b082e394c7398acf001a01243b682fb123637ac35088b316161e3c17c89d902aa27bc08489df103a001a01ac0050032031a019c00500322f240138945148e2f0435088b31616011409d8035083a041c3e6810313be28e44be897901d61742002cbc90042009c0028bbf0016000c187824d00ad00a65e68a7f0d06001c03d870a8043000c00ec245178900165e78bc3177e016c2438027000a24345e489c7148e000c1268593003a06c42fc802916460c0c5e6886b072e29c200ec005004e1f0a002cbcf001621bc7b48f551e06075471b8043059a2f0c6ff819512161cc400e8e7317da1ad4202874d004e38fc001824d0b26275c0108bc11bd620dc48d86f91e16050c4078f93000a00a612b82590b8e172c28440219792000c126801d148e009c02289d913be251409d8981147100761228002800b402451186e5106e0bec12482470e5e190c6148021000a3f542df8fe680172f245238027000609341258bd100c1001e5e880331141000e0018bce800b288c0f286e502b63f5401040038016009c0038bd1000a2f240148bbf1796216456a8037148e0cec025894503d20f9c4a380e90916052c05880bb1806) (ReplayFast.packedGroup 6 0x2f2c040800100e638dc0ea82cd1216251420b8e4b177e35e465480eb179a01747aa80d1190a003c2c28deb057e2ce46ff8a4718be01c403a408181363e4c0068081177e03ac01a409b8002392c0398e37082e044c78181d5059a242c39885c90e923c5c6544081928a0174040404f80022efc027880d07cd025e02c8724808f0164023401780b2005a035c05900d500be02c802f17a1001e02c800680eb016403a408580b20212038c05900e101be02c806e80db0164036409580b21772014c059005100c602c803080cb0164032406380b2018a02ec05900b9015602c805480a70164029409380b20cda048c0590fe1006602c8018809b0164026406980b201a2020c059008100fe02c803e811f0164377403d80b200f200ec059003902360eb8058810738dc725841700f501665e7805880272e8c6758385002500560a18014808705e418f8bb3116d00d67ea8a230eae3f9c5e68bcb1faa124c02140339ed209f40068033006902067aa886f002901fe725875280f716145678c4f1ce600145d840358eaa00d2021c75b008500d63ad8034808713dc00940358a26004a00bc099002e2f42009c013008600d203cc6130b7a2f4203bc077179100a6014840e8027004c208402180420002009c0ef0026037a021c013008501d60748bd080b3004c02c40718a9e2f42037c36117a101b63748bd0806300c45e84065843a2f42031c57317a101764f98bd080ab27dc5e84053927e2f42026c9dd17a1011e3298bd08083277c5e8403f90c62f4201eca7f17a100a65468bd0803b21845e84013979e2efc0008bc9128a2f2432980b10c26004c5e183470496259c5ea848b099e013c02a836b1779004e0148bcd0ae22f24016824b003a2f1401e8a7f0026000430989cd007e277c5a387e90c9219745df85ed0132023c19f83270dd635a40bd812114f900fe0148bcd003a2f142b88001002600fc1e58121177e1b4c375403f803a000432482990e6d00f63098bcb094e004c1fa83ea803b004c5df8001011a2ea448381d307fe06bc00e40399bd2061c71b8dfd18da28446278e4b008100b602380008053092c259801304ed00760268bca80330f2c5e84017863e05cc1ab87111769002e30d800a8023172478b8f031ed21e54014886e8013091415b400580022f3c0108065178618dc002809b009900165e88cd1000209140168021001201945e186371782384c70888451096098c5e5800517a22f244e98018800b2f3c5e48065178618dc5e0823b1c26384412080110bea005c002861915bd001600b861f002214040328bc30c6e2f040dd8cf5078a1b2c0168bd1001200841318bcb14fe001404c830b085a0df400e815315d202e463282290d76143427f850510d605ec34f88d50072081448b401d800a026467a83c50d96005c00885f500ca2f0c31b8bc100f608dc03686190b362efc241801c802f00442808065178618dc5e08cf5078a1b2c0168bd1001200841318bcb14fe001404c830b007e01945e18637178201ec002823b1c263844120805300ca2f0c31b8bc1002217d403d8cf5078a1b2c0048005013208ec7098e11048220a4555841f007a122c02e8945163e26840a78229002d014e03a863900ca2f0c31b8bc103762a9201fc22f02f600fc2fa8065178618dc5e081bb0476384c708824115be18e4552403f885a0df435d8ae9046e005e0368358802301945e18637178201ec67a83c50d9600b40028099004200241858e131c220904041829108560a342d68475149205ec0ee80110c722ae2008c065178618dc5e081bb1c26384442282411096005c03d81bb0042098c5e58bd10616048400880d30b760444222870b079601ba00bc03f00ca2f0c31b8bc100f606ec5e8830b1c26384412081110532277c3d386a7091600f400b8305101100fe5d28205040e159a01ec45100c608a2016c02100ca2f0c31b8bc104a6098c5e5802c800b0fd41f9803d00ca2f0c31b8bcf000a00fa01ec4d30ad6384c70880651786212c12088450c6e2f04185800907f22f3c0dd807b007e01bc04c824500a600f45e48a4917e100f65e48bd1004200f40868a4713c204d437b863900e217d45908bbe80e333d41e286cb0132384c708824105221094468822904d60a7455c829b06aa1122037cbd114fe091404c80210ab61c444508b5b05222dec248815700e1014e70880651786384c42588450c6e2f3c01f83f900332f442dc8b5b14fe00645e4867d0f8d00fe04c802117820c2c5e584ef0bfa01e416b8d4a801334240008bcf001209141fb8065178618dc5e08021179a2efc067807b0376026418583c5058612dc30d8ba9007e18e403f801c801334240008bcf00ca2f0c0378bcd001218dc5e0807b19ea0f143658099085617d4114842d05fe2efc67a83c50d962b7430a8053003900260328bc3000218dc5e080211c2200240ed8436801301945e18bcd179e18dc5e084b700ca2f0c31b8bc1179a0004684806f179e026467a83c50d9610ac2fa807b0616002426983951835002667a83c50d96043404e814d0d9a00741b78009041501be5e78001179a01945e180dd07f201bc5e68065178600047098e1104820242037c0810c6e2f0423b8cf5078a1b2c11d8e131c22090456f80750bea1824317806f04520a8c5df409188ea11dc55c80818b0e18540ce8bbe80e3))) (q (q (ReplayFast.packedGroup 4 0x44003890b1c96187c16a801f00360cbc7ea8017007a2f347f48bbf1af22adc2cb804b048a16147398c85159e1a4c7c986c917c602147aa830f0065005e000808901321c4400b8b4100322f02004c00100360084186824500ce0022008c01d007e015401f801d08a6011c0148fe9179a3d540078dfd0056023471b82d11216105c7258d790096161464284b91e061ad45df8f93003a00fc00a8bcb17860c3c78b80110b921e5403588510106246c6f580450e4d00a60078bc3002a2f2c01f801d00de1c9a00ac015004b023c5f0401580023c0c437800f1786009431b8dfd1af2012c02d8057177e17f47aa8bcf0b9225144f8802d010a291c671890b17e2105c1eb8731007201443648661002a00a40078bc301623f9c7f4861b130e143c64a82ad06762272014cf9300ea01ac0298851015e3c5a012c001178217f401683d68033093412282f8801f003c0148bcb004a02540db8063003100a60008bbf001e03ac5e68945012e018c4df8765005229240438064801f00040398e37001e02642fe80431bd22cac166890b1f26013c20b8e4b1e0617244a2809b0a9616146428bbf19523c5c00889bb000201cc20b8e37013217f40218de916560b344858e4b0b0a32143ca80eb1fce023c0188f55094601ac1518851023601fc01d8e72801f) (ReplayFast.packedGroup 3 0x12e43648f931eaa00547b4886f0c0e17247818fd50eaa2f2c0a1800d006a288c18780131e2e00da004cc850b0a07b2003c02d000e023c034886f001e3d547b48dfd1c6e0b441e28023002a273400b833f0012242c5df8d791ce607b4005859717da1a4c03f8bcd0d92181c00c80151796003c5e1807113e2024200ccdeb1f2631b401a82fb0092003200bc001000e003c5e189cd057a026402680410fd2004400a8bcb004e197412280671682140403c82b0800f000400a8bcb0022001c30f800f1786026400b833f19062efc0138019007a02c4388808b0559006600b8bbf00162f3200bc00f1bfa38dc16880151796)) (q (ReplayFast.packedGroup 2 0xe0048bbf000200b472584171c6e00440078dfd178602144e681d500ee002c002833b019e2ce403d891b1bd617844a28007002a2f2c00189bb07ce00bc3c8806d135225e44be83f9091620fc0498a8500b20f845e8400b9ce607b403f4009804a00b47258bbf010a003c6fe8e3705a2242c20b80610012) (ReplayFast.packedGroup 0 0x65e4800100fa000c0078bc3128d))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 47, ReplayFast.get4 done.1 0] = [0x40004000000a0000040000064000000000000000490100000a0000000000000, 0x40004000000a00000400000640000000000000004a0100000a0000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40004000000a0000040000064000000000000000490100000a0000000000000, 0x40004000000a00000400000640000000000000004a0100000a0000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 47
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000000a0000040000064000000000000000490100000a0000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40004000000a0000040000064000000000000000490100000a0000000000000 (by simp)
  refine peel_all [53, 55, 76, 84, 87, 90, 154, 157, 158, 182, 205, 207, 234, 250] 0x40004000000a0000040000064000000000000000490100000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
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
    exact (j8.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000000a00000400000640000000000000004a0100000a0000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40004000000a00000400000640000000000000004a0100000a0000000000000 (by simp)
  refine peel_all [53, 55, 76, 85, 87, 90, 154, 157, 158, 182, 205, 207, 234, 250] 0x40004000000a00000400000640000000000000004a0100000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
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
    exact (j8.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
