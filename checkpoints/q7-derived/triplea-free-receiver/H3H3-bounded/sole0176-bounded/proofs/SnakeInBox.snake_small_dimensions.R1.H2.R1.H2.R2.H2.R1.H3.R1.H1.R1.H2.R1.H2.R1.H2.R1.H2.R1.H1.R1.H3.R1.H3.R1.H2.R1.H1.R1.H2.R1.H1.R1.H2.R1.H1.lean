import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x157ea8290)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf61742d853) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1c437867) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x17627c4d81b) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1857032aa)) (leaf 0x2023045c8a1)) (.fork (leaf 0x1c61ac31823) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c236464899)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15a2ac5182b) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x16f6d729e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe1842f81f) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1101e9)) (.fork (leaf 0x13222443885) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235469895)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12b64f278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13225c43817) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe3846f89f)) (.fork (leaf 0x102a03) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 54 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14c8e8)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfa1842e84d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c718a7)) (.fork (leaf 0x18a29444885) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc36869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c23045089f) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x2bb)) (leaf 0x19a32462885)) (.fork (leaf 0xee19c31827) (leaf 0x11c808))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3283505a09c12a24842014) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f636c6989b)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x17a6ed2a4)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xc21742c851) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d42a835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19616c2580b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b43584d) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1422644b819) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c23746c8d1)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 74 [73, 78, 66, 90, 106, 10] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea394718a5)) (.fork (leaf 0x11621441803) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1c43782f) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x14227c4d88f) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x18c711620)) (leaf 0x400608be1702c050040)) (.fork (leaf 0xca18c22825) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1131ef)) (.fork (leaf 0x13225449885) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21d434859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1622b45588d) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x173ee05be)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xc217c2e859) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1e43a855) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b452885) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1b232462849)) (.fork (leaf 0xf61bc35863) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x116a2b)) (.fork (leaf 0xfa1d43685d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x9211404805)) (.fork (leaf 0x1762dc59893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(prev h 62 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 55 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1696cb29a)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfa1742681d) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3105209411822042882) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e234464851)) (.fork (leaf 0xe21b434851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1121a1) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0xe21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746685d)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x64048)) (.fork (leaf 0x17e2bc5588f) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1548f8)) (leaf 0x1822fc588a1)) (.fork (leaf 0x380400610bc17028020) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e23c4580f) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19a32c4584b)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0xc958b240))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1b22844c819) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x1560bc15823) (leaf 0x1c236450861)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xc216424819) (leaf 0x420740c815)) (.fork (leaf 0x17e2dc59897) (leaf 0x153ea053e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 85] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x15b6af55c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2981b) (leaf 0x16a2cc1a833))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x12621c42883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1c43784f) (leaf 0xced96242))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x188f0a612)) (leaf 0x1822c450841)) (.fork (leaf 0xda19431845) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1f236464899)) (.fork (leaf 0xf21dc3a859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1d62b45588b) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1508f0)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19226444885) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce32463847)) (.fork (leaf 0xde1b435863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e25c49887) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1fa1f43d875) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1201c02803)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 48 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(prev h 61 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x14d86a)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23c4748e7)) (.fork (leaf 0x3105209411021441004) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2384688cd)) (.fork (leaf 0x1e21c437869) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1121fb)) (.fork (leaf 0x1c230450891) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19231442845)) (.fork (leaf 0xe21a433829) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3e47a875)) (.fork (leaf 0x10f195) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1f43d85b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x17d6f32a6)) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1c21842c821) (leaf 0x119882))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b446885) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b899)) (.fork (leaf 0x108175) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x16e29c51827) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1c43684d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b22844c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237468861)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15e23c1780f)) (.fork (leaf 0x16a2944a835) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 58 5 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1616bb296)) (leaf 0x1822e45a899)) (.fork (leaf 0xba16c2681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1d239c718c7)) (.fork (leaf 0x3043085109211421841802) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0x10416f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x2b3)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c31827) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1aa2644a885) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be36c698cb)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e4788c1)) (.fork (leaf 0x1da2b45588d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1776e72a2)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c21842f859) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19623c45883) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x12589a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a29442825) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf61ac3182b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10d1f7)) (.fork (leaf 0x1b22644b895) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6e861)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(start h 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x16c6d129c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be1842f85b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23a464869)) (.fork (leaf 0x14e23c43883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1e21c436831) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c629451883) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1131c5)) (.fork (leaf 0xf21c434829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x7c078)) (.fork (leaf 0x1822c456891) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x181efc5f6)) (leaf 0x1822fc50841)) (.fork (leaf 0x1c61ac32863) (leaf 0x11a804))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1622844888f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1762bc568ab) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1c43786b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23a46c879)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xf216424819) (leaf 0x14226410819)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 53 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 59 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x15a6ad558)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2984b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d638c51863)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18210418821) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x17626c4581b) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1887092ac)) (leaf 0x2023045c841)) (.fork (leaf 0xd219431825) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1a626c4b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f23846c859)) (.fork (leaf 0x106a0b) (leaf 0x12789e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1706d929e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1161e9)) (.fork (leaf 0x19226444887) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023f47687d)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be5049e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1ae32463847)) (.fork (leaf 0x1d21e434829) (leaf 0xc057923a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2644b817) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x104a07) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16e2d459893) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 48 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 61 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x1656c3298)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ba1842e84d) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3105209411822042804) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1a233464891)) (.fork (leaf 0xe21bc36831) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422805) (leaf 0x10ea1b)) (.fork (leaf 0x1c230450899) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2bf)) (leaf 0x1aa32462885)) (.fork (leaf 0xf21c434867) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3846e8db)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe218428849) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13e6754e8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x153876)) (leaf 0x1171bf)) (.fork (leaf 0xc216428821) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1942a835) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x10f1a5) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1c436865) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1422644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c23746c861)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12c828))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x12223c0880f)) (.fork (leaf 0x1ea2e45a835) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14b866)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xfa1842e85b) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12621441803) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1fc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1be27c4d88f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x158900)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xde1a433863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc768d1)) (.fork (leaf 0x16a25449885) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1f21e43a859) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f4708c1)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1766e52a2)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xc217c2c851) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1d638c658ab)) (.fork (leaf 0x19623c4688b) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d432855) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2b452825) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3182b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x3a05406805)) (.fork (leaf 0x16e2cc51893) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 56 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x14e8ec)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfe1842f85b) (leaf 0x1fe3bc3f86f))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23a472869)) (.fork (leaf 0x18e23c44887) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1151d1)) (.fork (leaf 0xe21b428831) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62ac528a3) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xd219424829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d45a875)) (.fork (leaf 0x16e2644b893) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1151dd)) (.fork (leaf 0xfe1ec3585b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x73)) (.fork (leaf 0x17e2bc5388f) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1816fb5f4)) (leaf 0x1822fc58841)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1422444788d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21dc2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x34c3985b0ae15029c51026) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1ba3346588d)) (.fork (leaf 0x10716d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1c234450861)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2cc53897) (leaf 0x1546a1540)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [55, 63, 119, 127] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(prev h 59 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 115, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x14a8e4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xb614c2581b) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d2394718a5)) (.fork (leaf 0x12622c42883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1fc3886f) (leaf 0x122814))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x11419b) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1578fe)) (leaf 0x20230450841)) (.fork (leaf 0xea19431845) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b23244c859)) (.fork (leaf 0xf21dc34859) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1d62b45582b) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1736df2a0)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1be1fc2f857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19222442809) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x15a29451825) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1d2324638c5)) (.fork (leaf 0xda1ac3184b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x10a20c02803)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1686c929a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xba1542681d) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2384688c9)) (.fork (leaf 0x1e21c437851) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa33462885)) (.fork (leaf 0xd219c24829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x114195) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x43)) (.fork (leaf 0x1622bc5588f) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e6f52a6)) (leaf 0x2023045f8b9)) (.fork (leaf 0x380400610b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b47286d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1e43b857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ce2dc53887) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b63346584b)) (.fork (leaf 0x1da1c43684d) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c2364688a1)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x3a06c0a813)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1626bd296)) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742a84d) (leaf 0xc216428849))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x12a23442883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x108a0f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x2b7)) (leaf 0x1aa334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c6989b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x42004)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1528f4)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c21842f851) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19626c4788b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ca2d452825) (leaf 0x12f6574ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1141f7)) (.fork (leaf 0x1422644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c68861)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1322240c809)) (.fork (leaf 0x16a2cc52835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(start h 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x14f86e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be1842f857) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x14e25c47887) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b634c49853)) (.fork (leaf 0x1e21c434851) (leaf 0x124818))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a424829) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16e2644b887) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1822c456831) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1558fa)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1c61ac33863) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a625c4a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1762b4558a3) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x1f23645c879)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d639471863)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x820f41081d)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x157ea854e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2981b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ce38c51863)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17626c4981b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x15687c)) (leaf 0x1822e450841)) (.fork (leaf 0xea1a432863) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23846c899)) (.fork (leaf 0x105177) (leaf 0x12781e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1762b45588b) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x16fed829e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1131e9)) (.fork (leaf 0x19222443885) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19216424809) (leaf 0x2023f47a87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ae32463887)) (.fork (leaf 0xf21a424829) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x10317b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xea15429845) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16e2d4598a3) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 47 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x164ec2298)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xc21742681d) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x18a2944a885) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc36851) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1822844c891) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2bd)) (leaf 0x19a32462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11c888))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x54028)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x17aeee2a4)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1c21842e859) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x15a23445885) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1f43a835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x10e1a5) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0xfa1b43584d) (leaf 0xc6585308))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b22e44c897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d459835) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(start h 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(inc h 57 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 76 [75, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x15eeb6294)) (leaf 0x1822e45b899)) (.fork (leaf 0xc21742d84d) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14624c42883) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1de37c6788f)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1be2844f88f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x158880)) (leaf 0x400608be1782c050040)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x114a27)) (.fork (leaf 0x16a2644a893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1f21e43a869) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f4788c1)) (.fork (leaf 0x1da2c4568ab) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x151872)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xc217c2e851) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13623c4688b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3184b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1422644b895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11221404805)) (.fork (leaf 0x1762dc59833) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14e86c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xc217c2d84f) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12e23c44887) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1e21c436869) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023f47d87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19a31442845)) (.fork (leaf 0xf21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225c49887) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x6604c)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1816fb2a8)) (leaf 0x2023045f8b1)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b46686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba334658c5)) (.fork (leaf 0x10616d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f23d45c879)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x20238468861)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1322540c815)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x14a864)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf616c2984b) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d2394718c5)) (.fork (leaf 0x14621c42883) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1c43782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x10d19b) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x15787e)) (leaf 0x20230458841)) (.fork (leaf 0xda19431825) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1a626c49883) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f236464859)) (.fork (leaf 0x1f21e43b875) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc708c1)) (.fork (leaf 0x15a2ac4582b) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x172ede2a0)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x202384608a1))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13222442809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea35469895)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d47687d)) (.fork (leaf 0x15a29451885) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x19231c43847)) (.fork (leaf 0xf61b435863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e25c49817) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2a04c02803)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 49 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x14d8ea)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc28831) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1181fb)) (.fork (leaf 0x1c230450821) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a433829) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x111195) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfe1f43d83b) (leaf 0x129822))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x60040)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17def42a6)) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1c218428821) (leaf 0xb0559232))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2344280d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1e43b867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16e2bc53827) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1d636c668cb)) (.fork (leaf 0x1da1f43886d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1422644a819) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1c237450861)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215424819) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ea2d452835) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 58 6 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x161ebc296)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d183) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x10616f) (leaf 0xd259d244))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2b5)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xee1bc33863) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23bc68871)) (.fork (leaf 0x13225442815) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1622b45288d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x152874)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc217c28821) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15626c4788b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c69897)) (.fork (leaf 0x1ea1e43a835) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ca2d452885) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xd618c2582b) (leaf 0xc458123c))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x112a23)) (.fork (leaf 0x13225c4a819) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c688a1)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb21240c809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 0 1 0 (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(start h 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x16ced229c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1842f857) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x18e23c43883) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ae34c49853)) (.fork (leaf 0xe21a428831) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1c62ac538a3) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e438869) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1161f5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb215429845) (leaf 0x7f07e)) (.fork (leaf 0x1e2304588ad) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15587a)) (leaf 0x1822e4588a1)) (.fork (leaf 0x1c619431823) (leaf 0x11a884))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc7586f)) (.fork (leaf 0x340580a012223044010) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235464899)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21bc3584f) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a45c879)) (.fork (leaf 0x3605009912c25044018) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ce39471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 53 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x15aeae55a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf617c2d853) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3a4728e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1de1c437867) (leaf 0xce595242))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x188f0a2ac)) (leaf 0x202304588a1)) (.fork (leaf 0xea1b432863) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23644c859)) (.fork (leaf 0x108177) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1762b45582b) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1706d95b0)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13224444885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023f46e87d)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce32463887)) (.fork (leaf 0x1d21a424829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2644b817) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16e2d459833) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 48 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 54 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x165ec4298)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfa1842e81d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3105209411821441004) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc34851) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x110a1f)) (.fork (leaf 0x1822844c821) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x63e)) (leaf 0x1ca32462885)) (.fork (leaf 0xe21a433849) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x10e195) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1f43d86b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214424811) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ee764ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1538f6)) (leaf 0x118a2f)) (.fork (leaf 0x1c21842c851) (leaf 0x119802))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a24446885) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23846c8d7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e29c51887) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1722844c895) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c2374688a1)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ea2d452895) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(finish h)⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x14b8e6)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d81d) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16210418829) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14621441803) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1a233c668c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18ff182b0)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xee1a433863) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16a2644a885) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1f21e434859) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x2023e4788e1)) (.fork (leaf 0x1da2b4558a5) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x176ee62a2)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xc217c2c821) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c45883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d432835) (leaf 0x12581a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ca2b452885) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf61ac3184b) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1722644b895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x9a11406805)) (.fork (leaf 0x1762cc51893) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 63 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x16bed029c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x13225444885))) (.fork (.fork (leaf 0x101133) (leaf 0x1f23c4748c9)) (.fork (leaf 0x12e23c43883) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae35469853)) (.fork (leaf 0x1e21c436851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c62cc528a3) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x10e1c5)) (.fork (leaf 0xf21c434849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x13225c49817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1181dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf3)) (.fork (leaf 0x1822c4578ad) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x181efc2a8)) (leaf 0x2023045f8a1)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3345686d)) (.fork (leaf 0x14224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0x1ee1e43b837) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x10d1a7) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3446688d)) (.fork (leaf 0x10a16d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x20238450861)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x13225c0c817)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(inc h 53 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x15deb4294)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf616c2981b) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14622c42883) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1c43784f) (leaf 0x122894))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x11519b) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x18c7112ae)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xea19431825) (leaf 0x11b886))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x1a62cc49883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f23644c859)) (.fork (leaf 0x1f21e43b859) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1622b4558a5) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x173ee02a0)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x10aa13) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19226448889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a29451885) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d2364648c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e25c43817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1151df)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x12b826))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x5209404805)) (.fork (leaf 0x1762dc598a3) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 62 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x168eca29a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23c4748e5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c234464851)) (.fork (leaf 0x1e21c437831) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1101a1) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1ca33462885)) (.fork (leaf 0xf21c434865) (leaf 0xbc571238))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x117195) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x154878)) (leaf 0x1822fc5c841)) (.fork (leaf 0x380400610bc16028020) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x11318d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1e43b837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e29c43827) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d474879)) (.fork (leaf 0x14226444819) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c236468861)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1a624c29813)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x14c868)) (leaf 0x1f23045c899)) (.fork (leaf 0xc21742a81d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de39c718c7)) (.fork (leaf 0x14a25442883) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2384688cf)) (.fork (leaf 0x10c16f) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1822844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x2b9)) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31827) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f636c698cb)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x4c018)) (.fork (leaf 0x1da2c45688d) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x179eec2a4)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c21842f821) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1962ac4788b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d432835) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1c43686b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1b22844c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c50861)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xd212414809)) (.fork (leaf 0x1ea2d459895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(start h 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 57 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x14f8ee)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe1842f84f) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x10e1e9)) (.fork (leaf 0x18e25c47887) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e21c428831) (leaf 0x124898))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c629c51883) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19e32463847)) (.fork (leaf 0x1d21c434849) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ae2644b887) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xb215429815) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1e22c456831) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x184f022aa)) (leaf 0x1822e458841)) (.fork (leaf 0x1c619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a626c4a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1c43786b) (leaf 0x121892))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ca38c51863)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc21741081d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1576a754c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 60 6 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a0f6c13d03db07c466a413d827a07b60cd8cc0827b07b409ec1e7027b076c09eccab027b32b409ecca1027b328c09ecc93027b31fc09ecc79027b2f4c63d400f801e04f60f8813d83ea04f6009813d83e604f60f7813d9ade04f6051813d9a9e04f66b6813d9aae04f666a813d99ce04f667b813d9a0e04f668e813d9a6e04f668b813d9a3204f6686813d9a0a04f667a813d99ca04f6669813d999604f609e8ba08147004c051c1ed0147066c051c1f1014707d4051c1ef014707cc051c0210147028c0fbc0f703ef346c0fbccab03ef34d40fbccc103ef35440fbccd503ef34c40fbcce703ef345c0fbccf71a0d004e00981f783e63422009c01303ef07bc67c401383ea004e0098ce883eb07c40fac1f519b107c60f881f78336330a0f8c1ed03e307c465841ed83ce07b60f68c9483cf32340f3c199191d03de69f80f781ee34f2007c00f03cf07cc0f3c1ef03cf004c0f3c1f503cf066c0f3c1f103cf354c0f3cd5503cf34f40f3cd3f03cf00840f3cd3503cf028c0f3cd1b03cf34240f3ccf903cf33a40f3ccd903cf330c0f3ccaf01ef328407bcbdd1945028e69f80a39a7a028e68680a397e6343a010cd3f004334f4010cd2300432fdc692400f8042003e0fa800f8026003e0f9800f83de003e0cd800f83da003e69c800f9a76003e691800f9a4a003e051800f9986003e66c800f99d2003e67c800f9a12003e68d800f9a3a003e686800f9a1e003e683800f99ee003e673800f99aa003e660800f801e03de64a80f7995603de65080f7994603de07b81e78daa2e7a007cc8d001f003c64740a383e2028e0f680a3995e028e65880a39946028e64a80a38146323a010c1e7004307cc010c1ef0043004c010c1f50043066c010c1f1004307b4010c1db0043347c010cd2100433434010cd09004333e4010cce90043335c010ccd90043332c010ccc3004332bc010ccb100433284010cc97004300840fbcc7918fd07d60cd81f583ea33120cdccb90337066c65d41e783e6079e0f38d0a83e733f40f9c00319fd079e0f781e783ce33ea0f7cced03df068467741e78026079e0f38cea802707e4009c1f50027336c009ccdd0027332c009ccc5002732e4009c0131975079e0f381ef83f2337a0f3c1ef03cf079c66441ef83e607be0f78cb683e707dc0f9c1f3193d07de0fd81f783ee322a0fdd0a503f7428c63b41f983ce07e60fa8cc683cf07bc0f3c1e7196907be0f981ef83de32720f9c1f703e707cc64441f7a14607de8508c7483eb079c0fac1f11965079e0f781e783ce326a0f7c1f303df07bc64341f3a14207ce84f8c7283e3079c0f8c1ed1931079e0f781e783ce32120f7d09f03df427463841ed83ce07b60ed8c8283cf42740f3d09b18dd076e84d81dba13231b20ecd05903b32ed4829400b80163c1a0ebc00b1e0907560058f0283a7002c78041d19dfe002e5d68efa80130024005cc330015073e00481cf9862002a003c009000f30bc0054005800a001e6158006839b00140e6cc29000d072600281c9984e001a0dfc009037f300c0054003800a000e5f7800680030004001cbeb000506c600081b197d2000a0d6c001035b2f9c00141a1800206865f28002833700040cdcbe100050666000819997b2000a0cbcbb7032f2ebc5e34195976a06565d68bc483272ebc0c9cbb7178506465d68191976a2f020c7ca5500150636529800a831729440054189949e002a0c3ca4d001505f6525800a82f729240054171944e002a0b7ca23001505b6510800a82d7287c0054169943a002a0b3ca1b0015059650c800a82c728540054161941a002a0afc00b02bf2804004415d801605764fe800882b7267c0034159933a001a0abc999000d051e4cb8006828b264c00341439322001a0a0c961000d04fe4af80068277256c003413592b2001a099c957000d04be4a98006825b2544003412b929e001a094c945000d049e49f80068247001c091c93b0009046e489800282272434001410f9216000a084c7b30005041e3d88002820b1ebc00141018e86002a07fc739001503f639a800a81f31c5400140f38e22000a078c68f000d03be346800681d71a2c00340e78d12001a072c687000d038e342800681bf1a0c00340db8d02001a06bc67f000d034e33e800681a319e400140c78cee000a05dc65f000502d632d80028167196400140af8cae000a056c63f000502ae31e8002815318ec00140a78c72000a052c6370005028e31980028143134c004409f89a2002204ec4cb001102662648008812f12840044095893e0022049c49d0011024624d8008811f1254004408d89160022045c4890011021e2438008810b121400440838012020e240800a80e70024039c47b001501c6004807188f2002a037c40f000901b6204800480d7101c0024069880a0012033c3ff000901961e8800480c70f3c00240618796001202cc3c90009013e1e38004809b0efc002404b87720012021c00500870ec40034041800a01061d78006807f0e3c000403d871a000201dc389000100e61c38000806f082c000403384060002018c18f001100be0c58008805b059c000402b82ca0002014c1610001009e0af8000804b055c000401f8156001200ec0a90009006e05380048033028c0024017811e000200ac0710001004e034800080230194000400f80860002006c0410001) (ReplayFast.packedGroup 6 0xe2e5eb8380871321245d44387974e0e1e404838798862002102c205070f109c0a7438592460e165158aa08707070c1c1c1b503290dfe5d5837f840a0dfe0bb837f912a0dfe40c8b9e86fb239c1bec8ef177d0de64258ba880bf1bcc02fc05f06f319445d84377884e0d4a14bcb11052f2dec14b41c1975607060bf81c1858a0c1a0ddc1bb038307045de4375909222521b9cb9d06e718bc1b9cc390c4d0db62bb836d95a62e9a1b5c37717650da640c8369973e0fd21b2c3791765054e0a98ba086c71bf45cf436192562eca1afc21517450d7610a8ba286b71eec5d2432397660c8e191837686b301fc1acc07d06b30cac5d9435797760d5e5c3835795820d5e4288b7486a705245d0435181820d460588190869f042c5cf434b97760d2e588834b90920d2e5c08b74868b0d145d8434994fa0d2653c8196851b0a345d34347950a0d1e5448196868729c43d0433f97560cfe5cd833d8f76223a0f2c75503c90cee3de81e39746078e25c81e2866f1edc19bc7b9177d0cce450862486630e6c2a0432f8f0a20f2196c1e317450cae5d2832b94ce0cae3dd87a086432e94190ca5d06431e143d14085974602160f18085810a0c86254819486370c6c7df431d86363f02187c30f20390c6e7db831b839a3ee2187d015061f073c80b430b974a0c2e272830b89d60c2e0ca830b8f460c2e0e782bd8f0a0af2168c2d11fad0c261688fd885ff21245dd42fd954e0bf6554825c85e3001c24942ef80de0642176c849112d0bae41d8ba885270a4c5d342e9974a0ba63d082e98f520ba60bd82bc85cf154c12e41e59746079625c81e485cb07945d142e38f7a0802170c54b05c330142a242df8e060b7e383819285bb0fac16ec3df03210b6e421889685af0f9c16bc3dd03210b563d28ba485a72694169c9ab03250b467e782d1800a3f420c2cbab030b061418342cf935a0b365388b4e85872e8c161c19f058706d410042c1954a0b064d7894c82832eec0a0cb7502832dcc0a0c1090283046c5df413b828204ee09d82bf96e62eea15ec77d032d0aee4c182b993120ae64c782b997620ade1d2846c856b01e415ac075177900be5d1802f83c200be0f1802f805e0ad604a8194856725e4159c96b03250ac623782b188da0ac603282b180ce0642152c4b705490abe53982af89da2eca0c0c18117410ab653e82ad95120ab625c82ab8a920aae6128542855304ec0c942a79376064a152c3a50a850a8e05f8ba0854318b45ce429f817e097214ec4b917450a6e2138ba085331d4c14cc749032d0a5e5538b56852b2e7c14ac051052b031408542918aa60a462ad8b56851f108c238428b963e2eea144c75517490a1e5d4828796320a1e383883a850b2614142c983050b25fc142c10b050b016c5d8428387ca0a0e1ed819080bf2e7c02fc05300bf017c141cb9d05071a5c379428197560a06102888e830705fc0c1c18304fb223c5d5427986962ec2138d097214d00060008f9084bf00047c7425980023e32051c0a31c7d095e0518e3c84ab028c71d4251814638e2127c0a31c6d09260518e34801f003c6e640f581ea36da123c0f51b69091607a8db2848703d46d8424181ea36ba0d6c1ad1b1d08f60d68d8c847706b46c54237835a362211ac1ad1b0d004e0098d7e83db07b46b3413d827a34ba119c13d1a5903360668d128463033468841f383e6340a117c1f31a0107be0f78cf2845b07bc67841398272338a09bc13719a108ae09b8cce8337066c65f4229833632f20f3c1e71925089e0f38c9083b7076c640421f83b631fa10bd09918d5083e5db8ab6841b2ed42df420b976a1602104cbad0665081e5d6832e840b1c9c102c179173d080e44b8baa806b00d45ce420183d62e8a0ffc0c303ff03240ffc6f303ff19245ce41fd975607f6162830c83f711b40fdc04f08e107e65888b5283ef13fc0fbc507032907c605f826280033e14000c0011f0d028e71880a3836238ca009c1ed002735ac009c013014507b609e81ed83e207b2009c1f10027004c69b413d819a04f609e8d1483e304f40f8c1f11a31033668680cd9a1e030e5d080c3819a030e06181f7973a07de34d8b9e83db34cc0f6cd4b03db35340f6c0211a5904f609e81ed83e6341209ec13d03db07bc67a413d827204f60f68ce4827304dc09cc13d19a504de6658137999a01fe5d0807f80fe04de5ce81378cd62e92007c0f5001f003c6dc40f59b5603d60df8dac801f003c07ac01301eb07c407acda701eb364c07acd9501eb07d407ac13701eb353c07acd3501eb34dc07acd2301eb349407acd1701eb343407acd0f01eb03d409cc6d3173d04de0d68137801e04de09e813783da04de0f7813783e204de0f981379b4e04de0fa81379b5204de6c781379ae204de6bf81379ad204de09c813799a604de6728137826e07de67a81f79a0a34620facd9503eb364c0facd3d03eb2fe469f4137827a04de0f6813783de04de0f981379b2604de6b481379ad604de6ab81379a9604de6998137827204de669813799ca04de67a81379a0a04de68a81379a1a04de09b8ba08273355c09ccd930273332c09cc1391741003e0d6800f801e36420d6cd83035b06b46c2400f801e07d66b88d808147028c6a7401383e2004e0098d1c83e307c40fac1f31a0d07c60f881f583de33da0f8c1ed03e307d4673400f827a)) (q (ReplayFast.packedGroup 6 0x1c9c1bb4205840a2e8202fc05f173d0216042820083ff02fc0ff442189d21082285ca6517490b061ba8baa83930724160437f82fe0dfa16dc2db1755066606186a4820b12ec51e408180fe0202053c105014d01160cc80448a1322545d545018f4e2e9227cc7a3174913de3d28ba489eb224c5d544ed90722ea226ecb6f177507a60f48ba283c307845d144db90062e9a26cc83d1751135e4058ba689ab20245d3420b86da082a269c1cd12c5134646d8bb0899f24145d944cd91c22ec2265c007142506863138b9c822304445cf409b8342026a183c30717550c361868baa89931ea45d244c78c5e2e72262c62b173905360a68ba0821b04345cf4115822a2e7a260c6f3173d12fe37d8b9e829f053c5d0415182a22e821bdc37b17650f160e483c487030e045d9414b82962e82256c6f9173d129e46f8bb0894b23645d844a391ba2ec2250c8d71761127e112849f8fa62e9a210c4210bb912761ce854080bb017424ec64b173d0426084849d94fe2efa24dc8ff17650a2e1458ba881c30354070c0e1032112660e4894c87172ea41c5cb11177501a6033806980d20e2a24bca8d092f2a2c5df42119746084625c81e0836306c410844958842124e1ce846c89230b845d141ad835a329a220c4411c89123e2208e46891b1104724448b9d3a3a8a244ce9d1d49121e7638eca890b3b1c766443f887e3b6a241c43f1db912062208e4a88ff1104726447d9d3a3a9a23dce9d1d5111e674e8eaa88ef3b1c76744759d8e3b42235cec71da5118e21f8ede88bf10fc770443b88763eca22ec43b1f6910de21b8fe288b710dc7f24435886a404a219c433204d10be217903088b311047274457887e3b8a215c42b2101004e0098dc8884b1094831441d883a41b2007c00f1bc511563dd84558f7a1502229c19d08a706940ca445180b6114602e88d683d72e8c0f5cb9f03d704540f5c27303d504be0288b9c82572eec095c12b025f04bc5b940bd817a0d3a1fbc98d07ef0fdc5cf444f974a113e0cd844f8f4a113e07e8188874f2e841d3c07f074f19a41d3444d83462e72225cba308970784225c1a5005d11260e78196888f298c5d942b782fe0ada0c4c189032d037e06f82ea888b038c222c0e705d5110e0ba810b817e042a1c9c2e7072700c4131435580fe066a1a6c0b9032108ce3148b9c843f0b6410fc861174d07d6261859883cf26b40f3cb7f16a5076e1a681db86aa2ef20cdc7a1174904de5d281378efa1e9a07dcb9f01f72ec407dc64901f7237c07dc6f701f7229407dc0e3032503de5d080f7872603de0a780f582620642010c0211a8d003e007801381ea004e07b8013827a004e066801383e6004e0f780138272004e09b80138336004e0d68013994e004e65180139746004e00980fb973a03ee02a8ca0802703dc009c13d00270334009c1f3002707bc009c139002704dc009c19b002706b4009cca70027328c009c01301f72e7c07dc64b1941004e07b8013827a004e066801383e6004e0f780138272004e09b80138336004e0d68013994e004e6508013802603ee6d180fb9b2603ee11980fb81f6348a07bc0f703b707b40edc01303b7368c0edc1f51a8d03de00980f79b4a03de11e80f79ae235f2010c0f7004300840edc2331a9103de07b81db835a076e65381db8336076e09b81db8272076e0f781db83e6076e06681db804234a20d6c1e7035b076c0d6c217035b31a40d6cc67035b087c0d6cc79035b2f3463d4013835a004e6b8801288832e8c220ce410883086c721443f975210fe5dd843f9dae10fe42f8ed488773eac21dc1c91f5910de5d084379fba10de2148fda886b402c21ac007201910ce81084338976407a217d029085f0024815442ba0f610ae83e842b96362ea2212d05b084b156c82e441da0ca1076833836d86da2eea20ac427082b10a45a941498d22064a053c0af014f029c5df404d974201360a6804d829201365f6804d88da0136238804d83f60136026841580da0642208c0471779103e0d18ba2881b071c206c1bd1779102e784840b91463c2a204cf2308133c94204c8cb081322fc5df440789620e0a202c05103c1100e1c1832c8803201c5d343ff97520ffe38183ff8f960baa1fecbb307fb22841fec66912090fae0c883eb80c616921f4cba107d301fc1f4c66907d30d4c1f4c0bd17390f565d483d590860f521f1cbab07c708540db43e1800a064a1efc5a107810f6646183d991760cda1ebc12507af04c414143d58f820baa1e9c3f50b350f4655a83d18ba62d5a1e3c01f03210ed637b8b9e873f2e7c1cfc0bf078d072e5ce81cb8c5e072e37b81cb81ca0ed20dbc307175506ce0db81b383662ef20dcc1b90397072c0ca4361873e0d821e7c5530b310f365ea814c87972ecc1e5c9030797316448043c9882e0f2620f8190878f016c1a743c38c4a2e721e0cbbb07830db41de43bf833604da1decb7517750eee1f7846c858322b416043b99e120ee64598f0a876722845ce43af87660eba1dbc6b5076b1b0c0c943b187622e921d9cbb3076730f448443b18f0a2ea21d7c90317650eb65b88bba874f0d4c1d3c0c917390b7e5d082df83920b7e02682df85be053a1d1c70303250e4e5d0839381720e4e092814e871f1bd45cf408f8a8a023e2a0808f813e023e0478194871b156c1c6c55316a90e2e5d9838b86f6) (q (ReplayFast.packedGroup 6 0xa4c00bc325002f0ca400bc06f002f00a400bcbb3002f02dc00bc01700470e5c011c3a90047008c121c283048704840c840179742005e014801788da005e2388017809a005e2a080178a96005e1418017802e090e01f8022824311cc090c0630b4502de53880b7974202de03780b7805202de3a880b7973a02de14480b7954e02de5c880b796b602de4d780b7934e02de5d480b7848602de1cb80b7875202de01180b7832202de5dd80b7839a02de42480b787fe064a011cba300472e84011c0b700470484011c12500470d4c011c3d50047008c17acba705eb06ec17242438a82090e22a824386be090a14cc47305333074238424384862eea149cba10527109c149c72705270f34102424390920bd208ccba302330a2408cc72502332e8408cc4270233311408cc72702330efc08cc14f02330d4c08cc06f023300a408cc24302332e9408cc75102332e7408cc079023312e408cc29302330a6408cc397023304640f4429997460a6625c8299884e0a66145829988da0a661eb829987aa0a665d38299824e0a6626f8299813e1532149c7bb05270d7c149c30f05272eec149cb890405090e39282438e4e090e5d08243884e090e1df8243829e090e03782438052090e1a982439746090e14482438972090e1498243872e090e1d48243974a090e3a88243973a090e121829983d20466145811985ee046608c831a84871d44121cb9d04871c94121c39d04872ecc121c72704872e84121c42704870ea4121c3970487053c121c06f048700a4121c35304870044121c07f0487086c121c21304872ef4121cba90487011c121c45d04870a64121c1e50233004408cc28b023306ec08cc30f02332e9c08cc2ff177500a601481198232090a17fcba905ff0f5417fc7c105ff1dc417fcacf05ff047c17fc1bb070d0bde00882f7837a0bde1c182f7823e0bde1ea8ba685eb2e1c101429397460a4e25c829380de0a4e1448293884e0a4e145829388da0a4e238829385060a4e1eb829380520a4e00f829380320a4e1ea829397520a4e5d38293881a0a4e093829387060a4e1af829384260a4e14982f585fe0bd610682f585ea0bde0f682f6881b137c206c09f0a9506ce0d9840d881a06520e3c2ed175106f603c81bd836606f60ca81bd838e06f60de82b488bb297422ec78505a910963c28196883b270c0c943bf974a0efe3a883bf973a0efe0648ba0863b01ac0c84127824e2e8a18dc00906370a645d2430f97760c3e4248ba886130e7402642b9908a2ea20a2c3a50775049e1c181e880bb126c02ec4cf00bb049c02ec1450325015602a805d80ba2e72052c0a50769032e05b80cb81960642121c28308e508de5d1823780b602ce25e81e0815302a4059c0b3066d08c67878f2e83a308c40e842299cde1092113c2271cad07ce6f58e0483df37046ea413d83de07ca09cc139027b107409ec3bf027b08a409ec31d027b0c6c09ec30f027b0c2409ec13d048506b64c182b8827b04f411b40cd835a0332010c1ad004110ae0d6842a827306b409c441d835a10721dfc1ad077d08a60d68228863b06b418e431b835a0c6a187c1ad061d0c260d68308848706b41214237835a08da09ec1ad0279116e4e889ce88b327443874457964e1d9219ccb270d510bee17d8338888316142c143358b0a0cd20f6c5c50b85008601081ec885700846b040cd819a357209ec0cd0279095e215908683b341140ec425584ae40ea128c25504a100067b68000886b3cec7a9400b80163c7a127c435049d08f67338e7e8147385c051400f801e37ea0f6c1ed047903360668d42887f422c847421798f2085a168cc7905a109461288ff4887709447f740cd819a34a2010c0cd004110ae83b842a83b3413c0ec4257a002095a12acfa104a900067c1800084bf3dfc12f42599ef6096221bcf7904b1002e77c800a83af3bcc0eb41d59dde07520e9ceed03a5074677481d0849f3b0c12742499d7e0922120cebb048108d675b823484633acc11844359d3611e2219ce9708f510be749847c884b3a3c2444139891604e67458139827239b220ece71027304e472a43bf82723962051ce2d014508be714822e845b3894116422b9c4208aa114c3bf0451089e70e8228827304e411343bf9c3e04e609c8e02863b381c09cc1391bd10c6e6f681398272374a187cdd7027304e46df43098272370a123cda1048d09166ce824484870c2412141f39b32090a09cc13903e50c2609c8d9a847b35f411e423b9af208ea11bc309046d07be6ba8236827307bc09c43099aee07be0f78d5a827b07bc6af4021827a00820f7cd4103df07bc69341ad835a0efa138d09304e1085e633821685a331a410b41d9883a07660ec842484af10bc12bc43304af0c3c12bd0090869095612a845a84a3094421b425584aa0c22128c25105a1095612a8fcc84a309447e5425584aa0c72128c251063509567d4845c84a33e9c21d424f88d6115a124c47508bd090623b8462846b12142414231890e10fa051c0a308b108be12b847e845b0954240422b84a21232114c24f091d089e22082279c3609220f9cd97048104e66b98234819b04e406641ef83de08c209cc13903e507be113822e827304e40f74227845a089e67082278456089e6528228842f089c10bc21718f90fce1f983f787ee2ec20e5c1cb173d0c2e26f830a86ef) (ReplayFast.packedGroup 6 0x2a4056c0ad01fb154c07ec14501fb2ec407ecba301fb12e407ec1a701fb044c07ec0af01fb0f3c07ec25d01fb099407ec31b01fb0bbc07ec3f301fb2ea407ec0c301fb032407ec3ab01fb0e7407ec07f01fb127c07ecb9d01fb2ecc07ecbbb01fb192407ec21b01fb228407ec38901fb058407ec4a701fb0a8407ec16501fb03fc07ec19701fb041407eca4101fb115c07ec32f0ec102b605480ad8e4a02b600b80ad974202b621380ad8e4602b662280ad8e4e02b638f80ad851602b615d80ad8aa602b60a280ad976202b65d180ad834e02b612e80ad84ca02b614980ad975202b606180ad819202b605f80ad875602b61ce80ad893e02b65ce80ad976602b632480ad914202b610d80ad876a02b625380ad815a03f65d280fd8e9603f607e82b989b20ae60f682b985720cee52e833b86fa0ff2102c3ab040b0e74102429386360a4e05c825c840b086c5d940fd81fa08163c281ec815302a4102cba3040b1c94102c727040b2e84102c427040b0514102cbb1040b005c102c553040b12e4102c113040b02bc102c3cf040b0c6c102c2ef040b0a0c102c39d040b01fc102c06f040b2ecc102c20505270a4c19dcb9d06771924199c8a101750bbe5d082ef884e0bbe39382ef86ee0bbe0a682ef81720bbe06782ee81531c94054c01701532e84054c42701531c9c054c2bb0153154c054c14501532ec4054c0a9066713a4199c4eb06672e94199cbb306670e9c199c11306670c6c199c3ab06672ea4199c321066713e4199c77d066707b4199c33b04372ec410dc6490437228425040a98e4a02a639380a9974202a621380a9828a02a600b80a98aa602a615d80a9974602a625c80a9822602a618d80a9875602a61ce80a9976602a619980a9843602a62a480a9813e02a622580a980aa02a6054833b973a0cee064833b881e0972054cbb301532ec4054c8a1015302a4253433397420cce2138333974a0cce5388329874e066a18dc46d063711c418dc06b050507b651681ec841b088413341ed9466065a089cba1022702e4089c14f0227007c13140bb818602ee06483c281531924054cbb301532284054c71f01532e94054ca7101530ff4054c6690153126c054c4f90153044c054c9a7015302ec054c0a903db0f640f6c1490c6105ee080819682931a640a44121819e0faa057c3db0241005e2e6801680772aac01dca330077227c2654033922e2efa00bc033002f0d6c00bc553002f311400bcba1002f1c9400bc427002f005c01dc03300771c9c01dc14500772ec401dcba500772e8c01dc7bd007712e401dc49d0077150401dc3ab007705ec01dcb9d00770a4c01dc3a90077152401dc03b015f2ecc057c871015f221c057c28b015f07b4057c0af041b2a9c106cab1041b0f3c106c3d7041b0bac106cba9041b1f24106cbbb041b0d1c1ef41ed94e207b65d081ed80de07b601481ed974607b625c81ed8f7a07b606181ed8d3a07b634981ed86a607b600881ed83da0836106831b87ae0c6e1ea831b974e0c6e0dd831b86760c6e5e781e8841b11cc106c5a3041b0db4106cbbb041b046415f41ed80de07b601481ed954e07b65ad81ed934e07b60c981ed83da0836239820d8b1e08361eb820d850608361ea820d803e083600c820d974e08360dd828c83db2eec0f6cabf03db272415f417b976605ee34b817b8c9205ee450817b8cd205ee2a9817b878605ee538817b893605ee5a680af8fde02be06480af834602be60482688067005c019cba1006700cc057c0af02f72e740bdc35902f703241bb40af974a02be01980af8e4a02be00b80af974202be21380af8e4e02be0d080af976602be53280af833602be03f80af873a0132019c72500671c9c019cba10067109c019c71f00673114019c7230067005c019c033015f2e74057cba5015f0324057c353015f01fc057c07d015f066c057ca71176502967f380a582323fa2019cba500672e84019c42700670514019cbb100670a74019c28b00671a5c019c64900670c3c019cbb300670e74019c49500671274019cbbb00671244019c47100670134019c40d00670fcc019c3f5006700cc052c03f014b01ac052c07f014b01f4052c0a5015f1324057c19b015f0dcc057c101015f02bc0bdc17b03db29ac0f6c19703db125c0f6c1cf03db145c0f6c51903db07b4106430f8cd20d0a121c24317390bfe0cb82ff8f920bfe3be84d8814b029426342f7934e0bd65388b5a85132ec4121c64906650686334832a8233272420e40b7834202de45980b786e602de26380b780aa0d12011c19100470a0c011c43d08e5005e14580179746005e08c8017800e005e2a780178966005e00b8023804602de5d280b78e9202de5d480b7977602de5c480b7869202de42480b787821682011c01700470464011cba3004712cc011c54f00470a24011c72700471c94011cba500471d44011c74900472e74011c023016f2ecc05bc4ef016f0c9417840239742008e3dd80239732008e003802394ce008e01180b786c202de05b82439762090e51b82439542090e1a48bba816f109c0a240239732008e21380238776008e5d88023946e008e49180239542008e1a48bba802f046400bcba3002f12cc00bc54f002f1c9400bc289002f2e8400bc427002f311400bc727002f0a2c00bc4e5002f0bc400bcba5002f1d4400bcb9d002f)))) (q (q (ReplayFast.packedGroup 6 0x94412ac43b04a9104e532841394ea104e5d184138a5a1322034cbb300d301a4209448f8346123a296ca710a5b0e745d94477988612fa18cc47706330c645ce42559ffa0952295cbbb0a572c441ab40bd80a202f2226cba3089b0154226c649089b113410840d38982034e069838e89930854264452996fe14a610f8529871614a609d8529975214a60fc8529888a0b4a0c4c169031306241d6431d81720c76067831c8a4f2e9c293c7c109ad14961f781f481d31adc074452380fe066a143cba9050f1f0414345218846013214dc29b074d147e21183528a3b156c28ec553169d146e58783b687c313a45d940e98d8e03a61f080e88827104c238451990922eea28bc4e70a2f12bc2a045159136145610f8310896b0abc2a044b389d21272231c93108c724b4236429389722e8a123cbbb048f2afc123c9c902c32c4415f413982c22e7a051c46301470a4c09c400f801e028a066c29301990086010824688570a4c2154251896a09420f7c46303dd09562598254887712d421d451388c63712288c4631b8d004e0098de0888f108c223c447085310a4288c427169d038e071850f828e064a286c3fb07ed142e0d18ba283571d640d5c1ab1739140e02a8ba289f72eec27dc849175103ee04f80fa89df248c277c9270a8102ce5d180b380a602ca275c39d099113763c184dd8ef22efa23ec07f08fb19a423ec47d06a5133e5dd84cf95821372265c3431739126644e8498899312e42a044b796322d4a24fc49f1751003e009800f9bce003a010c293004335c401044759ede11d623a8f70896b3f0c25ac3f31f8912ce81a84b3855e40ca009c01308c7118c259cb9d09672e8c259cdbd096706ac6dd4463974a118e6de84638eb236ea149c29317450c6618c846388c62ec2255c3f5090d03fe22284be8177030c05dc0ff0175125e0f4849797be08020e6c131039b1c0c0e6c191039b073416944959092226a246cc37095910962468425842a2e8a18fcf09063f0c7c785401186a60046008814e872b0e542124493891a124e10a8ba28923210c44d42d1869e0b4608a82d180c20b4600d8190842f0b4410bc611042d0c160d28305896a0c12247c0c904b9036e26280db81b60f0a246c50b09190e661cc848f884611b2246cba5091b29d4246ca71091b2ecc246cba3091b12e4246c39d0a81122e1f984868913109c0d644878846124a242c4b7090b0e942a04483930e120e4c084838b3203c625b8bb081df13b4077c0ef09b103ae07580f181e20baa240cba909030af426c447f83b61352106c19d04190ba653582e985d211fe3a5831288fb10c45d9447b8442098222ec4b308b90cc625b8330826b04d40fb44799e4a11e660d8f2288ef3c2423bc3271e1511d67ac847598423d5a235c1a304b90d0e5d983438cd20d0a231cf0908c722a4785445f9462117e45384ca840f2ecc103cb9d040f22cc103445d895606521fccb9f07f3016c1fc416982d20eb217fc2ff175105a60b482be88af01fc22bc40306a51096197854a883b054c20ecbe3029d0d561aa835287f30fe41a7426d84da045216cc38b05b30b64112440f92460ffa206c0e10221101e42d840795821352202cb1116a90d0e5d9834392420d0a201c9b108072e841ffc42317650fae38180ec879f2eac1e7cb9f079f2e8c1e7c21503090f3625e83308783068c202409b973e026e02d809b85ba0d3a02bc3a100af015c04d407780ee0f0603d8bbc877f2c445ab43bb973e0eee16e839e86c301fc0cd435f87162d5a1adc39d08e10d5e07682be868b0e745d9431394b60c4e5358196843f087c5dd41db8ee20d120b2cbb302cb076c0b2c31302cb305c1b2415982b205921a2c769032d0d0e450849a86772e7c19dc3f1073d0c4e5d9831386f60c4e1b583138626076a112c22505d5076e06e81db81b2076e0ed80e0865f140c197c4fb03290cae5cf832b82220cae5ed811486333c2418cc3191e150c6e3de8ba4862b07dc1ab41038186040e08184c0860b0c5417842ef842a0c42171cbb105c70e6c1a242bb979e0aee0d4840285731ef415cc2e30573101c0f042a980aa0cb2153c055054f0674153c1a5054f0e0c04242a1860a09f2149cca10527015465141c5a07e07160fb903c837f37440dfc1c51b9d058634b81618c921302076c9bd054d03a607680e981d2064209ac1bf068d03ee048819481530e9410240238a02008e09b8424802f02a400bc01700472e245dd40178e4a005e05480178e4e005e5d08017884e005e00b80238aa6008e5d180238226008e18d802386c2008e5d28023988a008e14580238542008e12e802384ca008e06180238192008e0678023817e008e1498023973a008e5dd80238712008e0b080238e96008e3ab80238466008e1d68023877a008e09a8023804603ee00280fb80d603ee5d480fb88e603ee24f80fb87e603ee26c80fb85d603ee1d880fb81f60aa60b7819682c305845d242a197460a865d282a1834e0582149c3ef05270a64149c4c3052701ac09042338e9608ce3ab834881ff03fc150416581c60aa20b0c0a902c31c9c0b0c72502c32e840b0c42702c304140b0cbb302c31eec0b0ca6502c3066c0b0c07f02c30e740264105874e0caa07ecb9d01fb08cc07ecc3d098d02b656084008153005c054c72501532e84054c42701531c9c054c28b0153) (ReplayFast.packedGroup 6 0x2eaa05dc0c90175015e10c8056880f101c5d341a183422e92187c30f174904ee10f813a892f125c5d1436186360d8220ec41d1741128e2d785dc89432c44175412d894604b609684a08a6b130c29ac3ef0b31102e18c840b88162eca10ec541043b115410e431b8636087610e8baa8a472eac291c7250a1f2eac287c8430a1113ce5d584f38e4a13ce40f827c89e31c9426044d79026226a263cbab098f204c263c8510a1111de23b84c089272ecc249c9ad068509862d0826184ea098223acb9f08eb130423ac65108eb2e8c23ac4b908eb068c23ac46f03c10f061e08ba288df0c6c237c21504f9113e728844f893e394a030c34f00c3018408a444594e211164d38b4e816f02dc5dd4437955210de55385328613108c184433581920cd21e5c119176508e65d3823983b608e21d1c4d1074731642524309840a0c2219acb9d066b192408c433389c20cce273833388a60cce0ca8333844214ca102c07f033506ae5d981ab8cd20f2a0a1c1ab0a6502de05b8ba8826729c4099c9a716a504660648119973a0466334833281c7138427540df80fe13e205bcc45016f2e4405bcb11016f212405bc0b701bf2d5c06fca6501bf29d406fca7101bf2ecc06fcba301bf104c06fc20301bf0c6c27540b7816e037e39280df988a037e39380df9552037e55280df9546037e55380df81c6037e10280df9722037e58880df83f2037e18d80df9312037e19a80df8286037e06f81198326046608c813382660e8e14983a397220e8e5d083a396220e8e20a83a397460e8e23883a385320e8e1d583a3873a0e8e5d983a3874610de02a84378c9210de5ce8437834607821d1cba3074721241d1c98907472e841d1c4a50747129c1d1ca2d074722841d1c2bd07472e741d1c5310747068c1d1c49f0a65037e5d180df8636037e42480df81de037e22280df81d6037e3c780df8f22037e14980df889a037e06b80df876a037e1e0837281af035c06f433597220cd60fc833597220cd65888335909209460b48251857e094615e8251957e143a102c725040b1c9c102cc45040b02dc102c0e3040b2e84102caa3040b2a94102c7bb040b29c4102cbb3040b0e74102c793040b29d4102cba3040b2124102cb11040b2e44102c455040b0b84102c28f040b12c4102c135040b0eb4102c11901dd038e42480e39722038e10180e38926038e5c880e39742038e55380e3838e038e42480e3954a038e55480e39622038e4c480e383f2038e5d180e3891e038e5ce80e38c92038e10280e38356038e12e80e38a66038e14f80e38186038e24f80e3876a038e09d80e381c60baa102caa7040b2aa4102cba1040b123c102cb9d040b2c44102c415040b2a8c102c989040b1404102c2bd040b28b4102c145040b0814128425f82a203d609280f4816f2ec405bc0b707dd096618d8259879a2e8a128cba104a3148c128c20304a30b14026420784be081e12882079f36081e21b820784b2081e23a8f5e8117022c103c4f1040f081c19ac33509e5069e0d181a7834e0e8e1878b9c87330c6c1ccc543073312f45d14239974e08e64218239876e135a0a3c9a7096d02de5d880b7874a02de05b81478e4e051e392846e816f2eec05bc399016f2ecc05bca71016f2ec405bc0b7028f14b45d440b7977602de62280b78e4e02de05b8147828e08e64248ba8828f2eec0a3c14704732c445d441479722051e5d081479776051e0e38147954e051e5518147954a051e2ad814794e2051e20a8147874e051e0a38239875a08e60b4844e828f2e840a3c119028f000c0a3c0cf028f053c0a3c263028f127c0a3c2eb028f1c0c5d440b78e4e02de43880b7974602de3dd80b7897a02de1d280b7863602de55380b7954602de55280b78ab602de5dd80b794e202de5d080b7972202de29a80b7898e02de28580b7973a02de33480b789f202de11c80b7828e02de05b83a397760e8e5d483a396220e8e15e83a381d60e8e08c816884732eec11cca7104732e8411cc49f047308fc11cc23907472ea41d1cb110747091c1d1c1f9074710541d1c2eb0747269c1d1c3a3029d131e5d184c7897a131e55284c79776131e53884c783c2131e05984c780aa131e5ce84c78cd2131e5d484c79622131e12384c783f2131e4d384c78292131e0c984c781d6131a29ac78f0a6b06ac29ac5330a6b127c298453384ca14ce5fa826087332ec41ccc72507332e841ccc7270731000e21e8002828f2eec0a3c699028f1a440a3c119028f1a5c0a3c0c3028f156c0a3caa3028f09840a3c1a5028f2ea40a3cb11028f091c0a3c3ad028f05a40a3c149028f04d40a3c2bd028f151c0a3c4ed028f29d40a3c14703f102b60568ba6800710e4001c1190007000c0c843378c1a0cde30483368a1f13b4287c0ef0a1d14c65d485319622136228dc51b057d14363c984d8838f0b140e3433d97320cf2231c50d0b31103e1fa859885bb103c231416f803206420b5c3a502d70fc4236410d82d604360b783bc81c32e7c070c0e1021b0b740864285850a14c64c18b9e8a5f0eac236452d97020efa290c07f0a4301f4290c19b0a431d5c5ce40598b32016602c85a08a27156c289caa70b410916122851289a7271426944af974212be16284af82fe1482221c443173d10ee257843b8aae1682193c3271739095670082558f0e37fa128cf9d04a3)) (q (ReplayFast.packedGroup 6 0x6663288199973a06660298bb081e709d45d340d187ce0f12019cbbb00672e44019cba50067139c019cbb300671394019c087006712c4019c1a50067001c019c2af006700cc068c21501a30344079c0f303332e7c0cccba103330b140ccc17f03330c440ccc21f033307a40cccba903330a5c0ccc1f90333051c0ccc533033326bc0ccc49f033309ac087c15f047103ce5d080f3858a03ce14f80f3852e2ea2068c81b01a3207c068cb9f01a32e84068c2c5053d00ce5c88033974a00ce2738033976600ce2728033896200ce0d2803380e200ce0038033855e00ce17c8033893e00ce1c4803385e600ce4d68033935e00ce4d38033974200ce5d480338a6200ce072803382be00ce14b8033962200ce29680338ef200ce15e80338f0600ce55e803384ee00ce5d3803381a200ce40f803395e200ce5768033973e00ce0bb8033817e00ce19d8033976200ce0cc803389ea00ce0798033818e00ce0288033973a00ce45080338066043e228810f821e0ae646382b9924a1372063c2e5018f09cc08a4033976200ce450803389a200ce2668033818e00ce321803283332ec40ccc31b03331e3c0ccc79103330ae40ccc3c10333140c0ccc3b303332e740ccc0d7033322840ccc2e90325034610180d18a12034606881998f1e06663c88199857206660bc8199816e066607981998e5a06665cf81998e5e06661d981998672066606b819884ef127c13bc81504ef0b6c13bc31b04ef07a413bc27701f90be627282f9834a0be615782f997420be621b82f98a5a2ea2179cb9105e707e45d442e991821342105c0510417016c105c4cb176100b6016820b84160ba617982e988820be2156cba3055b08541084289973e0a261db84ac84032e8c100c32d04030804144c19d08b909ee1c1827b837213520accb9504f903f623f8ba681cb03945d4401f84f6007e0bc801f803e03f65d580fd860e03f610a8ba2803f1fac00fc179003f007c07ecbb301fb056407ec27b01fb156c07ec7e301fb2a9c07ecab101fb0a2407ec2ad01fb2e8407ec20501fb1c9407ecb9f01fb02fc07ec41d01fb0d4c07ec41901fb10b407ecba301fb12e407ec05901fb03f45dd42ad86122e82144cba5051305e4144c31b05130c1c144c29305132e8c144cbb3051321c4144c5a105130db4144c289175109ee5d0827b803e09ee5d9827b954e09ee3f1827b8ab609ee162827b975209ee5d5827b974a09ee558827b84f60ab618d82ad90e20ab614982ad8b420ab65d182ad86da0a265dd828986960a262988289855a0af20afcba902bf057c144cb17090109ee5d0827b858a09ee5d5827b8fca09ee13d8bba82b3007c0acc7e502b32d040acc42502b32eac0accbb302b30564144c28905d3080c174c51917510a26157828986360a26149849c82b329945d2401f803e05660ac828997560a261628ba0849b2e8c126c4b9049b1684126c27f03d1056600f8159849a056655381598fda05663f181598fca05662ad8159824a056620781598b3205661f9815987de05665d88159956605665588159974205665d2815982b20a265dd827b9702071a0accba902b32e7c0acc31b02b321c40acc88702b307840acc65102b30ed40accbbb02b314c40accb1102b31df40acc2eb02b305640c4412589722e8a07ec19101fb2ea407ec12501cb2c44072c84905d5013618d804d85260f0200fc55b003f1f9400fc7eb003f1fb400fcaa7003f2acc00fc04d003f039400fc01f01fb09ec07ec0fd174d09ee285827b84d204fe18d813f852604fe2d0813f84ea07a207ec55b01fb1f9407ec7eb01fb1fb407ecaa701fb2acc07ec0e501fb142c07ec04d01fb03f409fc269027f09ec09fc2930b4103f62ad80fd8fca03f63f180fd8fd603f63f680fd954e03f655980fd956203f607280fd803e03f60bc80fd81fa04fe5cf813f87ea04fe14a8ba281fb05e407ec31b01fb0c1c07ec87101fb0c6c07ec50b01fb2e9407ec29301fb168407ec1e901fb0db407ec40101fb135407ec3b701fb076c07ec77101fb2c54240401f809a007e5d1801f8346007e134801f803e03f614e8598803f05e400fc3db003f2e8400fcba5003f29c400fc2e9003f066c00fc3c9003f01fc00fc01f02a503962ad80e58fd603963f680e5954e03965d280e5973a039633480e5852603962cc80e5881e03961f780e585122e7a026c179009b0394026c04d01fb0a4c2cc40e581922e82026c3ef009b2ec4026c3f5009b2e7c026c3db009b0fcc026cb9d009b1924026c8a1009b03f4026c3b5009b0f0c026cba1009b0394026c07f009b02e4026c3c9009b0a0c026c005009b064c026c13f009b129c026c921009b0eac026429b97460a6e324829b8c960a6e5d8829b8986078207bc0f7053712845d44181974a060614d819a82f305e40c0c181173d0ece02d83b397620ece28183b380a20ece1d983c282fb05f415f447d80a211f21ddcb9f077702fc1ddc32b0777006c1dd447d87661142163c2c70653085418342e986522e92128c2511751048605c81208027004c6fb4021804214420d7c759035f06bc5ce417982f22e820c0c727030306045d54105820a2e920dec2e9174901d603a81bc839b04940e642df88fa2e8215dc983090500a615d8ba2804b0094014402380462e92025c04b05bd09663dd825887331eec1cc433d867a) (q (ReplayFast.packedGroup 6 0x3d46ab41b7975606de5c881b7816e09f20cbcba5032f29c40cbcba9032f2eac0cbc52d1775058e1ce851682a711840a8411d9702047658882f281bf037c08ec4b91745037e06f811d823a054e10a8ba2823b037c08ec17f023b0c1c08ecbbb023b04740a9c7df02a7037c0a9c17f02a71a5c0a9cb9d02a731040a9c69d02a71a4c0a9cba502a7054c0b1c31102c7144c0b1c27f03a9054e5c08153974e054e4288153836e054e09981d0823b2eec08ecb81023b0bcc08ecb111751009608e802481bf074c06fcab101bf1f9c06fcbab01bf2eec06fcb8101bf310406fc69d01bf1a4c06fc0c301bf075c06fcba901bf0b0406fcb1101bf051c06fc1f901bf212406fc17901bf1ba406fc6e501bf1c9406fc41501bf064c06fc45701bf037c0a9c14502a70c840a9c19702a72ec40a9cacd02a704340a9c34b02a7058c1d1414b82a6052e5ff814a83af29c45d241d39776074e5d581d39702074e17981d283ab2e8c0eac1e903ab2f3c0f141d39776074e5888ba881672e8c059c19f016506de5d381b7961e074209ec13d036f0b140dbcbab036f2e4c0dbcc41036f2ea40dbcba5036f1eec0dbc2030a3104f65dd813d96fa04f65dd813d827a06de0db81d3974a074e06181d382fe074e21381d386a6074e03f81d38d2e074e5ce81d39752074e0e981d5835e07563a981d58e9207561a481d5974a075653381d59746075616d81d585aa075615e81d5870a07565d881d580a60ab20e9c13d03a706dc0e9cba503a7299c0e9c0c303a705fc0e9c42703a70d4c0e9c69703a72e740e9c35903a70d8418341b7977606de53181b7827a06de0bf81b78d2e06de5ce81b7818606de5be81b7975206de58881b7882a06de5ab81b786a606de3f381b786b206de1b081b683a3064c0e8c3b7035104f609e81d1975607461bc81d1988207465c981d1840607463dd8ba483532b44200419f833e06a60d48194837702dc19e413d827a06ee0bf81bb86ba0c4209ec13d03772e4c0ddc13d037731040ddcba503771eec0ddc20303772ea428c413d975604f60bf830c819b2604066c987019b07d45d840a38eae028e3a58196804312e4010c2150a91004e1c0801386ca003e1c8807680170e44005c3a10375000600780018042000600980018632000619c8001889e00067088001845e000673180019cf6000621580018476000612280019bbe00066f980019c1a000611680019cbe000673b800188660006124800183ae000678d80019bb200066f780019c12000611580019cb600067398001885e0006120800183aa000678b80018612000611e8001849e00060058001886a00065ce8001819a000609e800183de00060f98001844e00061148001846a00060e980019e26000679980019e9600067b480018002028e10380a39e8e028e79680a38462028e20480a383a2028e10b80a2840f0c0410343b987de0ee61f984a4840f3d94103431f857a0c7e46384dc801f004c007ce19001d004e01080139bce004a18cc40b06332ec418cc319063f0c7c5d94375873a12d21a6c1e1069b0b0c22e433b86ea2eaa010c0210673365419cc1791b250c7e1dc831f863e2e72193cba9064f216c25040df8186037e1a980df864e037a0c3c18b030f061c1de43278efa2e92184cf3706133d3c184cf5106133cf4184c4791e610c0e55883038eb6117a12bc0cf069907664548326838b137c0e2c4e5032901c6041807180e2071621f81c584ae07160e281d886033e54180c3ab1f250be610f82f987160afa0b0cbbb02c3216c0b041af835e2e92179cb5505e7317c5ab42e9973e0ba60bb833a85cb007c44d42db86360b6e3dd8306854701fc151c2a306a50316062846a85732eac15ccb8105810a863dd889a817b02f45cf4277973e09de0bb827784ee044201dca6f00750a5e25481e884ef2e8413bc42704ef053c13bc06508e505be1d2816f87e205be213846c80cb01b4032c06502dd09d60bc827586360a82107cba3041f0e0c24b419991360666284819986360c420b8cba302e308440b8c39702e30ea42084167973e059e1fa80bc8273100c09cc4230273109c09cc2cd176504c603e8131973a04c603f8131837a04c62908131857a13da043c087174504a61808129863604a627d8202824725ac091c971024725bc091c39f1761046e0bc811b8606142207ccb9f01f3260c27840b5931202d61f980b5973e02d60bb846c810f114c0934033855e00ce0038033834a00ce2588033810e00ce272803389ce00ce5d28033806602d623180b5887602d62cc80b5871602d620780b587de02d65cf80b5976202d605a80f9903203e607c811b96ae046e3f6811b803e046e23a811b82722e7207ccb81177502d65d080b5976602d60b880b5881e02d65cf80b58b3202d61f280b586da02d623180b580b202d629980b5893e02d60b380b5844602d65dd80b5975202d60c880b5970202d61c480b581ca02d629880b58a5a02d61a580b5800a02d609880b596a602d615f80b5816a03e609480f9823603e607c81238006048e10781239576048e22c812388b6048e3848123824627320b8cb9502e326b45a94167974e059e2998167893e059e1b681679766059e5d481678a32059e1c381678902059e3b8816782e2059e0b3819985ca06660cc827587de09d61d18bb084731a7424c41998c96) (ReplayFast.packedGroup 6 0x15e0b9805683af075c5d5414b82962e8210cca5f0605046e1bc811a842f0b1c5d5420f9086080a103c84903ad07d627e8194839325f40e4417d977605f6560817d82fa133a056c49f015b0e2405640e9974e03a606780e9847e03a6074828c83df2e8c0f7c53303df125c0f7c49f04f5050623b8b9e80530b0c014c34d005311740144107876a041e623836281c32e94070c66301c31e0c27c40c1938203064df80c1977e0306083814081072e8c041c0830183067410740b1847e07ba03ac7bb00e901de0208077973e01de02d807780ee02c605880e0813726240ff40438f220dca020cb9f00830104021c0430137030404d407b835e01ee16f819a80af01ec02b41f3974a07ce27b81f398761402033c06703e701b40a741ef84d6125a0f1cb1116b5075e10181d7988a13d20ddc969029106e65d281b98f7606e653281b989ea06e60cd81b982f20b7a0dbc61f036f187427c41b383860a5a0d4c09108a5067e24f819f871214c20cbcbb3032f29c42494171871214220b2cb9f02cb2e8c0b2c4bd02cb016c063413d977604f606b8356822b2ea408acb11022b2a8c24040dd973e03765d180dd897a037602d80dd86560376139832c81ab30dc1c740b3902a143a050c9a5096d01de5cf8077865601de06a809a80d301dc0b24049973e0126024806981ba0452023c9ad05e9003e155800f8a96003e109800e808b275c15f403d80da0f1a013c4b9081d00762068b9e802b05e400ac725060d001e00380158d2e00565ce8015804e00565d9801580fa005662080158186005600a801d803a00f6022803d973a00f603e803d807a011e19e8ba4807b05e401e401d802a0076003801d8d2e00765ce801d804e00765d9801d80fa0076620801d8186007600e804582fe147a00ecb9d003b2ecc00ec07d003b2eac00ecb91003b011400ec171003b00745d140459756011613a803d88460d4a00ecbab003b2e4400e4015858a005600a803d988200f65d5803d974a00f65d4803d8f7600f606f8bba806b06ec5d54015858a00565d18015800e00565d580159722005634b8015804e005662080158186005601a80158bb600565d28015976600562188015897200565d58015873a00560b8801588aa005613a8015827a005201ac007006b2eac01acb91006b1a5c01ac027006b310400ec4b9003b2eac00ecb9d003b2ecc00ec07d003b108c00ec39d003b2e9400ec1b7003b02dc00ec31b003b142400ec0b3003b2e9c00ec8431751001e003801d8d2e00765ce801d804e00765d9801d80fa0076061801d82fe0076211801d858a0d4a00acbb3002b2e7400ac07d002b0e7400ac36b002b0c9400ac2e1002b0dec00ac03d002b028400ac323002b13ac00ac219002b084c00ac151002b121c00ac069002b11c400ac025002b005400ec283003b019400ec1b3003b2ef400ec01d006b011c01ac035008b01140cbc093033d054e0a98baa80eb1c9403a4171853a12ca0a9c725067d001e62080079752001e003815282b3348c0acc0e91a49054e18d815381be2eea09ec1591755037e06f8baa800f2e94003cba9000f2eac003cc41000f001c09ecb93027b1eec09ec203027b21245dd4007800e2ea206fcb8105d9001e5d58007853a001e34b8007973a001e01380079766001e03e80079776001e5c080079092001e5888007873a001e24e8007896a001e2a1800787a2001e003815281672ecc059c0b301bf0dec06fc54701bf0dac06fc0a101bf0c9409340b389c202ce273812680eb2e2c24a403f977600fe5bf852a804f2e8c013c027007f037c01fc1a9007f05fc01fc2c90651009e5d1802781be009e21380278186009e0d480278592009e0bf8027829e009e09e8027842a009e1888027804e00fe10f803f988200fe14e803f83ae00fe1a9803f8d2e00fe5ce803f8d3a00fe349803f83aa00fe5dd803f80ea00fe272803f89be00fe01f80b3824e02ce0dc80b38da602ce2938ba880eb05fc03ac2c900eb085403ac31100eb075403ac03700eb109c03ac14f00eb009c03ac01100eb132403ac1a302e100fe10a803f83aa00fe0bf803f884e00fe272803f89be00fe03a803f872e00fe2a1803f812a00fe01f80b38166065e23881979762065e4d6819781da065a0ebcb81177505be0bb816e80771d4c01d41a9853a06a65d581a9977606a65c081a9988206a60d481d78636075e10181d790922ea20d4cbab0353037c0d4c42703532eec0d4c1d7035331040d4c1a903c72ea40f1c2b903c7005c0f1c5530bb906a60eb81a981be06a621381a9975606a65dd81a9970206a634b81a9973a06a662081a98d3a06a634981a9818606a627281a989be06a609381a9974e06a626381a990a206a60bc81a98da606a60a781a9975206a614381a98f8206a60d4819283af0b2c06f40079746001e3e080078f92001e5d3800787be001e0ea80078a0e001e1a3800789fe001e0da8007800e0652093c029024d074e58c82f682a731040a9cbab02a72e040a9cba902a721240a9c20302a70c6c0a9c2b902a705e40a9c0e502a7030c0a9c59902a70f6c0a9c3e502a70f5c0a9c15303a5037e3f680de82672c3c09941d39752074e5c081d39092074e58881d381ca074e1bf81d3882a097a0a9c1530969065e4c08197924227e20acc72502b1037e06f8197858a065a0e8cd5903a3))))) (q (q (q (ReplayFast.packedGroup 6 0xfe122803f807e01a65cf80698e4a01a640f806986762eea01fcba3007f12e401fcba3007f2e9401fc25f007f2cd401fc0ff007f0abc01fc0cd007f2ea401fc245007f00fc034c84300d3020c034c31b00d31e4c034c54900d301a403bc19d00ef069418a4069886e01a624f84d8807f091401fcba9007f033401fc2af007f03fc01fc25f007f2e8c01fc0bf007f0a1401fc131007f2e9401fca71007f2ecc01fc21d007f015c01fcb35007f2e9c01fc23d007f012401fcbbb007f212401fc1d9007f031c01fc1af007f068c01fc03f00d32ec4034c3cd00d30104034c07700d30cac034c39500d3084c034c41900d30364034403f819a00fe5d4803f848a00fe5d2803f977600fe424803f966a00fe552803f95c600fe09e803f807e03ae0758165848203ba063cbbb018f2124063c285018f2cd4063caa3018f10dc063c49f018f031c0b2c19f02cb05940c4c115031301540c4c79303131df40c4c18904d72ec4135ca2d04d70434135c4f504d7276c25241d9977607660d281d985e2076618281d9886e07665d881d9893e076606381d983b209ae08a826b80aa09ae516826b821a134210ec4f3043b0e7410e425f974a097e535825f819a097e5d4825f848a097e5dd825f9092097e588825f96aa097e4d5825f841e09464eb825181da094627a82518f2603ba11ec19d08f504c606681318262164a041c815010507c639281f1903e142209ac9d7041d04c65d28131826a04c609881f18ab607c612281f1859e07c63dd81f1976607c61ba81f18ab607c65d481f1877e2eea09acba5026b04c409ac557026b033409ac245026b2ea409ac1f1026b08f409ac2af026b29ac09aca65026b152409acbbb026b04d4128c0df04a32bac1a5423d975208f62ad823d877e2eea0f8c41303e32ea40f8c55b03e30efc5dd4131974a04c618d8131974604c65d48131848a04c60f88131842a04c6098823d90922eea098cba902630914098c0cd026313cc098cb9f026302fc098ca6b0263156c098c2cf02632ecc098c4f5026305e409841f1975207c62ad81f1877e2eea0a8c31f02a322f415e40cd9746033625c80cc8217042c5cf40ff94ca2e92066cba5019b033407fc2af01ff03fc0a8ca6502a329c40a8c49d176503fe5d280ff974603fe10a80ff863603fe5d480ff848a03fe07f81518a3205460eb8151881e2e7a07fcba301ff085407fc31b01ff2ea407fc24501ff03fc0a8c17902a313d40a8c849177503fe06680ff975203fe12280ff863603fe5d180ff842a03fe53580ff94e203fe5d980ff81fe05465cf8151817e04c62ac8131977604c64248131962204c627a8131871a04c64eb8131880604c60b481318262054615e815182a207c60e684ec81ff2e8c07fc21501ff0c6c07fcba901ff091407fc207177503365d180cd819a03fe5cf80ff897203fe20780ff975203fe2ad80ff877e2eea066c0cd01ff2ea407fc24501ff1c9407fc0ff03e308a40f8cba703e308f40f8c29303e307c4128cba304a32ea4128c24504a31684128c36d04a32eec128c34b04a32c44128c1e704a32ecc128cba504a31684128c57304a31eec128c2ab04a313fc128c45304a304fc299423d975208f6148823d96222eea114c8130a1d07c65d181f1863607c625c81f181fe07c65cf81f1881e07c65d481f1848a07c62ad81f18a5a2eea07fc0cd01ff2ea407fc24501ff081c5dd40cd974a033616280cd974603365d480cd84a2033612f80cd819a03fe5cf80ff817e03fe0ba80ff847a03fe13180ff893e03fe25c80ff8b4203fe02c80ff8b3203fe13780ff87da03fe5dd80ff974e03fe0fc80ff864e03fe2018228819b05fc066cba3019b097c066c245019b1c94066c2c5019b0944066cba9019b0c44066c379019b09ac066c9ad019b26ac066cbb3019b033407fc7bb01ff12e407fc24f01ff168407fcba701ff0e2c07fc26f01ff07c407f40cd86f2033606682738e4a09ce1628273891e09ce5ce8273897209ce2d08273855609ce1b68273812209ce5dd8273869609ce01f82738a5209ce27f82738d2209ce115827388a609ce14f84be84d707e45dd425f9752097e122825f8ab6097e2968bba84a308545d1424f8e4a135a122cbab048b05fc1224249935609265528b4e81ff168407fc36d01ff09fc07fc2a901fd05865dd816181820582122cba3048b2eac122c2c5048b085418342418f320dca07fc9ab01ff087c07fc2f901ff00fc07fc13d01ff274c07f41bb820e06ee0dd838e82af1af40abc641071d035645680d5973e03561d780d582ae035614480d5876e035211ec175062108ee05f823b973e08ee4c1823b902e08ee061823b802a08ee0ff823b828208ee5d8823b80aa08ee25e823b83c208ee0d2823b874a08ee2a1823b8a8208e604c802e846b150c11ac2ab046b0e9411ac197176108c60d282318aae0a7a115c4b904570aac115c05504571924115c44b045708ac5d8422f87f60fda116c3a5176107d619781f5977a07d628281f484571384198404f809e0442114cba1045303d40a7417182e22eaa107c251177506e65c981b88027004c5d9419983320c32031c277174100b6031802c81170abc0454083841e2eaa039c073010502ce0598baa844f25ec11c415f8fca0b9205ac97f016905760ae815e83930ca45d541738d320722083c107173d) (ReplayFast.packedGroup 6 0x10e02080438b9200fa020cba900830104021c043008b2e94022c1a3008b2e74022c19d008b06bc022c03f008b0b2c022c427008b1084022c5dd008b2ecc022cbbb008b19a4022cb110091010e01f85528083002c020c81f00831c94020c983008300fc020c2cb00830104021c29f00870974021c0c3008707fc021c4c100872ec4021c055008712f4021c46f03c1010601f855280430e0c042400b9752002e5cf800b807e002e165800b801600865d5802182ea0722007c215001f06cc0e2400b973e002e05f800b807e002e165800b8016003e0ba800f884a003e5d2800f801e00865d38021902a00864218021804201060d78041834601065ce804185be010607080418336010627c80418f7201062a9804184c6010624f8041977601065888041958201060568041880e010615f804181560302010c0bf004300fc010c2cb05cd003e5cf800f8016003e5d2800f82ea003e212800f817e003e01f800f8596003e106800f801e00860d78021834600860d28021973a008616f80218336008643a80218f76008600980218716008618a802180920082007c00b001f2e7c007c175001f1094007c0bf001f00fc007c2cb001f0a7c007c267001f0bf4007c561001f1754007c2ef001f0e2c007c2d9001f2d6c007c1cd029d002e5cf800b8016003e059800f974a003e0078041802601064248bba80271eec009c31b002700fc009c2cb002702fc009cba700270834009c041002706bc009c1a300270694009cb9d0027010c009c2630027127c009c013008b2eec022cb11008b067c022c791008b0124022c04500b7023c02dc39d00af065c1164049861601262748049954601260238bb2808b10542ee4043807e154a020c03f00830b2c020c0bf05cd004e59e850c801f002c007c4f5001f21245dd400b973e002e05f800b807e002e165800b82f2002e5d2800b801e002e18d800b90e2002e3dd800b8086002e247800b853e002e131800b973a002e0ce800b834a002e24f800b8016004e5d38013802601060228041976601060cb8041935a01065d880418416010602080498776012603080498836012607b8bba808b1eec022c31b008b0b2c022c4e9008b10c4022c5dd008b0a2c022c4b9008b0c542a440138f76004e18d8013967a004e5388013862a004e149801385562eca005c03f00170b2c005cb9f001702fc005c48f00172e74005c2630017127c005c29f00170694005c19d00170124005c0dd00172ec4005c1970017109c005c4e90017015c005c41d00170d4c005c01100171774005c28b0017023c005c22500171364005c36f00170d9c005c3710017047c005c7870017004c005c1f50017002c022c2ab008b06c4022c1df04d9010e01f8552801f003c021c0df1775003e5d2800f82f2003e5cf800f817e003e01f800f8596003e40a800f90f6003e435800f974e003e024800f841a003e021800f891e003e14f800f84c6003e5ce800f835e003e0d2800f834e003e16f800f8372003e0cd800f9766003e157800f967a003e0de800f8862003e20e800f844a003e0e7800f86a6003e2ee800f823e003e0ca800f813e003e00784b88087154c01fcba9007f091401fc03f00870284021c13100872e8c021c043008b0b14022c48f008b2e74022c04500b72e7c02dc72500b7033402dc98300b7207c02dc06900b7016c03bc31b00ef05fc03bc31100ef14a45dd4069973e01a624681ba80b7033402dc24500b72e8c02dc04300b70b1402dc04500b72e7c02dc72500b7207c02dc89b00b7087c02dc21500b705fc1884045826201160218045858a011605f804584c6011624f8045974a01160ba8045975201160668045807e01161248045848a0116022805b90ea016e5dd805b9622016e0f3805b8a5a016e0fc805b81ca016e5d9805b9546016e107805b87d61072022c131008b010c022c2c5008b0a7c022c1af008b02fc022c175008b00fc022cba9008b066c022c457008b07e45dd4043819a010e5d48043848a010e0218045973e01163928045903e011619d8bba808705dc021cba900870914021c0cd0087010c022c725008b207c022c33b1775010e0668043807e010e5d48043848a010e0218045974e01160598045908601165dd8045962201160fc804595820112021cba3008704c4021cba5008700fc021cba900870914021c06900870c6c021c04300b712f402dc05b00ef0cb403bc1c300ef2eec03bcb1100ef079c03bcbb300ef0ccc12c40439746010e03b80438346010e5ce8043835e010e0348043974a010e5d48043819a010e01f80438492010e12280439762010e5dd80439092010e58880438a5a010e0fc80439546010e10780439382010e4df804381da010e19b804381de010e06b804280ef091403bcba300ef04c403bcba500ef01a403bc31b00ef02fc03bc0cd00ef0a1403bcba900ef00fc03bc24900ef14cc03bc23700ef127c03bc1eb00ef2ec403bc05500ef2eec03bc84900ef2c4403bc52d00ef07e403bc11500ef2a8c03bc20f00ef28b403bc10d00ef27542524069974a01a601f8069819a01a65d48069848a01a61248069977601a64248069962201a6296806983f201a627a8069954604d201fc425007f033401fcba9007f091401fc03f00d305e4034c06900ef2e7c03bc81f00ef0cec5dd406982ee00fe066803f9752)) (q (ReplayFast.packedGroup 6 0xc601880618972018605f8061804201861658061891e01865ce80618086018615d80618b4201865d280618b32018603080698a6601a60d78069834a01a60ce806980d201be10a806f808a01be5d9806f809201be19a806f838a01be26f806f976201be048806f812e01be100806f8682150a034c05b175101865d180618972018602b8061842a018602d8ba88083002c020c03f0083154c020cba3008312e4020c599008311a4020cba3008300fc020c00b0083154c020c2cb00830974020c1a500830e4c020c48f00832e74020c031008312e4020c5a100831664020c42700832e94020c041002500c601f8031801600c62a98031974600c625c80318b3200c6234803080af030c02bc23f00af0a6c02b4031807e00c600580318aa600c65d18031859600c65d2803194ca00c625c80318b4200c6010803188c600c6213803180b200c60218031891e00c65ce803180d200c60618031819e00c605f8031817200c60c8803180c200c62998031975200c60d7803186da00c62a98031833600c6018806f8cd201be333806f8cc601be2ee806f976601be271806f83e601be229806f8ae601be5dd806f974e01be588806f828201be320816080c300fc030c00b00c30b2c030c55300c32e8c030c48f00c32e74030cba500c32994030c4b900c30084030c46300c30184037c1fd00df01a4037c0bf00df030c037c5a100df010c037c26f00df2e9c037c14100df1924037c525176101a62a980698596004a030c03f00c32e8c030c00b00c3154c030c2cb00c32e94030ca6500c312e4030c42700c30164030c5a100c3010c030c48f00c32e74030c01300c3033c030c0b900c30644030c06100d314cc034cba900d306bc034c55300d31464034c1a100d300c4034c24f00d32ecc034c5dd00d32e9c034c4e300d315cc2294061807e01865328061819e0186213806180c201a61b68069975201a65dd806984660d2a030c49f00c300fc030c2cb00c3066c030c07f00c32ea4030c14d00c31464030c0f500c30bac1c5405b8a32075a02bc1e900af05040794043807e010e00580438aa6010e5d18043804e2e7a020c2af00831774020c0fb0083119c2a5403180de00c6018814c804305e4010c03f0043002c010c55300430b2c010cba30043123c010cb9d00432e94010c02100830104021cb9f008702fc021c23100870a7c021c3f900870e4c021c2df008706bc021cbb10087065c021cba500870114021c2db0085011625c8045802a01162d0804581f60aaa021cba5008729940cd40219746008601f802182f2008601080438e4a085a010cba5004300fc010c2cb0043154c010c48f00432e74010c17900432e7c010c0bf00430a7c010c3f90043098c010c1dd00432ec4010c10b00430fb4010c2d10043065c010c03f0043106c010c2cb0043154c010c1790043008400a400b80162e8a020c17900831c94183403180fe066a010c06f029d0056218801589d21772009c07b04b9002e5d4800b8016004e0098015902e0056291801582fe00565d28015807e00561658015801600560098015902e00562918015808a00562478015973a005601880159766005633480158042005610a8015802a01064c18041842e01062128041892201063dc804180ae01060ab8041808601061a180418082016e5d8805b8756016e48c805b897a016e2a1805b8a82016e272805b89be016e017805b80aa016e081805b871e016e12e805b8d72016e0d7805b89ba13e202bc00b00af004c02bc81700af2e9402bc52300af00fc02bc2cb00af085402bc02100af109402bc04500af123c02bcb9d00af00c402bcbb300af19a402bc29f00af06bc02bc19d00af069402bc04900af137c02bc30b00af071402bc8af00af12a402bc05700b726b424d40579766015e1d5805798ba015e2a18057841600ba024c2150093109c024c5dd0093015c0474031804200c601f8031859600c60058031802600c640b80318a4600c60228031842a00c6218803189d200c62ee8031847600c6131803184ba00c60188049834a01261ce808e804300fc010c2cb0043002c010c0130043205c010cba50043148c010c21500430054010c0210381011601f85528087268c021c9a900870edc034404193f2010606a849a80431eec2484013802600865d58021807e00860bf821680272ea4009c0410027002c009c81f00271c94009cba70027260c009c03f00270b2c009c0430027068c009c19d00270694009cb9d00271724009c045002711bc009c0490027004c010c02100b7027402dc09f00b7023c02dc54900b712ec05440218e4a008640f8021977600861bc802183e200862378021823600860d18021973a00860d28021833a00861458021930600862298021854e0086010805b8952016e07c805b81a6016e1c7805b8206016e34c805b81da016e09d805b84c6016e1d6805b8292016e112805b83ee016e383805b8a92016e2e5814e8027002c009c7250027207c009cba500270124009c3790027226c00940498092016e4248bba8093002c024c7250093207c024c03f00930b2c024c1f1009305fc0cc4045801601165d28045903e011603a8bba8087002c021c81f00871c94021c983008700fc021c2cb0087010c022c29f008b0974022c0c3008b07fc022c4c1008b2ec4022c055008b12f4022c46f03c1) (q (ReplayFast.packedGroup 6 0xafa00ccba3003300fc00ccba50033006c00ccb91003302dc00cc81f0033006401ac17f006b142401acbbb071100c640f8031972200c60b88bba80332e8c00cc00b00332e9400cc01b003302dc00cc81f003300c400cc09b00332ec400cc3a50033032400cc0bf0033033c00cc0c30033006401ac033006b2e4401ac46f006b12f401ac03500c31504030c54300c30264030c45300c30254030c09300c30aa4030c4c100c30fcc030c48b00c3022c13c4031974600c600c8031803600c65d28031816e00c6019803184c600c624f8031835e00c640f8031972200c6247803188de00c60348031806a00c601880619762018625e8061896a01862a080618a86018604c806188a601865dd8061839e01861c480608063006c018cba5006302dc018c019006300cc018c1af0063123c018c06900632e74018c06f00632ecc018c6690063090c018c03100ef0e245dd4031803200c62478031973a00c600d803182e600c65d2803194e200c65c88031801600c65dd8031806201de0998077808601de5518077829201de20a807796a601de1078077939211c2037c01b00df2e94037cb9100df02dc037c81f00df11bc037c03500df0064037c03300df098c037c49f00df2eec037c38900df1424037c41300df01bc030c061175101be0e7806f81c6114a01ac81f006b02dc01acb91006b1eec01ac515006901a65ce8069875601a61d28069873a01a65d88069976601a64c480698c9201a6450806994e201a63348069815201a61fe806989f201a62628069945a01a65198067831e05ea019c81f00672e44019c25d00670994019c09b00672ec4019c3a500672eec019c38900670664019c89b006704a4019c39900672e8c019c0b1006712f4019cba700671154019cac1006700cc033c09903dd010e5888ba8807b0e9401ec0430151006e1e7801b9746006e034801b9766006e01e801b8032006e5d2801b808a006e5cf801b817e006e131801b84ba006e0d7801b8036019e5d880679722019e005806782ee019e0628067834e019e5ce80678636019e334806789f2019e010806780ce01be551806f80de01de23683f480df2ecc037cb9d00df2284037c1af00df2e7c037c17700df02fc037c40300df105c037c41f00df1054037c49b00df0b44037c18d00df077c037c05500df13bc037c54300df1314037c09900df0404037c44908a5019e005806782ee019e05f80678272019e236806788e2019e089806780ce0b5a010cb9f004302fc010c2630043006c010cbb100432ecc010c0c500432e74010c8a100430974010c1a50043127c010c00b004305dc010c3ab00430ea4010c49b0043100c010c35300430044010c14f0043044c010c08100430224010c2fb00430824010c0d100430084037c47300df0f74037c0f500df03945dd4069801601a65cf806982ee01a600c8069817e01a61318069890e01a61f38069873a01a6211806983f601a624f8069977601a61c480f68007083c001c46d000711c4001c3e70005018608a852c807b006401ecba5007b011401ecb9f007b02fc01ec263007b097401ec1af007b1eec01ec19b007b01fc01ec03d00c32ecc030c1a7174501165cf8045801601160bb804594e201165d98045890e01161f38045873a0116211804583f6011605f804584c6011624f8045977601161c480f6807b002c01ec177007b02fc01ec423007b0e7401ec28f007b11b401ec1fb007b055401ec3e70079006600c8045975601160bf804587c62e8a00cc5930033156c00ccb9100330064022c81f008b0184022c179008b05fc022cba5008b0cf4022c275008b01a4022cbb3008b01145d44069873a01a625a8069977601a62968ba880c31654030c55b00c3002c030c48700c32ecc030c031177501764c48bb08033165400cc00b00332e7c00cc177003302fc00cc11100332e4400cc5590033156c00cc4ab00332ecc00ccba5003329c400cc4290033053c00cc47300330064010404f8522013e5888bba80830d2c5d4401b8016006e5cf801b82ee006e05f801b8656006e1d2801b82d6006e1f8801b80360102024c0db00b9011608e8bba80872ec4021c1ed00872284021c6490175010620f82b0807f2eac01fc215038100c608e8ba88043019c010c0650043013c0c8400b9746002e0058021972a00865d58021842a0702005cba3001712e4005c041001702e4005c0bf0017033c005c0c3001700c4005c31b0017010c005c03f00170b2c005c00b0043154c010cba30043123c010cb9d00430084022c463008b1684022c059008b1664022c057008b0644022c533008b106c022cba5008b0114024c453009316bc024c5dd00930264024c235009311a416d4045812e01162b98045855201160a08ba6808300c4020c31b00830704020cba3008300fc020c00b0083154c020c2cb00832e94020c26300830974020c1a500830e4c020c03100830c6c020c0430083123c020cb9d00830084020c7bb00830a4c020c04500831684020c59900832eec020c04100930124030c57300c3021c030c06100d307142514049974e01262638049809201a60e28069812201a6233854280c3154c030c59900c3088c1414041884e00fa018c03f0063002c018c55300632e8c018c4b900631664018c031008311a410b4031807e00c60208031801600c62a980319746) (ReplayFast.packedGroup 6 0x2e8c00ac01500632ecc018c00900630fcc018c46d00631224018c3a70041004e0098031863600c60048031800600c62138031859600c65d58031830a00c60bf8031835a2e7a00bc0030aa5004e00480138026005e0bb8017973e005e624801782fe005e5d580179722060a009c0090027000c009c4270027004c00bc0bf002f06b45cf40139746004e00b80138016004e004801387e6004e0018013884e004e23680138756004e16580138246004e2458013856e004e24480139766004e5d880138886004e14a801380aa004e5ce80139142004e5d28013802600c61d38031809200c60d782e6802f2e8c00bcbab002f002400bc017006302fc018cb9f00632eec018cc4900632e1c018c203006321245d440179756005e5d280178016005e004801787e6005e00180178596005e2448017852a005e5ce8017802e00c62b08062805f06bc1aa401394e2004e1ce8bb2801300245d1400f855e003e274800f83022eca004c03f00132e44004c009001f05dc007cb9f001f05fc007c179006100265d280098026002618d80098f7600260198009903e002601a8009817e00260618009801e0026004802f834600be5ce802f833a00be0d2802f835e00be5d2802f801600be001802f884e00be165802f80d200be238802f83f600be12b802f800a00be035802f8bba00be00a802f89be00be0e2802f976600be254802f874e00be0b9802f8a8600be048802f805e00f604a803d80aa00f61da803d839603a201acbbb006b003c01ac003006b0b2c01ac263006b0e2401ac49f006b00cc01acba5006b002401ac1a3006b06bc01ac00b006b109c01ac069006b11b401ac471006b07ec01acbbb006b0b2c01acba9006b039401ac247006b012c07b4033801e00ce0018033859600ce5cf8033817e00ce1318033893e00ce5dd8033871200ce0058033884e00ce5d28033854600ce010803388da00ce0fd803387ce03da009cbbb0027003c009c0090027068c009cb9d002706bc009cba50027000c009c0170027004c019c07b00672e74019c00b0067000c019c42700670b2c019c30f006701a4019cbb3006707ec019c31d0841004e1658013802600ce1c48033884a075a00bc003002f0b2c00b4021873a00860018021859600860228020802f2e7c00bc0bf002f0114009400f8006154a004c00300130024007cbab001f05fc10b400997220026004800f82fe003e0bc800f8006003e165800f80e2003e14f800f973e003e40f800f84fa003e18d800f84ba003e061800f83fe003e260800f9762003e02a800f897a0782004cb9100132e94004c00f00131eec004c31b001301c4004c00300130b2c004c29f00132e7c004c07700132eec004c009002f2e9c00bcac1002f214400bc293002f12cc00bcbb3002f29c400bc0170067020c019c2bf0085005e00580178006005e21380178596005e5d280179766005e1d380178192005e5ce801788e2005e14c80178756005e01e80179762005e0c383fc80132e94004c7bb00130c6c004c0770013000c004c2cb001301c4004c29f00132e7c004c42700130994004c03300130884004c01700131774004c4e500130714004c4a90011003e03b800f80e2003e001800f8596003e14f800f973e003e03d800f8106003e5dd800f974a003e040800f84ca003e1c4800f893e003e064800f973a003e40f800f8016003e213800f8826003e44d800f802e003e2ee800f801e00d65d38035815a00d6560803589aa00d601a808582fa0216267808582e602160b68085976602160518085873a021610284ae810710e4041c43d04ad003e132800f8442003a040c81f01030bb45d4407b819201ee5ce807b903e01ee5d2807b801601ee001807b884e01ee165807b88e201ee14c807b875601ee5d8807b813601ee324807b802e01ee1ce807b8bba01ee5d9807b855e01ee1d3807b823201ee10d807b8e9601ee0f6807b876213da03bc00300ef0b2c03bc25d00e100260648009973a002605f8009973e00265d2800980060026213800985960026259800983d200265d98009870600261d38009801201de26f8077807a1502038c0030aa5006600b85dc80070064001c2c500072e94001cba900072eec001cba3000701dc001cb9f00070ba4001c07100072ec4001c07b000702d4001c00307fd01ee00c807b858a01ee5d2807b975201ee5dd807b80ee01ee5cf807b82ee01ee5d5807b972201ee424807b974601ee038807b87e601ee14a807b973a01ee5fa807b869e01ee281807b962201ee095807b85d201ee5d8807b875601ee1ce807b976601ee538807b828e01ee08e807b8cd201ee450807b856601ee578807b809201ee077807b8f1e071a03bcbab00ef2e4403bc0b700ef207c19d4071801601c65cf807182ee01c60388077800601de5d98077884601de23683f48007002c001c17700070064001cba900072eec001cb1100070b14001cbab00072124001cb9100072e94001ca71000701bc001c11d00071054001c1f900072a8c0014071977601c600c8071858a01c65d58071975201c61ce8071976601c608e807195de01c600c8071974601c61748071976201c65cf8071873a01c65d98071875601c60bb807197ea01c623e8071869e0fd2037caa500df26bc166406180e209c201acb91006b214401acac10a35006e588801b9092)))) (q (q (ReplayFast.packedGroup 6 0x61f7800186da000628c8001834a0006018800183a200065d880019e7a00065d98001889a000653880018cd20006450800181c2000627c80018786000606d8001898a00060008021804200b65c08bba80432e9c010c81300431a64010ca7100432ec4010c7b900432ea4010c147004308a4010c14900430edc010c71f00430f64010c4db0043029c010c4d3177500065ce80019ae2000634c800186da00066f380019746000612a8001a10600060df80018ae60006043800182b200065dd800180c200065c080018266000600d8001814a00060a48001938e000200acba3002b004c00ac005002b2e9400ac1a7002b2ecc00acba9002b0b1400ac01500430fd4010cb9f0043016c00bcb811775005600584868027004c00acb811775004e00280139752004e1658013974a004e5fa80138006004e00a80138636004e14980138f76004e0f480139746004e00b80138026008629980218b4200861308021893e00861b680218a3200865d38021870e00860ae8021902600863b880218ed200860ed80218802008601a8021862600865d98021828e00861db8021935e008655782cc80270054009c00500272e94009c2cb00272ea4009c29300270c6c009c7bb0027156c009cbbb00270474009c013077d005e00280178006005e14980178596005e5d480178016005e5cf801782ee005e20780178956005e2ad80179766005e08e8bba802b2e8c00ac4b9002b001400acba9002b0b1400ac015002f081c5dd4015800600565d28015975200560058015973e00560bb8015881e0056255801597660056538804e80272ecc009c39d09690016002801397022eea002c015000b0014009c17700272e7c009c17f002705e4009c0170027000c009cba3002714d4009c4b90027118c009cbb1002707fc009cba5002700cc009c01317510056002801582ee00565cf801582fe00560bc8015802e005600180159746005625c801584ba00562d080158b3200565d28015834a00562328015975200565d18015897200561148015804200565d38015863600563dd801588aa00562b98015810e005604c8542800b2ea4002c005002b12e45d14005802a00160648005973a001605f8005973e00160018005802e00165d280058b3200161f780059762001632480058b42001628c8005974600160168005863600163dd800580660016002802f835e00ba002c0bf000b2e7c002c0c9000b2e74002c003000b1664002c3ef000b2ec4002c649000b0fcc002c0c3000b1304002c71f000b0ed4002c7b9000b1edc002c7bb000b0c6c002cba3000b0164002c257000b001401ec5a1007b0db401ec533007b07a401ec49f007b04fc01ec387007b2e9c01ec0ab007b1dc401ec769007b0edc01ec313007b00d401ecbb3007b0cd401ec9af007b028c01ec37d035500d60b1803581c609ea019c7bb00670c6c019cba300670324019cb9d006702fc019cb9f0067000c019c59900670fbc019cbb100671924019c3f300671684019c87b0067015c019c2650067050c017c031079500b65d1802d802a00b6064802d973a00b605f802d973e00b6005802d802e00b65d2802d8a3200b6009802d884a00b610a802d862200b60f9802d8f0a00b6017802d805a00ce0d78033834e00ce0cd8033976600ce03f8033873a12ba016c0c9005b2e74016c0bf005b2e7c016c003005b002c016c599005b0fbc016cbb1005b1924016c5a1005b0db4016c0b9005b0164016c3c9005b14cc016c1e9005b0934016c49f005b00dc016c097005b03f4016c02d00671d5c019c471006704641a2402f974600be10a802f862200be005802f800600be2cc802f87e600be2d0802f86da00be05c802f80b200be1e4802f819200be5ce802f817e00be5cf802f910600be02b802f84ca00be17c802f834e00be041802f86b62eca00ac125002b005c00ac003002b2e9400ac263002b097400ac49f002b168400ac599002b146400ac3e5002b0054017c31b005f1eec017cba3005f00c4017cbb3005f29c4017c02f177500c6155803181c606a200ac003002b146400ac40f002b2e7c00ac1d7002b109400ac015174500be001802f801600be588802f882a00be05780f6802f2e8c00bc017005f2e94017c17f005f05dc017cb9f005f2ea4017c4b9005f154c017c55b005f0084017c31b005f1eec017c031005f2ecc017c11d1775005e5d48017974a005e00b802f8f7600be18d802f897200be0178033873a00ce5d9803394e2013a017c553005f156c017c4b5005d00c61ce8031896a00be1df8bba802f2ea400bc017005f00bc018c207177500be2a9802f8ab600be212835e8043081c5dd40178016005e5d28017973e005e02780178956005e5388bb2802b2e9400ac25d002b069c00ac3ff005d004e1038bba80131394004c073001307dc02040038012000e0098003800600560bc801582ee00560bf8015973e00566248015977600565c380158a1200564248ba88007004c001cba500072e8c001c0150007002c001c00900070fcc001c003002f109c00bc2cb002f11b400bc48b002f122400bcbb3002f0e9c0104015800600562e480158026005600480159722005600a801782f2005e0bb801782fe005e5cf80179892005e5dd801786762ea200ac013002b000c00ac00b002b109c00ac2cb002b005c00acba5002b) (q (ReplayFast.packedGroup 6 0x4e0068013853a004e2a98013884e004e05780138046004e1ea801387ae004a006c2cb0005002e000800b974a002e3a8800b9746002e5ce800b8016003640c800d86d200365cf800d82ee02f2005c00100172e94005c75100172e74005cba30017000c005c427001700b4005c00b001b05dc006c3f5001b02fc006c01d001b0144006c167001b11b4006c473001b084c006c46f001b0794006c117001b0e5c006c00d06ed002e001800b8aa6002e5dd800b9746002e005801f8636007e10a801f81be2ea2005cba500170044005c0030017109c005cb9f00170004005cba3001712e4005c02d001700ac005cbb300172eec005c00700171d44005cb9d00171d4c005c01f001706bc005c0250017137c005c4e50017049c005cba700172144005c37f00170514005cbb10017002c0174025973e00965d18025803200960f08025804a00c602f803187e61662017cba7005f2ea4017c1d3005f1f04017c843005f043c0f4402d8596000a015c4b3005713a4015c01908dd008e0a7802397aa008a00fc7eb0001000e001801f974612e2001c003003f2e045dd4003974a000e001801f9746007e0bb801f8002007e1fa801f8956007e009801f9766007e09c801f94e2007e179801f82d6007e297801f9762007e00f802b805a00ae085802b852a00ae281802b973a00ae3a8802b8cd200ae450802b87fa00ae262802b81b600ae1d9802b831600ae015802f825a00be0f6802f820206da016c001005b206c016cba3005b001c016c0b7005b005c016c46f0781007e001801f87ea007e0bb801f88e6007e05f801f8002007e207801f8ab2007e129801f829e007e5d4801f80ca007e016811080072ea4001cba500070004001cb9f00072064001c003003f004c00fc01f177500b6000802d903200b6009802d803e2eea001c00100072e7c001c81900072e94001cba30007001c001c3f300070fbc001cbb10007000c016cbbb003f2e0400fc52d003f212400fc11d003f0abc00fc413003f080c00fcbb3003f0e7422a4003973e000e40c8003803e000e2608003889a000e18d8003842a000a015c445005701bc0c94025973e009602f802580a60172011c14d0047052c011c41701950036015800d801a0ad200ecba3003b06bc00ec751003b04bc1084017973a005e3a880178cd2090a008c011174900565cf80158872005621e801586a20072002cbb3000b269c002c00516b500460008011802200565d18015903200565cf8015903600561b4801582ee005600b801584b600565dd8015800200565d180159032005605e8015973a00563a8801594ca005600a80238f76008e011802588ae066a011c55b00472994011cb930047078c5d440118f7600465c9801183060042010cb9f00431304010c0f90043041c010c9690043118c010c0e700430b4c28e4011974600460118011804200460088025973e009605e8025817e00965c98025888e00965ce8025800200963a88025802a009653280258f7600961a9802580fe066a008c01500232e4c008c011004b054c012c725004b0a84012c379004b085418840118002004601180118042004600a801194ca00463dd801197260046223801188e6004625c8011975200460128011835e00463a88011973a0046016801188da00462398011807200460648010805b0bb45dd4025804a00b603f819a804b0004012c353004b0534012c25b004b01b40904011897200460a78011802200961a98025804a00b603c802d842a00b60ea802d842200b6188802d806e1042011cba30047008c016c3f5173d008e5d48023804600b603a8bba80470004011cba900470084011c01500472994011c7bb00472e4c011c447004700b4011c75300471d44011cb9d004700bc011c0310047226c011c71f00471c8c011c023006703241a9402387de008e5d8802380fe008e03e802385aa008e5d980238f06008e15e802382a2008e49180239456008e1c2802380460ee2018c37900630854188402f972600be5d4802f8f7600be1768bba805b0084016cb93005b111c016c015005b2994016c7bb005b00b4017c19b005f0414017c07f005f2ecc017c39d095d00b6000802d800e00b6010802d8fde00b65d4802d94ca00b63dd802d972600b6101802d90421402010c00100432ea4010c7bb00432e4c010c51902bd005e25c840e802b005400bc01700430fd45cf4017858a005e5c980178f76005e5d4805a802b2e8c00ac017002b2ec400ac01500430e7c010cba90041008e3228108802f005c011cba900431eec010cb9300430b1402d40178f76005e0008017802a005e05e8017973a005e3a8801794ca005e10c80179726005e16e80179752005e09b80178046005e51580179542005e1a48bba802b1eec00acb93002b000400acbfd002b0a0400ac819002b05dc5cf40138ab6004e5538598801726bc113400582b60eba000cba3000300fc000c00500030b14000cba900030004005c015001705dc005cb9f0007016c00b4001800a00060098001849600060d78001858a000677280019d5a000673580019c3200065d28001975200061658001800600068388001801600067fb8001863600062858001852600063dd80018f6e00063dc8001973a0006207800180b200062cc80018b4200068248001974600065cf80019a7a00061f9800187ca) (ReplayFast.packedGroup 5 0x2622680098012002e1d28bb0800b2e8c002cba5000b000c002cb9f000b1c94002c001000b001c002cb95000b0044002c29d000b0014005c2cf00172ecc005c00b001b08bc006c981001b2ec4006c00d001f0e6c007cb9d001f12d4007c751001f08ac007c0210fdd002e001800b972a002e000800b859e002e5d9800b973e002e008800b853a002e5d1800b8e4a002e003800b8982002e02f800b8422002e004800b8736002a006cbb1001b014c006c31705c500160008005800600160088005973e001600380058e4a001614e8005954e00162ad8005974600165cf8005800a00362cc800d80be0036108800d88ce0022005c44d176100262a080098a8600260468238800b08bc002c981000b03c42cc4003800600165c08bba8007000c002c427000b0004002c00500132064004c81b0013203c004c36900132e7c004cba300132e9c004c177001312e4004c027001311cc004c3d300131544004cbbb00130db4004c0150013006c5d44005800600162a9800580060016004800582ee00162558005976600165d2800594e200162138005801e00161f48005801a00161fa800588da00161d5800582de00165d880058016001600080058026001605f8005974600160138005817a00161a78005807600165ce80058a0600161d98005914200161fe80058d2a001634f8005800a005e26280178326005e0968017945a005e03384f880270004009caa70027009c5d1400f8596000a006c003001b0024006c177001b12ac006cbb3001b05bc006cbb1001b002c006c001001b001c006c00d001f2e94007ca71001f005c007c04d0301003616580028013002c004c0030013109c004cb9f0013154c004c009001b09d4006c2cb001b0034007c019001f11bc5d1400d8636003a004cb9f00130044004c00100132e94004c29d0013002c004c0030013001c004c5530013109c004c4b300132ecc004c00d00132e8c004cbbb0013004c004c7ef0013127c004c01d0013005c004cbb100130fbc004c2b700130514004c48500130a94004c5a5001305e4004c36d0013131c004c009174d004e00180138022004e5cf80138002004e5d28013853a004e25980139766004e00380138aa6004e55380138026007e00b801f9762007e1f7859880270004009caa700272e8c009c00d00272e7c009c01100270a74009c0030027001c009c5530027109c009c013003f2e9c00fc599003f144c00fc3f3003f15cc00fc1d5003f06d400fc1c5003f177400fc019003f152400fc05f003f027c01440139776004e00080138026007e428837e803b032400ec1a304d1004e00180139672004e0008013954e))) (q (ReplayFast.packedGroup 3 0x2e8c003c4b9000f156c2074005974600160018005972a001600280078636001e10a80078406001e5d48518800b000c002c005000f001c004cba900132e94004c2af00132e54004cbbb00132c44004c52d0013011c1f040079752001e0088007974a001e00280079746001e25c80078006001e5ca80079776001e5888007808e001e24e8bb2800b2e8c002c005000f0004003c55b000f2a9c0134005800600165cf80058e4a00165ca8005800a001e2378ba2800b0014003c003000f2e7c003c725000f0004003c00700130044004c29d00130024005c9830017154c2314009974600265cf80098982002602f80098422) (q (ReplayFast.packedGroup 2 0xe40d80039746000e25c80038006001e00380098aa61662003c001000f0da400240039776000e00380038002000e0018009972a00265d48009962200264248009880a00265ab8009935600265d280098826002652d800994d6002617f800984a205a2003c005000f0004003c81b000f2064003cb9f000f) (ReplayFast.packedGroup 1 0x2e84000c00100072eac001c003000b0014003c17f060d001600080059756001610a8ba280070004001c2c5175500060008003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000100001001000000142020002000000000520100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000100001001000000142020002000000000520100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000100001001000000142020002000000000520100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 56, 58, 97, 113, 121, 126, 128, 156, 168, 188, 253] 0x2000000000000000100001001000000142020002000000000520100000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 63 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
