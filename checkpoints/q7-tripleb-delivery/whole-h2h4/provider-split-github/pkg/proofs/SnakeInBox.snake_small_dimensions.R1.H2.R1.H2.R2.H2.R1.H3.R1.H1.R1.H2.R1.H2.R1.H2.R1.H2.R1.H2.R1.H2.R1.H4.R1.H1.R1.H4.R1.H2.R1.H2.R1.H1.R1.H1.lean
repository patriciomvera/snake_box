import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10de14426)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e27c4781f) (leaf 0x159eac556))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf7de825a)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x128e4a276)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x129822)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13783e)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xde13c1780f)) (.fork (leaf 0x1171a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1035ff260)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x122814)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x136e6627e)) (leaf 0x1de3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 38 4 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x10c16f) (leaf 0x113e2026a)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x79072)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfe5f525e)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc7d8830e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x130e5a27a)) (leaf 0x3d03e0780e91c832054068))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12b8a6)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb7d68236)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12163b272)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10960b264)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x124818)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x13b66f4dc)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 6 (by decide))⟩,(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(prev h 39 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe05b924c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b45282d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x110e1a268)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x5602c)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc4581300)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x12ce52278)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12a8a4)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x11a804)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1388c0)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x123816)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x16224446889) (leaf 0x140850)) (leaf 0x1f63ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe5dc4250)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13683c)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1005f93f0)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x133e604be)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63cc758db)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf3de0258)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x125643274)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x133836)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x12589a)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x13e675282)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdf5b724c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1348b8)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12e82c)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13c848)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea5cd252)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb1d5c2b6)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11b62f26e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x131832)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x14224447889) (leaf 0x137e6827e)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e2744d893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe45c124e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x114e2226a)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd619431823) (leaf 0xff5f73ec)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc9d8c240)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x132e5e27c)) (leaf 0x1de3b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf1ddc256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb9d6c236)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x12363f272)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22c454889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10a60d264)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd8daa248)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x1418d2)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 3 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12781e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x111e1c268)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x6604c)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc658523e)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x13d8ca)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee5d5254)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb5d64234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11f637270)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x15229c52889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10760740c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd55a3246)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x13a66d4d8)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe75c7250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762744c)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1025fd260)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xcdd94242)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x134e624c2)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf5de4258)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x11d88a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x126e46274)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xdc5b124a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x142854)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12681c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x10e615428)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf8dea25a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11e80c)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x13224444809) (leaf 0x129e4c276)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe95cb252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a62d26e)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda19431845) (leaf 0x103e00260)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xd0d9a244)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x10d18f) (leaf 0x13766727e)) (leaf 0x1de3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(inc h 38 5 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2c45782f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x11462126a)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfedf63ea)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x120810)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13e84c)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf0dda256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb8d6a236)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x12263d272)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xd7da8248)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be704de)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1422644b889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe0dba24c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15687c))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11161b268)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x5a034)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfbdf03de)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11f80e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x15623445883) (leaf 0x12de54278)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xb4d62234)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11e635270)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x106e06262)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd45a1246)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x16228448889) (leaf 0x139e6c280)) (leaf 0x1f63ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe65c5388)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1de2fc5782f) (leaf 0x63e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x116e2626c)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1308b0)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x1346614c0)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf4de2258)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xdbdb024a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x13f677282)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x110619268)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfadee25c)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc357f2fc)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x19226444809) (leaf 0x12be50278)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeb5cf252)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x11c63126e)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105603262)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xd259d338)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13866927e)) (leaf 0x1d638c6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 7 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429813) (leaf 0x128820)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b9))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x11562326a)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0xe619431823) (leaf 0xffdf83ee)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x13365f4bc)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c4781f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12c828)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbbd702de)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ae0e264)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x13de74282)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 3 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1358ba)) (leaf 0x3b03e0700d91a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x6a054)) (.fork (leaf 0x1c22844f899) (leaf 0x14b866))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12f82e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc758723e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x12fe5827a)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xeedd63aa)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xb6d66234)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x139842)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x1722a453889) (leaf 0x150870))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4346)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x13625449883) (leaf 0x13ae6e4da)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11862926c)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19222424809)) (.fork (leaf 0x16a2b452825) (leaf 0x14d86a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x102dfe260)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xced96242)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13f8ce)) (leaf 0x1f63bc758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12d8aa)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xbfd782ee)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13b8c6)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdcdb224a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3283505a09812a24842014) (leaf 0x140e7a284)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 41 3 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdd5b3364)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf85e925a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc157b2f4)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12964b276)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1298a2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc758e3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1378be)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1035ff3fc)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x122894)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x136e664ca)) (leaf 0x1de3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22844c889) (leaf 0x144858))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe35bf37c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc558a7) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x113e2043e)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfedf625e)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc8589310)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x13165b27a)) (leaf 0x1101e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf05d9256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb8569236)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x121e3c272)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a452889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10960b414)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x124898)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x13be70280)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2c45682d) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5702e)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc4d82302)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x13623445883) (leaf 0x12d653278)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xecdd2254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb4561234)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x11de34270)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x106605262)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x123896)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1408d0)) (leaf 0x1f63ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762744d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2bf))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x130830)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x13466127c)) (leaf 0x1f63b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e27c4d897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf45e1258)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x125643484)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1338b6)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xdb5af24a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x13ee76282)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x10fe18268)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x85)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12e8ac)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13c8c8)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeadce252)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb255d2b8)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11be3026e)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1318b2)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xd1d9c336)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x16224447889) (leaf 0x137e684ce)) (leaf 0x1f63ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe45c1380)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2b7))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe619431843) (leaf 0xffdf825e)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13365f27c)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1be2844f88f) (leaf 0x148860))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf25dd256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba56d236)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x13a844)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10a60d418)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x13d673282)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c436)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x6704e)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc6d8623e)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x12f65727a)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xee5d53a8)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb6565234)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11fe38270)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x132834)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xd5da4246)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x13ae6e280)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe75c738c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x117e2826c)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1025fd3f8)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xce595242)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13f84e)) (leaf 0x1f63bc758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d82a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbf57723a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13b846)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10d613266)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x1428d4)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [119, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdedb624c)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x134838)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf95eb25a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11e88c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x12a64d276)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe9dcc252)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb155b2b4)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11ae2e26e)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x103e003fe)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xd159b244)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1376674cc)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe3dc037e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc4782f) (leaf 0x2b3))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x114621440)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f725e)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x120890)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13e8cc)) (leaf 0x1f63bc768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e2844f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf15db256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb956b236)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x122e3e272)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x109e0c416)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd85a9248)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x141852)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe0dba372)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b434)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x5b036)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xfc5f13e0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11f88e)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13d84a)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xeddd4254)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb5563234)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x11ee36270)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x107607262)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xd4da2246)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x13a66d280)) (leaf 0x1d632c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe6dc6250)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac6d8cb)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x11762726c)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x101dfc260)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcd593242)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x134e6227c)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf55e3258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10ce12266)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x13f6774ec)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 7 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63d479873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x143856))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdfdb836e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622b45582d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x110619430)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc3d802fe)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x12c651278)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12a824)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xb355f2bc)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x138840)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x105e04262)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14224446889) (leaf 0x1386694d0)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1288a0)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x115623444)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1005f925e)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x133e6027c)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12c8a8)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbc5712e0)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x124e42274)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10ae0e41a)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x12581a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x13de744e6)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11361f26a)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x72064)) (.fork (leaf 0x1822844f891) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12f8ae)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc758730c)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023e4748b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12b826)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x11b806)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1398c2)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x108e0a264)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd65a5348)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x13b66f280)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xba15422815) (leaf 0xe7dc838e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3ac738e3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x118e2a26c)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13a2340e80d)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x102dfe3fa)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x13e23c4580f) (leaf 0x13666527e)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf75e725a)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc05792f0)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x128649276)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x117195) (leaf 0x14167b284)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 3 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(bitC h 9 1 5 (by decide)),(inc h 41 4 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9437c4505912e213c2de45038712160c25c84b2829f05340a1814b029e225c1be88550b7a0004268837e8a0315742b184de89ff0e2425c84f7096513ce1c48143029e225c26884b289e3195437944ef8df624cc37c44ed8e0a210437a44eb8236224a274c6030c1622b2273c7650ece0dfa157c2af09cb0d8419c436386c6216444b44df8e06137a271c22f04620df2270c4d90dae137e383838289bb20e4418834089b71abc359837e89b32274369832d0dad135e113822306f91356116822b06f9134e6928d3487f70fec5b444cf87f62d9a266c3fb16c913261fd8b62898f0fec5b04399873229e2261c39914ed13061cc8a74897f0e6453944b1873229c21e0c3c114d512be1e08a68895b0f0453344ab87822992250c3c114c50f1e1e38a4c893f0f1c525449d878e292224dc3c7148d11ce1e38a44884b002c51e442387a227aa210c3d113d1107e1e889e6883b0f444f2441b877a27221e4c3c9137110661e489b687970f2c4d543d3879626a21dcc99b07a60ee44c6441787a6262220ac88b0c910ff644583fc8787223c1e1441396f6195c5be43fb96ba00045af43f9949e12f452843e38b9617342e785d107061a8c35388ac87c3045c44943df912600dc44d43dd8092010a1ecc7690ed60dfa1ebc9c113860f361fc8894878f29041c48a428783297c53080bb912602ec26b88968777293c46c8a50873b29ec53e839b81be224a1ccca6d071a29ba0afca2f145a234c502408d811a2862005c00b145228641cb800b079e0f44514815f13b627ac4fe800b07a20ef4514815f145628445098a0513f227a41eb89d8872f27bc46889f082bf28644e888c713a5002e1ec815f07a227b41e789df079a273c1e489bf07360e641ce83bb07820e5c0058d331a62253a005c00b12b90e5e1cb896a87830f044ba43bb8776260a1cec39d13250e661cc89a287370f1c4d8415f87a20f3c1de83c90796280450189f113d6276c4ee89d3139626e44d583dd07720e6c4c5898d130e25ec0af897887bb266c238899687b30f441e783bd142a285c50283d513fa27ac4ee83d79392270446289c287ab28144f788cd13e10f4e1e98977070a25e21e9c39b12f50f464f0838b13c50f3e1de83cd13990ef61e783d1077a0ee41cd899d133e265c4c5898d130e25ec0ae897887a30f2c4d643cf879226ea1e6c3cd07960f1c4d743cd879226f21e5c9a50006269a1e4c9b3070e26d21e3c399077a26821ccc39d073226421cec3bb073a26021ddc3c1077625ca1e0c3c1078e34c4697894c878f002c4ad43c1872e25a21dec3990772263a1ccc39d073225fa1cec3bb073a25c21ddc3bb077a34bc696894a877b002c4ac43bb872e259a1dcc399073625f21ccc39d073225ba1cec39d077234b469589488773002c4ab439d872e25921cdc39912da0e6c1ce8d291a4e25121cec00b12a50e6e1cb896087330e641cd8d2b1a52251a1cdc00b12a90e664b18397911a257a005c88912a10026004890700150e56004890500150e4e004890300150e46004890100150e3e00488fb0015001e00488f10015001600288bd000d0e3600288bb000d0e2e00288b9000d000e00288b7000d000600088b500050e2600088b300050e1e00088b100050e1600088af00050e0e447888b11510e064468889114d0dfe445888f11490df6444888d11450dee430800a86f3217c005437590ba002a1b9c85b00150dc6403800a86df1d64005436b8eae002a1b4c75500150d9e335800686cb19a4003434d8cce001a197c665000d0cb633180068653198400343278cbe001a192c65d000d0c8e32d800686431964003431f8c76000a18ac63900050c0e31b800285fb18d400142f78c62002a17ac62f00150bce2758006857f13a4003429989ce001a14bc4e5000d0a56271800685271384003428789be001a140c4dd000d09a626d800684cb13640034241895e000a11cc4ad000508de255800283eb109400341f38846001a0f8c421000d07be20f800683db107400341eb8836001a0ebc419000d075620b800683a7105400341d18826001a0e6c3d9000d072e1eb800683930f5400341c787a6001a0e2c3d1000d070e1e7800683770f3400341ab8796001a0d1c3c9000d060e1e3800682f30e7400141758736000a0b6c399000505a61cb800282c30e54001415f8726000a0aec3910005055e003838f00090556003838d0009054e003838b000905460038389000904f60038387000904ee0038385000904e60018383000104de001838100010456001837f0001044e001837d00010446001837b0001040e0018379000103fe1b8800881d30da400440e786520022072c3270011038e192800881ab0a6400440d383ea0012066c1f3000902f60f88004813f07bc002409d83da001204dc1eb000902660eb8000812b0754000408f83a60002041c1d1000101fe0e6800880fb0724004405d817a001202dc09f0001016604e800080af026c000405581320002029c05d0009013602d800480830164002403f80ae001201ec055000900ee029800480670104000402d807e0002011c03d000900860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x145628a88908a3b1474448468f8d1e226228bc51711211a463488898903f0e5444146958d2a226210cc2191135084e109889a903b208445047f7904a22822d6c009110d127640e88a0883f16b444a43e5904e22821e5c82311410ed640f88a086770cec4504397870e0f921bbc00906ed00ae0158899076a2242032c49d00ca28dc5168499145d01963fb841f14320e5c20f8a190fee01941e58a0b13e6107408b83d708320f4c3cb8417130a22fc4c34397940a28241cb83ca80cb27bc03289f09037308c3328c24820b0414448420183f208041be406f80e601bc1be48158bfa0fdc22d480b85061ccc13748079126036405983e0900b0ec42dd4803912602bc092812090030aa41be47ff80120dda3fec7e1126a1f623cbc7971331107e20f8a2086a30d4467c47fb86a233da3fbc41f14450f5e1eb89c4822f045c4ea47f18fea1f82349c69311311fb644a85cf0b611f2666987fd19a91f1e58385d316111c26611870918491ee600283808f672d0c0da8b408f632c5458b8b0716122bec4768af28b7b16f444b47a584d6232c13a411f823e224a3ccc82f105622b2313c7050e0222b2272c6b10d6a118e27288a0889709e41448274884b225c207850488370c4c06382f8882319dc1d4869087ab13dc27e837e836b06d4313889687a3066c0c643cf833606341e3c14d02960df2147c28d051e0f062078482877b0954384889c842f085c44d43bb8a1614341bf439f870a0e7a04ac05b012a0df21ccc897099617342e0408d97a208845e9400b87761e641cc83c1079229741e3841b0822002c1de83cf07a228f45168a3f13de0f5404689f1145e112c4e1408d9392277404689f1145e118c4e9408d93d627644f489ff142202345124411882227e4212815f1419106e212815f08362844513800b147d1e661ce8a8687772a6c54c879915120eec54547998792296425784c3093f0e7454243c9893e1e6420f8a270792106c50947999476107c5108a19147228bc46a8a2c883f0f245078a0d07aa0f2e1dc89f487930ee420889fa8773107c3cc87a507920f2c3cb83b88f4b0f5c4e34799822e275a3cbc89b1126265c01c89948f272d3c0038b508f1f2e240028b8a8ee7226c5cb81ff17311db662e875318bd1536664868919950d4644f854d19ea0d44679454d8a9a2282211cd15072a345a210cd1d0012347a20dc41113fe108c08b83cf13b51046210841107ae106a208c11713b1046e0588125023d045e4e8841113a50176449811700ba046a3b3c38b07011d9644c86930d320ebc19083828eb3077c122475786ca0e0a3aac5b311291d3e65682e7195d1cf621583a5073d1c56214842b06fd1c4644a828104ca16ba381c1cd07051b46368889c8b5716ac44a416b82d6225a1a8c351113d0cfe19f88a08de32284425875d1039146628c88908da7121c36986e589260e0a371c89f06020a9c16546db859a0b8617082e307010aee15d82b906f91aae35086ab07051b4e24381d309051a8e0c6819511de17da34dc6d311391a361a782a50689075e37e81d70de50fa644e838307d2137c36c46898fe22262343c1b70d03030c0c741e3913a09641a981e3048519ee1f684568acf159c2b188ac8cdf15942b588ac813b224c44d85e3062615441098117013a19ae02e83808cd319bc1bf4667885e1cc22a6ccf319ea1534419889c8ccb1c6438983828cc719c43b487da8cc3236c08e465f8f221e5c456465d88a6207232dc7610ebe0dfa10ac2151135196655c8ace8c93212c3628655063f1bf448c86f686072264181831f0d21190632a863685d30ba4455463b9126048446e84ea8ab7156c448453b848214ea315c69d0c5518e638888ac88e31194238845e8c6f212c27387868c6b33741c88cde8c630e4c455452591d206320ebc1d70a4914f60d7853c8c5f32b4657879d0f3e0e0a315c4970eb518a61c186450db5188e3a684ee8c3f09bc47b826a8c3b2fd4605461998d60e3c63645df99fe177a30bc8f90681171e2e388968c0f0a9419d45e5857e09a43c445e391360c4c10a45e18d7e1b2413545d58b3e17543c445498a9234222efc5491a0d154e2a9889c8bb7211441d88ac8baf194c29345d591320cbc1b2868e8b77180421684588b3f226419083230d1d163e44886010b1d16660f1889e8b271d7442684cb0f05163e27d8293912214641498516857f0afc448452983de14a22adc299052a1452294c529070509a613488908ab310a41f242bf857e0a5c28a455791360c4c10b45558e921ce413645378a5614dc2994529913214a41a6868e8aa70924479824a8a5307bc294455191260c4c275454f8fbe250c3ee42e5995a0b94657454d99e60d5c67a454b8e2a22b22a4cd0307263412134c26504d2145229cc5930b220dfa229c6c70a71114622884530911151e43588868a8b120c48e84848a87163c2c6837e8a83180421684568a7f10d422b453d8286062a295c7390a5514ee11b85168a731b141bf41218242224a29bc609112914d60f88295070514ce22b891d08a914c63a4873904dd14be0f983828a5b0b3c47982d08a571d0c3a4889d044a09b2294c32d0705149e37d893d0de914961b3838289c3138444e4523851a226a289c8910c0213ec284433d867a2282288c6430d21142644883b10fde145a283c89301720c3c1f043258de6) (ReplayFast.packedGroup 6 0x6640d4818e907306640d3819086af20e41ab889c9227072c0e38458921f107c0f6875491bb12441f8845a82b3237444b406982b2056c1f0406780ce01a41be49078996171246dc14311b524163f387e29207224408388d7021924061d3839e89f313e427a837e91f70ea41cf48f985460a841be48f7816a208a0f8c1d503e21222479c3f30922116a478c5fb11df13ec2fb48e7913a0fd42d881f50dad237620185cf0b8f171c49385c291b701ac43f4661912619842754801854e200246cc84d112d06b60d681bf115523560138069018a0092053c0a70215234e2fb81430c36225a468c149028e0df2467c1df03b123360598822856f0adc15a837c919704940948380918f0ab4441c34f068921fe0d7819b018606521abc357113d081621e83968407080c102837c90f715dc44a473b8e762262323c64711311a86350889890f3323464f44c198fe314c260485d985230f242dcbff183121265ff8c12908f2f5c5f6484597562f023c9cbab178d1dce3c98772907f2c34590483d961a2c9a41dc62d15ed20ce5708af6904f2b8457e44b189622b3a1cec39d15511fce5478aa88f670e7455147a3951e2a8a3c7c4c710ba30fa263c4c710b630aa263c49b1092305224dc49b108e300224dc417108a2fba20bc4170f662f6220bc4130f1e2f0a209c413082e126c2638b728827104c5d644178f2e105c41f8b388f2f1c7c41e8b228e3f18d441d8b0e8c6b18b44198af88c5b18b44138ae28c5b12c43cb8ad0896312842588aba89430e742508aa487bb0e1c00984d507b90e76239839d152118ae39f838f0c55156636383eb070e16142058558872b182c1ca87410fe620dc44143ff8c5a0ffa2b7c87b0f45153643d871e89a721e42b743b9877221fa1e9c3b9143a0f4c31a8a3488e70ee423984d3143d0d462a6835090c71534431485f90be218a462ccab197522fe6548cba917b32ac65c48bb995232e245ccc87193522de6438c98916b312426648b3984230da458cc1f186d22be6108c349153307c61a48a797ea3032452cbcd17c5228e5e78be4911f12fc5db43fb965a0fea446cb2f07f5222e5828b1891132c0c58c4887960a2c6a442cad715d9002e0058ac69103002c562487f943a11ca1dcc87f077227da43fc9f31415108668684208987342c21044af9a1a344224fcd0b1a2101960328aac87af0194555400b80ca002c55843c987ae2a4a032c87f093e130c25780650792296a43fc3d7152d21f61eb8a948843343c21045499a0215221a8ccf106a1218e67783508ff733b43fd486199d61fea2a6ccc70a99217e662854c8cf3330c33c476d998219e2267ccbf099d133662d84cc89933164264461998ae18643b68c648c331864639485d984e216e608884997fa211e5f5884597aa1ece5df878f88262ea225fcb79097d12b65bb84ac89572dd4255477396e2126a209c4c70ee61e3c5b7841316fd1e3e3c78b8c8ee71dcc5cd43fb967e0fea20ecb3d0839106659d84188f272cdc20b44c7907e131c3c98b350f662d123c9c79316a520fe58f883d961620ee57a883395be209e5668797956e12c655084a1873a2a32239ca3307a50e7631a839d096212845298a3108e50e761ce8a7e8c6b286c269c9f3140d045e4c381168847261408b442189a610842118d1a8843108469144d389a618d42118d188c6b1084690454d8c6a336c2a68cd08c6b18d467246798cf233642a68cce8cf318d467144cf899e335c2a68ccc899f18d467044cd899a1db463444cd8c3231da264c4c90eda319a264c61918e91306260876d18c5130630c8c70897f12fc2608413170d13063c78b94897f1dcc5d144ad895a12fc2098b84897f1e3c5c944ad8ee62e82255c4ab095a104c5c144ad8f1e2e42255c773173d126e24d84ab08262e02255c78f171d126e3b98b9c87f70fec24d87b31699126e3c98b5a883b133c20e87b3169510763c98b588833133420c87b3169110663c98b56882f132420b87b3168d105e3c98b5487af0f5c260806514ae12b21ebc39d15050f4e1e984bf0956126c52a43d3873a2a0208bc41d022e0f5c20c83d3082e1e5a291c6730cf2148c13540a18712036405980a08fd30e5443288828e431d4c390827080bf0e2415180a50141010e1c3805f00a2010a39ec3850e79151e1c480d7016a0282004c0090a8d19ee219867a8c670e1c2ac45b58fd21fd43ef42af855e22822d9c4591226117a171c18d11c6064205fc8950b6a24542d940b1871a0b8c0588125014e02fa29dc53b112114b6296889e86830d044504339867222821a1c343114117162e288968b83170444b45b18b6222522d7c5af1129170e2e188968b7f16fc44b4007800e18ca28fc51f11210916122889c8c7b000431e480987222022412c39310c519b6002866c86db0e541b644278716109a36cc6d911391b5636a889c83b300040ec46d78dae22721edc00307b51d6e1c7875a8d331a6444c46978d2e2262165c2cb113d208e1c480a08487090c44e4247848e2272124c24911390936126889c85370e3c14d424b84962272410c387008500961c28024823b047444942d385a6227a164c2c9113d0b3e167889e859b0b3444f42d185a2227a195c3910655046608c8892821b04344484107820e2242084c1091121042e085889089670e2425941cf800e073a28dc51b1121))) (q (ReplayFast.packedGroup 6 0x115a523c57f106220a2522c0030705290e32a863c81c70c4c44d40d581aa038c455473b8e761ccc1224a41836a171251fc6530ded28f60de83e09477212c414410991220424054c0a9113d28e613f822912d128de34c894b069a0e0a21fc43f124d15e62bc8145112d2706426849c861301ac4e042fb85f60c22372c4910dc9121e2438917091502b605688228c0f22841a78606807300e444d4a358862116a508c4d712f9278e03f807d09d526c639f8747115925ce44e883113c51f2644f87c913610f261fc8a9f1126224454589a907922a9c55e48b58f9225ca260ca111169108e2118a110981133e3e484ce8c33284430c487d87f221f23b9c9710ee5104e1fc8971022e104c5e344ab92e212aa38fc3f9022e1c7c59344ad92e212b2447c971111d0f5e1fc83d694670fe41e4439d822e0fe41ce406587f2019224dc11712e20fe424d8c1290770fe408b883a8c6b0fe408b8634882f045c1fc8971082e2fb23d9c11707f21eca3cbc3f9022e1e5a518c11707f21c7c59044b187f2045c25844a187f2045c250447387f2045c239415f87f2045c0af462d87f2045c3168afc910b002c442485f8f92217a1a8c7c906a1218e3e488628cf31f2433c476d8f921db245cc423117122de21188b68993284426444cd9422312c2664a2f8846320a516c423190928ae219843706fd191e3a3881e8b33191c2cc889c926310cc21b83d88dab035c06d837c8d7322741bf86b90c861a6a2eec7b115b62b922ecc5dd0bb20e0a35dc6d512621b5a35cc6b90d760dfa514c30f016a0f82513c87305c52896450858b109e12724f8ca2f093228b24f7c9ef086227c2511c0dd144306bc0c94a1f91220e9450ec6090a2d0e8608b83f909622a7a1cfc3b707420e7a50dcbbd17c2285e5e28a15974a2eba509cbdd174a2112507c54910c2177c50745bf8b7e24b42de45798af222524bdc7ef12f5100e2e784030b81283613a896903ee019a440c5fb1129002e1fc888114262a744c78a0d0015284e1eb800a931f26a4544442398f21d8c63d43f9913e293c528842307f22252211c0a91121045e44c81170766108a4b8c971131e2272508cc4f0e923132507cd13084128361e48064928f251c44e4409887e10241cb4a0b80c206dc4c9432991320ea420883290d2528260688a07861a0be2501c06b12f92806191834d0df527fe19683210df51eb606e80df0fb5029e09280a68d0f018434347a78f5a1e9c3c649fd909a1d7441446518c7e194431e49c5938a1e2a4fdc27f04ed110e21f844306fd27e61a683230de927de1bf865b09a213fa4abc957112d21664278859068527d6448837f07aa12e40e24027804e00920e4c1ab039212124f9c4b90a2d257624481a309050c9e193895c93db2284427894293d7124c1d6894913d3244422c495b912e100c4ad49e7892a125c45649e591321a7c3f3869893c7227432383f70d35278624884030911277e18782f893bb102431949db8c120ec429947cf8faa1f3c24e4605892a181422f49d991220ec43f783d50525275e0ef89ca93ab1a4c194869093a70ecc1d88025019e22424e8c893006a224c18c80b901b60f824e7c60f0c12063c0618890939b077c44f4295883e0a542d849cb83ce07624e4c34d06461bda3a4c7491131271e0e581c708a915162078544938b0c9c3c149c3868e0d124e0c19b01a2063a4dfc897109a241a4c3c9870d3126f620785c89377086c1c049b986c20d12022c04f008926de17d88aa92ff06bc4bf49b5909e26ce20786f29363329c4628973135f32d465b82e5193a32824d6cca1196104ce55981331569248654f87a28b5f0d541b643d3912a16bc49085b087730c8434a415f8772057c1e949ab9566158455a49a9956604b455a402991220e0446580291205269e26f831f09de194c202838292a30ebc4a88962934b224425d85610a39268e38384050df1268624f84c2933f2b74572499d836e063a4cdc5c3050216f24ccc7ef0fb5265e0fe81f706f9265609f814106f9264e0cd80c3031d26465fd8c02931f2dac2cc8b6c92e32dac3238b6c85bf0b7c4b8498d960e1764584498b833e066445544b5896a12ca4c4c84f081e109414085c292870f2c4a1881c9307172c4c14987921a1a5a483c8970b9a241a4c2c2970ea9260e2e888ac9303306c6184045808a20824bfc0dd0315235601a88d483d307a40ec49798386060c24241a1912225e40d0497d84fe09b20e2c517038a14724bdc3d50fb525e6490851892ef329465a4975851a1e921dec3bd070125ce42f876d0a92218424f85df098525c616e88aa92df06ec0e584848d0f066c343496d8b9e0e0a4b5c1fd03ee0f1a4b4c27111ea09b24b3cae515f5146e2b485148343145428d81a10736063a4b1c899075e258a4b2c7ef0d25258e3f789618d2624c434a495f87de0e5a4aec3670df514be20786f9064a14bc244495b8b9e170a4acc265017d255e2e784070b85244e44c83ad0d26244c0e5891108b925561f5839691c3062c470819092a70ebc3498951839a14621d1c3a3073d253e17982870b8925362468919090d252e34881c70d3118a644e84e109be0fd43144949875a124c22e494789be0e0c32286d8928b1244202848892530c0420d492788160e5a184c30905f1248e3a183b112452496249853492470fdc30484569237) (q (ReplayFast.packedGroup 6 0x23f645088fd06712d3e44c8743169d2d9652b8ca4907f20fc3b94b63960e05bc58441b1836201d4470493b851a018c13746f78dee24ec37a4b6191360c4c0fd821296bf1ce43a48274894327bc50c89f1094111ce4f78472965b2b9c57d8b2c96bb0f3422d4b5b945e2f22368c89d0e860fdc3684b59869e0a9430388eb068517ce2f98b1c96af19c433b837e91fb23f419f4b558af615f41bf447393e211ca5a9c753081e149a5a8c57906752d3e1d38696969b1f8449b87de856f0adc2a349338a1612ca3c4c78912661e2a5a5c0d901c2138a5a4c28904f609ba5a3c41916222c92039c07309390106122804104992d1644e83f7168502de05b805e88332bf420c44bf95fa12fa3b9cafd0ee5107657e841c911b2bf444643fb95fa0fea20bcafd082d2d0e44e88310d3501ce49783e4806306bc0c5402580e600c401242db81720b6a5a0c03907c12cfe01a89d2967b213426889c496772264344830113aa0ec44484b3992fe225a59bc8a110621ac440e4b359796286a084c4b902112cce45088750d7e1272598c42d0bfa17da4cfcb150f621f1c4cf4a41831e149452045d98bb22252464ca23119225fa597cab30ad22ad2596cb1315b620ca593cafd193a209c5888b2508322ebc5e28bdb17e2300c60b8c2d14de1e3c65288c5106620fc3b98845108e212442e8c93194232dc3b683510a9226842ef87fb099e24366598c8b10f123de6568caf0f3e23da046cbd117a602344dd451f8a3e243428e40a981522252591c15102aa251a590c00507051bf626f86fd080e13ba58fc0170022138a58dc0df0a792c662c1858506fd26b664889ac961f2f443558bd2961b13442594b0b89a212ca53ac68914ea1f6a4fec57713f90bbe18e82ef0fc12c1645086c909392c0e1ab834f0fed242644981af01ba141a159c2b3121223ca253c4a9075a1152251c4a3094e18ba421c897108617442e04afd9666183c598406580ca2a7c55348f7995a23dc657431d863a226a57cc43712012bde10d889a95eb02ec52a4aed881e2572571c43d08820dfa095c89b006e0a3410941278256049c45543ed87da0e5a570c6f312721bd256fc0dd03292b661e38a7b10452b466038cb5183632946188aa114ad2b3e035819b0a4b14940c74acd851a265c30f4ac38c3610b42444ac1836a06bc2e148ef90e6186c21688ee950b21cc1dd861b150310b42fb470d8d8a13c22a5c70d0a9528b630a84950919222e1ef83e08dfb137c1c186530df90efe089888a842b0efc10a48ed83d62a12159c3f309221172158c2b105662a32445c3d50e79221e4458887160e2c2457f8af311da2bc233ec67d0fb507ae22c81eb08ad27ce5e88bd30d52226245cc1cb0376122a013c02711220e14012837f005627ca45bca811141133626688b88957133445b4419883212aa1ebc3d7158101960328ac2917328b445c478f945a325a30cc6191852310a25fc42312e2045c1fc878e895b12b44b884bf17712b1e2568bb4945f12b45d946198c3228ba264cc4709912a3603b8a8c863b0c74449460f8c1e22522c0c58109f617ec469409d9496027254ac0151529239e473889493af07dc11189d694ff1ac453f40a7814e2242201c403112d28a606c8a289313262444b4ac58542275a4e7c5fd139d2a8e0ef889e94ef077c44f42058afa0fbc1024411882222621eec00d07b907e60fc8aa2948b04e453b443f8d8210fa47bc2ed14891aee15988f688031aec44e43e78aea0f9c200839692c3258444c44f58af612e427a84b287fb0f341fe44158b3210523f9c87d0fe52aee0da861b031d16fe2df88969573212c1f24ab78fde2752558c07512d12abe41883ca955b15fc1da4aab80da2082554c96911350aee15d81d8954b12e420f4aa38562272a550cc4509912a763b1875d06752a6e359840b09dd2a6606d8a97806a009254ac2b713952a4654888a0952722643f783b10d212a463588831151f15dc4f64a8d80f20df2543c3b111312a164ea838295070a2c13a463387da18ca4a1c9431141207e41b881e95030cec4108a7a9373050c4dc4a7f906229462bb8a5094fb29dc1bf4a7b85560ab41be48c79106231c155837c8b5722542d5841e94f301dc4104a77822a04442b989f68983130445b4a758ce62262539c21d14d222aa535ca6b0e12227201cc039112529c66168a6f945e310430c4a6d956619bc55a42578c3617da06ac25701a9161e2c4858706fd29ae611825b184929a65e8821f17a508765e98bd1043a226a10fc21f1135217642e84228ceb22ac185812b09d519a633a866894ab224c06e8a5486af0d5c44a4a5d8aea10344aa492d886a0fac2ba8a5c819f032c067837c8b5724b42d541ff83fe226a533c0cd0701299644b8af10f8e2bec5884a1d91220ec450e420380ee080a531ccb50ed9046e08d889294c3225c4ae899b0a5d297e35e86c106fd2976360840d072d26de17f89b68f632c5c3d88af115f51d3e0c988c9031505160a18145093901c6038802485d332b4657874f05d128ee58385d9161112f62738a3a815302a425e8890948b0bac1c0879d1489296e6188cb514b3311465284c914af28b464a4a5586260f82529c6e5091523de06c88f694a3213c4144a4f879a091a461c89d049a230c1234a4d8c3616f2525c89b112600bc189821500461542524c5fd07ee) (ReplayFast.packedGroup 6 0x2b5220ecb2b08392afe55f8ad297ef30044504bc7988a22825c9cc271141234e2bc88d287cb0f944504b239726228254ac15716450efe08183be9453004454a49df853a031c18089de8d6f1adc5fb49dd855a2f1a4ebc3eb13b90bbe34482ee85430a844eb482d9452224a1e1c03907851dce41687729857196c6154c5794f6311262ac4d11499314e112827f12d12566140895896eb2dd46574a4d912e103c5264c5190aa13444de41e583ca0762627cbf31969257e206895e989b0314060837c946328c43b94bf397e632b23cac795195d31261188c48989715c42fb4c4989c629ec5e34c47962220f235cc6b916592b466078c168e3f22ec5ef88b5171e2b4220cc71f083131161a784d511d524d634b89350d1d1e2644b885509961e2417985c09887150c620c4d1084915ce44b84d10ae617025f7ca7b067510e66188bee886b10d421c837e987f225c2df848309a205b41bf4c3d84fe135c4b44bbb8e9a2eea61dc405084d1b4e0f482ab113d1236372848d0da528fe42a896d09be28fa61bc89f069e135454e4c35829625ac27187a492ef22ec4bb4c2b96ae2ecc1bf460d8e861fac3064c2994f623aa32cc659104d2eae0a98baa905b2b6c518460d8c1a207a1f2c865105a0f92613cb19166d199e43886730e9a199a610ccb115af1db42678ad6983f1db42ef4bfd92da17025eec14303610f261e48ad297232f745c848e7975e2ff235cc76716210a5644a84d90d720a5447349a191262a7c4d484168c8f21943f5860d0c8d235e372871508b91fee648876d19420d4465885491341177e1a884cf0a921fec25785df08410b4e44f82d311ae0b32565c0c1159530666458bd68b730d5c1a785348b6f25b42dc85b71389305632d87fc955b22844398aac982705644838382922f245c1cc4a419482183c2d84c11871a0232606c9e716dd1d9e3e38af285d732b4657862f05da0bac3b34a3591c2183c51a4bc781822f1a0b9c8a1028623f20b7cb07161228ec0b9816f0f71302e3c78ca4980329ec5b54b9b9736115a5ffc06b07a12ff65e28bda96532ca420e4a678046299a55ecabd15a52fde1f7840897b72f6c5c84bf59806305a204c57508111f8e3ef892b0fc52fce5ea8cae97e313045f7caa117ad296e5ef88a9171e130460388bb1836296a5f6c65915cd2fae32c883293e72f445e989f30d4a22b24d0c9a1099e2fa63fd85de97cf20cc41f4be597a2086c5e94a1394262e425f1c5db1051296e52d88b4941f295c6748a0e964b2c9420c4bd9940a28644f8883a941f329465a876d141d1e5e3cb877297af22ec52b897792ee22d25eac2eb05da0e025e7c3ad0d252f364e1898a896f12dc2628932978f051c5654bc3897617ec149851d07520a645aa80be978320c44fe4bbf976a21225ddc7330ce61cc25dcc837106a22b2205c37f040b102c1024bb7974a105a523c75d10e6212c5234bb5908a211a5d9c64314852eb62b9857506fd2eae09d84df080a188a5d4c70708012ab6450883115592d66450822516b12db65838b6d161101f60c5807d0319239e4738382974702ec0b54b73909a2dca4f7cc91194a32844d789ee87570eac24985b291df162c4774ba191220ec43f78292973f194c18f45898dca16ca1f6c58907d9210642088ac973b06d43a7479d8f3a19b25cdc1c308b52e662bb889487db10341f643e987d20dfa5cbc60f14452b5e1a887fb15ad284e5de8bb1178a284a3a8c7510b5924663078192891b24642464b9587160e0a5c9c577109a250a35cc5830b0a1ae24e1c35b1385069e0cb81a703252e1e1b184dc96eb1e543cd88ac96e72e1c1bf410b8152042a593c439074e115a2e7c5cf0b9a251a038c07109c5038e071889295fb065c0d4819293bb15d44ee4aef832e06a40c7434391420d1c1ac834295af15242ef89a09593103c42a8ae0921b3274650890c93df218c65885490cf22684430c8610bbd25c632f86e4898f22841a3835b068112fe1a3834b1155108e5ba8b73164d0fe65b989ef159212fa08bcb7313de2b2457e842312e2045c1fc84c718791f265ba87c887432b244f783a0916b2dd445a484796e6211a209cac913de2bf4209471f93de2b2438f48a796e6229a30ecb730c390e764f7839c89372dcc4f78ac915fa126a41dc9ef159220ea31ac9ef159218d23d9c9ef0f651e5e4f78ac90f2d28c64f78ac9146112c64f78ac90961057e4f7815e8cb32b2432c462d959227bc316488595922212005cac900162b5c577454996ea15222efcb750bbd2e465b98bf095ab2b2456a4ad395922b4a5c7cb7317e52e363a18b8b8766115a5c4c7d70fa617da5c3c65b09a21e0a5c2ca2b0bed23ae450834311d60cea5c1c42d0dca118229ac4d90a692e06146807504d525b62e6896c904702944114b7f80de09aa5bec877087617da20bcac916e627bc5de8416941f2dd44318a0e96f72b244f787b30cb2263c25843a3876e0e8a5bcc833107b20f420c4b778c3615c44784b7599f6215c67e4b7397ce2dcc5f386b517d12dce44e822917d11ec658087b096e32284439875d0fed2dbe22d890b08bd2616179898496db174c0b98896819303244494535883e14d42d84acb814a2332368c89d0c8a1b42564cac90af22b2a2eec89715e62bfc2ee4b6b91420d3c112833a96d322845b3c2250c0d1a865e886a117a5)))) (q (q (ReplayFast.packedGroup 6 0x27c152889e81c3137c5cf838281b310b430082930b11027e0fd88990fde13ec44f892903e222542fd81fb113e24a444c87ef013e13ec3e988690f961efc43780d901c208bc5a581a9193e0e141d484e30a2e051c05040e1813e227c3e988690f961efc43780d911d60d1c0fd87a505160a240fd80dd05f601ac0a181af01c107c6300842d0e860ec41d582b305260e0c3e989d4814302a405041a98c86290a070c98b032902fe44a84bb0a3a0a6405f40d9912a17ec0fd8929062622643f784fb112e186c2078571043608941178b4b01b21d4c0708753045e089444b8571081e186c44c84470882202c0f840e180d6202c0f88899070a0ea447d8215186a25841498b870d55036644b8571081e186c06c8231045e17ec44c80e1193e0e141d4837d0352145a06cc0d90b96171a10dc895112e15c40fd88990fde25d43d28753191d07c664f86430c7a252c377899b0db106a605482b681c3226432186550c79036644b840f11321e2442a84ef134e189c3538962813f22540f887cb046607ec44f892911321fbc4ba86b30d5e22542fd84fb130e03640fd88990fde08cc3d2828b05121d4c4ba86b30d5e22542fd889f09f6261c30d8571081e215457081e90ca632ec57184db013e06a41c28c13078e270a06cc89711d631b41a5834701b2038435788950bf6111c2f88ae312d213d425c828312b2147405f81c5121e107c17a83830d962102070c7d30f7e086c37686eb080a1e0c3c6828701c22d541d4839f0eae2582070c8990f4a1d4c070874500d609b210dc86f10d21f4c44a823318da0c4c0fd84fb0d5e1e943a988990fde0a244ba89390bf6261c1578c710bce2d541b1848912ba120c1d48ae112c20a4c28c85170ca6321c1b8836f05ee02a42ca83830436088410f88ad07160e040d688250f36017417882ce855f22640fd87a50ea625d43e987bf01c21d14035826c83e310b4491889881c321bc4348899112a17ec0f886b30d5e22542fd8111097212dc4fa851d017e243c20f82f507061b2c07041f189b60ea41948411073e0a4c1c186cb07a617b40f840d983f628a415784c300ce0df406c8c9a9977134427a41a98c3607ec189848301ba32e4035802705f626dc1e3898b035116263008588928322842bf883112812a063008a809973037417c4ca381b20df401a8506825f04bc1c04c958e02137c1d78c9484e701bc1394aaf914215fc5574987994622844c3857f1129261e4c38ca311421ac437849c991321d0c6414987994621cc45043e9930e252c20889c907d132ae3a9828d14c1328e0fd8ca3054a227a654c8251159328e65188990d5a31d2651c89f09f624a444a85fb0b3222643f78a1d0e860ec425d84b90a321a3c0e688990e860ec42fd84111906136c33d806b18a61b62552c57b15491b6631484df0db1327e119820508160e242718067193700d40134bcd80d603740d7814305f62f3456f464f8c9e18f2205c4db081521063df87d310d221bc070c6531132261c4f283650d3a21043c640d981c203624c3c9871131326605d83e0992f157c31349219242263c55e46a98d5222b264ac5670a3125d60fd89748dff103c26f865310aa1bfa647c40f10aa1bcc30d899b18aa027c37e4c8d851609ba04fc899075e25bc4ae8961062a2b8a04dc09b013e085a644c39f06fd120e01c80370905321e32b8216990b0d8416d49218fe6248455f43c18c360f02262c4e7148512d626284b48f2b1e546564b7f851a2dfa06cc0d906f9320e44c83b10fde2d5c3484c5f95b62b9462f889492830f2c4a083b496232c4420e4c158776305262ac89710aa315221bc3ad09261162213c437084d171e2e388969903103c2e14c7f8c1e116263ec3ad08b131ee450858b109a2dc2014c01b003200740144bdf97be229a63ccbd918ef20fc3e388949077225441d87c7107d264e0358992964f183c0cd83f7164d07562de85c503aa1e2a610c08d07162c3a532cae514c92e1e4ab8b8707e91be620786f8971f01e400b8a8c911b07dc446494f94ae32446528ca1135e30823c5c78b138a253c1c14b4595e22e3c44b44af8e862d12210c4af08412df62fe8b7c98eb21dc2228bba98e72bec55e8ae498e315e42bf833898df051c05b4c6d86ae20c447541a983522b7a5d4c1830d2d20f6218860f16dd1d9e1e38bfe883320f43b3841887eb0fd45d44c6b985a1322634ca8d0a7917e62fc845a98cf2b1c5e44c65985e1322631caa1083a30c4622ca2f188a306a608cc11161d010e0a4804298c307ac1c14c5f904e1ae2157c147055d130e0a482ae893f127c2614c5d94ca2c92213c743074e2922203c3f5080e109a62dc99703b123fe47f833a98b3057c3d14c459792309e5ef8ad29813303c4244c0789c6118a600c0511041239e4738c029443030c5104be9836a064a5f3c57116612e3e44a8adb0f8e2f9a267cc93194232dc3b68351095e10845f484cf196232cc1728c8910f12cae5d288ee95b30bac65a4915983a30c2429c8530ea123be3c98b91177a21122efccb10bbd1b6648a86d887db10cc1f6488d845e272a00bc01700262b6215bc14b00260ada3b0c60111dd12de3b0857b096d12b644684ac87f70fec256488f911a223a2a4c3fb111d12be2a484ae893f152424f48a7971e229a56acb8f18112b4e5c78c0687af0f5c56a406580ca) (q (ReplayFast.packedGroup 6 0x1f142a184b3052e1afc44d81fb0ff21fd43d5831d16961ac444e86c91702280c20780690d7e32f43ae8453113607ec3648b81081e1ac444e86c50d8e2dcc3e2854309a212cc054893d0f0e1fe43fa87bf03de07ec1b983750f361fdc44f8b53069e0a9413a823b059907be0f78b5f0aaa1d1c4d8875300f6279c5e141ef8eba224c65e86c50d8e2d2c2298b73063a1f143d587f50ff224f4268878701ba07bc0d7889b03f6103c358889d0a8612cc14b80a9173e22440fa82190c2a31442e5889484331ac444e86c90d7e280c1c487530e9609d42f086ed115a08f411d8a8d04321b8c65e421991220ec43d0861083eb224c412887b170e1bd20f7c6bf113607ec364840f0d62227450184530d8a150c26884b301520e2449e84250b8218541bc89b103de0de414b889d04b619940fa8a3706ce000c44f841517aa15bc32541ef8a4e2d4c3a5846f08ee09d42f088ad047a08ec54686110dc62242034cbcd00d22d4c1ba840f1126037414b84d10ea62d4c1b386e5158630ac218854d03ea07bc6288615043222544178a40843322b42a5836b183d01a649e875d0d8a1b1c5a5845309a232f45b987ab0f0e1b2435f87f50ff2226c0fd87c50a8612cc14b8b810d622274501840f179a0f8c44980dd063a0e242f086ed151a01a420786df06ce30aa034cb730fea1fe43ae889b09a21e1c65e81fb0f8a150c2598297081e2f3444980dd0f561efc18e8b4b0a4e08642078cbd1126037444d81fb0a8600e423f82130a0a023c5cf866100d20be444880f714422cc444a4219891a06d45258b751122086414b8cbd1126037438e838b15462244449887b08062252551c3811546178c0f242198432023c494889e813b0f8c04e4bcf80d628e21f1c3e3065e1a622f1c2a7113d027644985e3013a0e2c38ec3830d562f3a2a6c367052e0e0c51b83ad082a1a4c325836b0a9a1c72615c6e51586122c01c8b9707060eb445c8692972f224c0fa81ef0b822dbc0348b96983f2f3c1c14bcd96be15543a98b5300f60d9c1ba86e513622f0e30a8488973f150c4fb8894970f096c1de4b758a8627dc44a47a193aa1b92308c3b10c2211622b7c56f0f412d2e65e86770f862dca3eec6ad18e909ce1468272859f198408f802f059d1a7634e87dc96670d8c580c8df023128c605d83e094130104533824c85770aec1be40438092010a091c37d0daa00d409149c9912e260c2b885c6933313ec4cc49c1996a329452b8aa113772b44619460b827604f435588988b6716cc22f8459079a1d241224603984a308c301860b130d267e438833a930f1c3c38b88ac92eb01ac629495984a222aa4a9c73913d5252e24d811790ba045c4a0c70917f524863168b24921b30bc537466b8e9a13c2011c0230cd5139e4c184e690f70494057811e9083225c30d85be904b224c06383130a75202e64e8c931942243465b8c1e8143028445047ff850a0c1a34ec93f0fb50f8e19183650f0d0cf619e869d07c51f36307819b08ad1a060cd86808f131b5454b42b79126030c15b475790fa224c54f8aa712411d1657285dd1602267a01dc03b007a091a22dc3f70e6a116a01fc053007e091a37cc37f088623ea377c1ff0ce6187a376c43104d51b663a9874d04e11ae63a288988c5b11cc43e8aa7157a2b9c31686b911291aa644b861b13111a960a883ad1705106631a84188d1f2bcc51841ed96ea32b20e8c1ed03a22b02099c74d0df104be5598ab5112604cc09746679142162c4e0463d86520e0a2f8c8a110e21afc37845e78e721afc33345d59142212c59945898af200c443d88968a7704a401786608a5f2a344ca8030860f0c1c2d7451d844a2c12273c799195113961808a08887b1d4c1468944813f07ec04f433d93061a7c1f140a186c20cf204fc0a11142225404f86b112810d1e3a183b108a908e635286a881b30ec428c40a18142180406c889f054a0c4c27d892901ba0be4344889907621d0c5d085130cf608e44e48b570c8619141438a2b18c1088611089ba81430d1c06e80d90af2227c152831309f608c4117892905f21a2444c88950bf615c42bd857d112e130c1c283a906fa028428b4347868e036444a8571112e227c152843d0afa15ec2fd80dd0af20c4c27d892905f60be43d289c30d120bfc14488ab11322d5c2618441075223ec28c803902621982261c4db185510f62b8889706be31c20d4c4e7161503661a3889f054a027c18984fb1252037417c80d90626227c15280dd05f213ec04f81a9112a17ec5bb88f10b0201ac44b81b516921a8c0cc843d0466291c26383d3136d10f60358b49054a1e941458bcc81b322643a18601076219ec34482a5100a2a0421680d908ce11bc30d88d31676191444b87cd0f862d5c347853b140213942ea43d385160d7c3ff41a9913e0c4c15280dd05f2226434484fb088210f444a85fb035208cc1178c9f027230aa0d4c4471692110444f8313054a037417c868912ea1e943a9828b179a315426d81a8875702ec212436f864a25b21b1c1b519310d1e3568c7511310bde30d8c4a85eb11145bb42f192ba14ba167c0af07010ade093811e8567019c13642af93562cbc1c1429981522332143c95311310a0e44c82930d561a4a04fc09f10e6228210fc8310c51027e43b809e84371c1464a41f19786225204fc873013d06a66478896813f) (ReplayFast.packedGroup 6 0x21f40328ae9110e152444a87c718722bc457f8b15165228bc141889f03f2226a141cc9d11362ef44498a9f0eae07ec225841b17922dec30f82a51146317c5a2828b19ce18745928a1305d222a450d8ad51806130460d8c17117630c46168aa114de295c4f7416182c22252125c6c50d8e08f43078b99150908f636386c5047a0eec4398b990c362cc444a423d912600243758cbd013a2e640688525031e06d4282893d13361ba436281b7047904ae44d81fb025508f632984d10dca0a0a04dc02f09d5008e65e889311220f542188901007201d432b889b03f6155c5b0825d062603741cf806b13b2194c01c86e5070612245b7838b036a0f345a084eb00ba008c533809b0495027604e85771129027636288910d8e0f543f7809d0476225204ec6c50d8e224404e81b507621fbc00486eb0dd22d5c06a823d05061afc3648cbd02f2226a141c715091108f60da86e5112606bc4c440d586420c8c34a409d813a0f3444f86c50d8e0024358889d0d7e1b2406a823c82570c4c095423d96ae0dfc65e889107620f5432b87150ec21cf444d8893007207ec52a80dd14060a0c10180570326194c30789d904790a0e2aa89db112908f6372845e81ab22443f786c50d8e0f5411d8894813b22443f786c50d8e0f5400486eb0dd21afc35886c9047a027411d8894813b227c44883b10fde0f5432b8cbd06fe2d5c1c289010072027465e8179113502763b0839f1136224c0fd80dd16c2155c1458283197a224c18981fb11220ec43f783d50cae22743a485550aa601dc40088cf19722a3417f80d5036a02741dc829681ab033444980dd062629542a880570046064c4f180d485071a4c57b82b1112206d44f082830c122252158ca550aa2008c1c582830c122252101c20300ee01e45468801119d0a5e4f0845113b20e0a11ec8910fde1b1436383d50e2a225411dc891043312e450e40098012224a0fcc29d03f613920bcc1fb1701002665e800903f6226a024c89d04fe0124122406981de14b2004c6b1113a1b240048453071201a40bc81f9151905e6358889d0d7e01a4363800908a61b1430f81790d8a00242a18453036a06bc268842482f332f43a980dd0a8605e4216861b1136103c241890915ea10920fcc89b158a227a0fac9eb07050746485869482f3226465e818f112a183c44f89df11220f5425c850880131afc364800902f232f40fd889a82f32e0444d416187e21fb2079c67707762be2004ccbd001207ec44d40098d7e01a436480f30d8a0444358889d0d921afc65e8a030e2a103c034893d0ea600243e287ab0f86226c5a98899074e24041d181d103ea32f435886c90d7e01a436280090d8e058444989df113d058644e8cbd0f8a1eac3e1889b1132058465e889d1406044438a83a7120222443b08179112600e4484898913b215e430782e3151a224c4808039105a05f435d80a9143e22520fac383128a05840fa40f384ea17843a4889b113219dc65e83a70562224c1878cb90d121a442cc80dd03f22a3405a8219007205b45a0811d02fa1aec05480f3143e225210cccbd1132224c33b83bf1122277c44f41f58c3605e20e8c9f9065a1a520bcc89301ba00e40da8469105a2a340c7855518fd0586150889e813b27842288ba10d55002644d80090d8a32f403486c707aa224444989df113d00263a986c502221ac444e86c90d7e280c38a8069127a00240348cbd1126277c44f4009912a22441d28cbd061a103c44e85770c12227c562829d001219dc44c4009873e0efc04e8893007206d44718215158232e42448009017617444b68689092e047459d851911321d1c337409d997a22441d2889f053a0c341df8893007232e44848a55105a1a2405d8a8d143e226421285c10aaa168c234845c80d322640348577112901a635f8cbd0eba224c03481110d8a1b1c5a5893d0d9202743db850d0f8a05b41ea817902c21e342c988910432226c0fd8b81081e28b40fd823b0c4a07445af873f0e8e1d4c32f8a5283a30c244ea86e511ae11644888894813b1afc65e80690d8a1b1c5a588930d62227449e86c9013a132c44d81f5179e074211dc48d051e2d7c4ea4219997a06d40db889b03f60a3c13a874913aa12320f7caf90072295444d409d83de1afc65e80690d8a1b1c5a5875d112624f436487830f0e226c3d587f50ff207ec5c0840f0882186c57c83a7042a0e8c01c809c83df1afc65e875d1126037403481110d8a1b1c5a586b1113a24f436481f503de1b2435f86b1113a086413f806b12d2226a10cc6c50d921afc49e86b1113a1b1c5a5806903ea132c65e889303a2226a0f7c78311360c743d587f50ff207ec5c08a03081e1c541d383a3120200e410a809d0c2a11a410c8b5306ce0dd45cb89b108b21a4422e8415122207ba10cc89b03f62d7c22c845d122222520f7c3fd07fe193204ec89b03f6224c06e85c905e607bc5e6809c842b06d40d7850483a30e9c05d80dd022207ec18987150746240401c8b4106c60744197836506ce1a5c5a98b5e83a31b941c1843d03a22d7c22e41f5997a1d7444980dd02221e1c3c680bb09960c743d587f50ff2226c0fd8b811406103c38a83a70746240401c8b4106c62b040f78b5f042a275446b81d10e3907be3a98b53087a12241bd8383092a26c44ea40698eba24f422984d10f0e32f436286c716e6))) (q (q (ReplayFast.packedGroup 6 0x220a1a3c9230c120fdc48e834686231f1c51d889700062d8c1c041b383660c441e945bd8d6228e444e45bb90822e742df440792da137c203838286731d7c19c45978ce6165a2cfc893023e2304090459789f621dc34e4593881e2154335458f93562e5409742578b16095a2b7c6bf093915b627d839b0062224a2b5c143112a2b6c532436d833e0db22b4c5790afe118a2b2c81b0006092a2abc89510620fdc2d845558296208a2a6c96d1129152e44b8af10f8e2de22a1c8a1078e181a2a0c8a1078e0b8229dc89709a22c2c2d285c4821712cc281810a814322841a7829f014114b636a853c8a0f300c60e88b3098222ec4e088b48a0b0b641f0449d90960884497849c89f3183c0cd829289cb02ec52a44cf94de302461742e1914223fc19f42b1913e0e0417082b0898b02ec05c85bc896b128c0f644b1912213e428b42c990e60f644cc40d3885a248a05ec0bd01a60b22257c3eb16dd074644c81d10d31123645084530de111de21683f30e8612441d8860108c1114630785fd03190f5e1eb8ab300ca28cc5458a8911ca2ad2121c893112204b42b6415b82b622620f1c6cd0b32090c0f189588437086c44842cf859e224a21ec6690df1106620c889483e307c4448441b9946224a20ac58b15090ffe258862c835304440d443fd896224821fac13d0d4902fe05f8890850f0a1c44843ed8e662c9a09bc13709890f8e3568bba843304e410c40f3820603ca1dec53b11250ee643d8892876b15dc5a843a58d66257a1bcc3f511390dce257889c86cb133c40543638c362f9a19cc6af1765005e3588a46801f003c00b432f9142185c19c422d91421fdc49e83b4808708b402141a5834a1ffa187c1fd11a90c3641786468573189442942b5856a223214bc6b307d90816359820485071d24390424b852e308a110cab91141008608981391142212c32e401d803a0064097401f8042007c0974213892a17e2101c7f5120907be4ca897e82e31e645f141238ce62262087c855136504261c6881a818f084c1f0808f00b22a3202ec6e50495008e385874b0c5500263ae805d112a15fc49e8873197a224c44d86bf03f6008c36486b1113a002444c86c70d8a0eec0f7822108a6227c11d87f7060200d401b8039018e24a409a84b7021209fc0914109885a17f40b880770176043c2aa84b3021216a45c541718d921afc358889d03f6112c44b88251126031c189842d035e280c03b814110f6047c4b485e10aaa09f43a9828b13d6049c1018005070205c4027816a84770a944944221807203ca0f7c05d112a15fc65e88930046031c36386c5077621cc44d83130d7e07ec44c8009112e1ac444e893d0d9210b42fe8b31035e18841b18507100e280c0f78cbd077621cc2bf85fd166210b40fd8385074e03cc23484590aaa01dc09a889e83df114c25984b7113e24a415382a5151a1fdc2aa882f0b5220ac4f588dd16de0e0c4f387f5138904d6400892881d31b942d940e591221fbc1d8858e813b0eec1bf8b5715c623ea011c89911221fbc36386c500ba0eec4398893197a226c18986bf03f6002444b86b1113a24f436480dd035e280c21686010762163c28c809d004622443f7823b1129008e1bf8b5702b603cc0f7839f0e7e1d1c5af8039017602e43a984eb0ad615943ae87e50ff226c401186eb080a03943c340238eba008c3c383750a4d039632f8382813b22641d88601085a1fbc36386c5077621cc49e86c90bc215543a985bb0a8210dc294815b0dca16442cf85f708ce1bd202ec893197a226c18986bf03f6226400488970d62227436386c90d8a03740d78a03061e0dfc5ab83a7061a22441ea87ef077e00e4275875d065e276428c815b00ba15ac2b2873f101a1f943fc87991129017665e8009112e1b2435f86b1113a226c0fd8a030d8e22641878b570d8a0dfc1868891077e00e4484875d112603741c28313035e201c2978b410176017427583d50e2a0e7c3f783a7089624f404e875d113222443f783d506fe0e9c5ab8cbd0d9207ec40b814305721f940c982f90fea1fe4307807f01d2039428c815b0aca1d244d882830c61027609a87bf138a1e0c1c18657190e0e2c1108693013a155209ac89911221fbc1ea837f074e2d5c65e80dd062607ec3f287f70fea1fe42bc81930c1e01fc28c815b026a15943a489b105060e4c45580e90bc632e2197c60911290c3665e889b0012225c186889e8647166c2cb8b6e861b07ec449830d055224a2187ccbd1136226400488970d8e1b141c4889504320c3444f421991220f543f78218861b224c0d780dd062607ec49482a70a5e2a3454b80350a4a03d427543098ad21462179c27d04f2049a166c27d04f20b7a158c1e105a50a5e6128a6b07790a0e145827484971ba4375848a847b16444408a81150e12d42d9846709261b9433285d684071b941c184050915048e65e82a9054e0aca004c00911310276101889e80130274004889f197a01e403b88011126048c0fd889a824724a444d4009847a027412586c90d62227435f80090dc230946078bfb024632f436486bf02f2226a091c19b140a065c0ce8cbd113e0a0c65e889b03f6048c449415b86fe2d5c38a83a713aa1b9422c4123860203440d7803108360c4c09f814102b60a9c1be812301ea1e22141c89f0602322c4f88a19163a2e9456d888508e6) (ReplayFast.packedGroup 6 0x4b42b08890830300e405d8a54821b0fcc086417b96ae1f6a085c35f06360dda066c0bb0b3d031e24b874b0911029e3ec831d07c10176329805c81372b6c20c408f90a21884041c7f90ea100f618e888a807700ec01e88a105560ab45464059930e309201ec077088e060401d807900d6096c40086c50d8e0eec4398a7b0ec6062444c87fd063a1fe43fa803d04be1d2412e80c7007203cc2298539045a225443985fd096e237459889eb0706184c0118798807b01ac502847310fa019403a8a190eae2bac01d876300f2200443988f9088e06040c48a7b193a095c12d889905022b9c3d886c50d8e0eec3fe87f50ff20c743588bfb0d9230e4005888719ce32f401e82c3057a0b143448c8b195a0914020824d0fb60f340ff867716ae09d429c838918aa1d4c5468c0f011e01645de889b0772026c5d2824b0702023444780cd114a085c30e803911520f042608af312ee2cb46318a5680b322440728601046e0ec45b785330c26119c3728747130e175a01ec03b00f22004439876302f6111c0c0806b04ae096c36286c70776062444c87fd063a226c358889d0d9216bc02c8389151a265c041844b04ea2a0c3a98893113a21cc3b181110b2200f4020824d047a2244053809b0702094c09382b70176042c44a4059807601e440088730ec605ec0c0825704b61b1436383bb031222643fe831d1126226c358889d0d92114c5ab80f3133200e45a08891014e13ac02c8a8d132e020c047844b1506085c09383531411096e4398a7b0ec6127444a4257807601e44398a7b0ec615bc44a40a7912221cc3b180a705de0ee444b8363112908de27d8a8082d71fd43c640a596c61ee451d403b913200ec0c3844700ee01ac131889b132e0e240b5803b113601dc4cb8189030e0294449416b96d605ac44a889d084e136a0e1c7430a2105ae19d8b6b06ae225444e85fd084e1d0c1fb89eb102a1a6c29a864316a9041e1f88b6e820b0a1c1c140d38fde165a056c0a3015900ee069889d030e2dac01d889a814b08dc082403f8ed60f642298926807b00f444a855907b100f61ab834f045900ee44a8899007a224c2fe857f007621cc069889d0312111c0bd807900d62dbc1e683eb07e2041c4498189030e041401f8893030e06240528104820f135c4258a8d0eba05ac00081df03ca07a458187490776091c2d98805086e0ecc1d3889112060dfc49488cb096e1f6c12d83830cfe1a0c3ce82d2820b22442898761015218b2052c1c3104500f644985fd0afe00ec43980d30312061c22388990fde22440358b6f079a095c2fe8899088e00ec0c380d3113a01ac5b783eb079a01e40c4817b0d12224c3f780a7112215fc439818107660e9c082810707b202a4052812909ae212c5468b030002077c0f28247082a0dfc1c08053007a2e8c499425788b21d240b58237904600fc0e1cacb087d05ae03c889d09ae212c546875d16061d6201dc03b02d622443f7889882d722543ae884b00761a24248849310e6034c44e8189030e111c2bf85fd1606224c0b588990fce1fac11b8a8d03be0b2c05485fd0afe125c24a88730002070c0f4855907762cc4310846708de1e64456852706f61d5211bc87310462b2c05d88970c36095c3d4878a83872c7c582416b9132212c01d8497092a21cc069889d0fce22542bf81c30bd61ea40b587510f31070e0c4818706c6225c05b82a1151905ae439850d0a161ebc22988288137224c094809a807f2b2c46c403b868201e411b8497092a21cc069889d0312061c0c08447098e2a3426b81df054207940f4875d1096224c49487f10fc20c743fc81c3112a15fc2fe82f716621e64581846708de00fc01d80410dea05ac3a480bb0fd21e1c1ba89e68387224c46581c3059e10fe05d843e898f208c42580bb087e2b2c449443f912e162c5264341846e06240c385eb0a1a17bc2858893112a15641bf8001151a2b2c1d58822846f22644488761112e180427d887301a622740c48187088e144c07280a90dca08dc2bf8894846f17dc449846708d211bc4668a8d0002077c11182a103d203cc293875d10960d9c3798787046e114a0eec3eb087d034e06980171129070e2cf88cb024707740f2410d89221c1c61d40d3912a01ac0698341030e048c26386170c5601e40c4844702f617f42d584e318da23f419d835f0696192c2bd8631083e0434450889f030e0cec1a7889d0d72070a086c0a904ea226c144810d024e224a325c3410c2e034c2d58a8d00020814035837f084e2262086c10d171a22622d5c9dd11250d0644b885500d622542fe83f70c2e034c44b834106ae16ac10285710312061c52680bb046e208c546800106fe109c44c4341912e061c1a088970ae217f403c8189030e081452680bb10462a342718001082a0cea1a0c857109e0d02323c15502a2055c42a80e081a701ac0694123888e21dc35681228c632a9444a462d919a225a280c501192d18ae1fb889481a7224444c80d31129185e450801711290886450875d0441048e39a874d02461cc2308c4b701c117e626582f08387225444f834f113a111c40a8a4903860d5c44c83a7112a22742488205098612dc1c184df0da10a0654f8893140a27c45bd426584ca0a022f1c1b50c36264a140c2810ea91786462836486232db418845c9980630445ed45c590ae212c47e43d3844a)) (q (ReplayFast.packedGroup 6 0x3434c45bd8ea61aea20cc3ff083116361808a748387070c44c4555855a15522bac6bf0b7906a62c681a88a231444450405f8182017a09bc113026d01ce03988a0811f21bc04743398ce20ce2079c11301e5086608a8218874b15d41d245d9827a176231ac8a11892185a305c74d14be1cc20d0c743112203941d881a08bc71b1c52e45b7910e16da1fdcb2907f516de32183fa8ad7057c43e4535912e2bc43e38404814b2db400e8b2f01490bd643b82f48a3f114c512451190e61d7433344ff83f6034c44c405f816a017a279c743074e1f3224dc4d11672224a209c6350825122e44888990502039421f838288c3147c44843df83f624ea01ec3df063a224c08c88df0079078644981b501762cca05ec1e1017a091a211c9991131104e63b868e86ef24d444c436784fa09c218bc8990d2a1a4c2cc873a862b011c0278227028229e203dc893063202e403d81bd006e2c0209bc13908a604da148c1fb19190a061d881ea84eb26a4449421591322d5c4b241a18bfa0fdc5c1417797222ef4422414f85220c5c1bb4117875e068203dc893006e0c642b5401180221b1c0a18897112a275c008c89300222d5c44c40118d9a0cdc0ff817704ea1d242bc83350dbe050c44b8895029600445468a4515160b3c58e806b170228641408b45153e0444198807b022e26a40af87570a8201e442c840f15b62bc41cc814f09a215cc421831514520854562889e862b22143e3888902be21f40328ae915fe2c5459484ad158e16ac5d88b35114e1dac50289f10eae2b946078c39177a284c5db8ad5180a306c60b88b318662a8426686150c4a07fc13a8749181e1f1c65e8c3911322e9418689eb13e6206c2db84230f7629fc5fd4215913a1ac44b941778af2050c19b86cd03fe2e0454f8331066a1b7c44b801100f6052c546806b022e26a41678a1902be21f450289f10eae150458e8281168a2ec456d88950f8e2bc45228a8b08262214444806515d22bfc58a8b29095a2b1c2d58b35114e0444000807910b2103c6078c390ea611845ed8ad5183622cc1cc814f09a215cc3128615108608540a18897112a0cd4198833710b21b340ff8b81081e15cc2bc839902ee194c372896d09160c540ff8ac5113d0c5644e8743113108565db8c05182e30cc55084cd042a2ef450c815f0eae2b9420787c7197a30e40ff86570ca61b944b6848b062a233c44f4315981e22745fc87090e862e9c211421596a62dcc31b87f506ce22644b689b113d505de514840f15c229dc44e4117912a1b8444840118286225c19b86cd03fe22540a5814d0af209ac3a9801106fa0e141ec83150dbe052c0a6801106fa0e141ec81ff0dc62a5c01a814315e22b6c4428895112e1f1c44483370d9a2e0450c815f10fa01945748aff162a1d5c29a84ad153e18ac19a833110b2103c6078c390af226a41878899174a2814140867116ae274c4f88511177a19743268baf178a229c4fb8a8b08c21e5c5ed884515aa211c60d8c051166305c6198aa1099a045c2fe8414822f2c744f88a0513522a7c44b87c715e2126c6178a6f0f1e045c44b840f0af2324c65388c5042a225c65e85790c1e05dc07a85330c76202c2b987d10b462c3210ac18f09a2085218ac3151122134427f431586fe114c18a89b488c3225c5e88bd30c1613443508bfc80230cdc0ff86cd0c561b8c19a8143112e0cc442c840f112a15e400080110dc222443ae83990dd204442688573029e100c2f18abb0c1e13cc19b826b066a050c44b833110b2194c2308b53113a0d9c2238ac5113d13ce1c184f3075a2262279c53307ee168c44e84f314ee1f0451481e916e5122e22e818309151ba65ab88988dc722540a18897029a15e444980c30daa2244370c00113ee19dc44c46df9132225419a81ff16ae08644498929113d1b3633988988d77103c37a40b7932a02dc1be445d93d2117235cc60f0bf6064213bc28d00ea089413b46af8fea1f9c3f246a5813e224a2ecc1570bb119365de864c8d332654600469791421ac4557469184661ac419d468391321d0c21f466b96020f8232ec5ab174a28ba326cac71792286a325c84f1901190e3a28b28815f224c06180ae8c5b1b54018462b8e9225a230bc8d108c517be057889282130424125405980b2308a2ebc27f056516ae4518bbd1791165e14b84c28b2311cc3d1458f8b320b2a2c5c0b904b515be1468c348ad7224c05c8a3c8a9728bc4528bc90c3a296a2a0cb1d0ad62c9229ccaa7157914d62b5841c8a23225456d8c5f0286152a160ccad0582227a282c8a1044a0cfa056c2a30159131e0a18a20893b0a7c4dc449390961ac4414446184d61d4c56444478f0e24fc3c2443f91320ec455b43b9913219cc44888990fde0ee2202caff16290fce4508225069e0a842a040d98fde036211bc8a1028608da1dcc8990e720ec45d0828711d90dee597858e86eb0ec42d940ab815604821a9c3f708c10d06372810685af0b5c28242d98ec602ec16c8786865f26c421b40af815e04942cf42f7880a12240f986f485df127445042cf8076227a083c5fd020d096e12d8892858b103c3a6832485871d3408742bd912e186c207899a84c7224c01b825d912602d412dc31907c1095e44883b10a29094e3848990847b186c4de423791420d84197421785160ada0f2cc071141076e0ed81e48313) (ReplayFast.packedGroup 6 0x10e21b3c63f026d0cbe053847f113a00b405e80a70bfa00e4112832f0a160d9c47a8b3110e60b3c06181af02e625a40ca810b06b6065c3d543678a16089401c842d0bee0b3c06181af10e6187c136819502e60a2c0cb835b0f550cbe44e802d017a0d3c1128899014e00e45ab858d11ea07dc0fe88d1085a2a744ba82cf018606bc4b48367032a09e40cb810b065d163644c8b57113a0d3c112802d017a029c01c842d0896050c4ba82cf018606bc54e861f04da0654145827d032e0cba23fc8a110e61d7401083bb16610cbe197808f0bfa030c44e830d10e617dc101867507760e4c3248137181a09642cc8a4e865f05cc1ad87aa817b22642fe889104321fbc27d8b5703061a7443988a1044a226c2168975017903be5ab8225059e18ac21f40bd859e0cba016c89d08fe15fc44c857b0cd215c444b85790e7210ec44f8b5916d6034c3b18891018602f421d88a1113a227c43b80c3044a2dac3b1834f0e72090c1c2816d02ba041c2c68315059e236c0168194817b21dc01c8661063a1f640b6860a805b232c01680ef017911b6028804308da2d74410447f91321ce421d80a710ee11fc3398b7d02da182a0c4c18907051a9601c812d0cc106560a181948c732bcc3e045e98cce263c5f64551861e31222a5ca1902be27c425085278ad61c7420e89a911222a2433387fe89a71fa41fdc71d07f62ca42a544c9914221cc24644af82be11cc50c8043140906560d782cf0329120620e87c7162110765f6841c88ff15ec2858b7c847707ec11d40a78bd2029a23dc50b091911a6112834f1371108e2cc81d0843f2274358821e814f17b405343c580ce314a197c62b0915029e2f580a684871ce40b2c6730c15041e450834f1851029e21685fd059e090c450889b014e07ec18981b5007203742a8810711a62b7c07b82f9113d041e05382431142226c2fe88910d4a227c4698b671139029e2fe82cf1132090c450889b181e2a7c005880b0ad62a9c39e86cd110e06d401c8481123e27c4234861b11a6225c579871d065e26a4061887f0cd6200c56d8a050fc22dbc3d9841d079a0fdc256865d113a2fec30e8225020e07fc0fe889f13ba0d3c0b98c37116e059405341078bfa2dbc1fb8bfb193a041c2578a05114227c465e8ce9177a226c54f852b0eb2201422c862f1516057404d865b18ce1f143fe8c1b063a22cc1de824b02de30c43cb8a131806305c61684c9099a3062197c8a111220ec444f832f113a08945b587630846034c315897d10090f0e2d3879c848722641868873113617f4425875d002e22743108613123e11a423f847b0ab2179c386851d059e25a4315827f0fda2374402845d02ba0f0c1bf83c5096e134c1c182430f22194c293870b0c71147e1ec851e883b2bcc57d87f70839157e2af881a904711f44aa480d98ce1f12052cb47014a1d421a9caf306a6225a3c5cbaf0f1514664f8866683570dec5f641838356060c28c47c197da1f022afc55f00b1117e0d1845e9017120450c47af840a130a283c4b707050c465d28bbd11362b6c5fd8beb083a19745ad861d0ea22ebc3e28bc50f5e141c41f8bdb17ca0c42335c0b9063219aa135c03b04d52006434860c8fe707ec09a47918d3e1f9c3fa879110111e2e371878a8f3712ec230435395b6259c3f9432f8e860d4a092ccad195e1e54317879b065d02ae09280aa8fff2bcc57d88971622107405287f795b62faa3f9c751014a2d1a283cbfb0a0d1fc60d1818306a51fb60d18c7c88bf060c22f40bd817a22723f4c2cf16391f8650c8a0511261f344f889a90e7a2fb43d98a9e8f9b28144f8839c8b2b2c242ca8894895330c44dd8a6b0b91128e251862f095207b23e2ca170de91f0657d87508f730d741ac88aa8bab1d8c2ea47b797622ef45098bc518061bac60e88b309561c2461847af974a1e4c47786f50a0d087e10f889c86eb18041ba44af8bfa12ba3d5c27904fa0bcc455830b09d51ea629a8add0e890d4e2fe83528f470d3c47545ad8ff221442d6402d879a00b422885328f4306d430d818a82c324640b045e18f1e32942f0406180c226722d8cbb50e32304220fc5b1083e24945b7479d8b8607842e04799961e2262046c08d11351ba645086c51449093e3c486e88493227409382f3049e09223c6cc5917d51e2e37a8789977a2f123c2c895113a0fdc41883ad074e0a523b5c0f50cc11d860fd831319711d7e2098bb4831b183c2fd818c85f30a9417c409797e6025c174442383fe108a1d9c3b311311d662958c7c88e711cc55f8a9f0b211d5e03a81b7031519ae33588928ea32b6c44a8b470dc21f1c5798bea86130ebc1844747943227c43d9473d957a263c0af473b907e2efa39ac45305dd1cc613f874913b5176e3cc85db0fed1c865f5898f0d1d0d36196834d0d291c7635d85dc8e0f007c61046f995f62c420afc15f157e2a7c62c42758cce2fb413a8a888b6f22142db43fb8d321aec44385dd07f50e762b5839c8deb2f8456946eb97c22b52374cbe1114d1b8e5638bca8b5728bc2d5441d96261072370cb1316491b7e57f8b1687af0f5c57446cd87ae2baa005c3d7001501960328ae88d770194575469980ca002a1d0c3a1104d1a3e1d088328ccf0e84573447388e61fca1ffc47310f9057e0af87f281370ffc04d464d8b9a28fa30bc617114102de06780b68c87))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc18782db0c6902fe14f856918da005c1aa83751136027c18c87ef0bf6081419c83bb011e07c410d80bf053e005c475834b0686226c18c85fb040a0ce41dd80b905ba0b7c16381ad056a185c1c280350f5e12e42308131023102fe642865703ce185c1c2865b0f5e27d425c84f50c6218a405f84b10ee21df4365866d0cfe1f7a206c77f0f020c7a16dc1e713960b1c16d43758fde17ec4348374880b0fec0358897113615c4207861b0b8e215462a808f040a226419c87af16ae0eec57183a31826193432986450d6a2b24315874b13ca272443485ff0fd6207a026c89710aa01321fdc89b12ea22721cec39d1579083e10788ce838b04ec5ed41c1903615742af40bf838a243c05f8382829f0d740e0814e87cf047427580bb036a16fa1ebc891075e146a1dbc1cd0a290e7e44b8af10f8e1be20b4c5fd01e6029c0b440ed81da22821c6c31901860ef21b6c4b5094a128a0e7cc8b19d2301460e8c311542295c3e48c9114de073c6164355914208943d14093879a024a17fc01f17d50a1617f8355050a0db20d5c1ab18b90dd63a0881e86cf22643f7839f0c790d0642b88fc843b26ac597821c865f10b40a9834086231e2437540c195e2225c50989f1107502ae06080aa85930ef418e87fd1131097e07982c881272dbc24c809282ab2c242ec8b06827704ec09e8798811b05540ab87988037006400d808c843b2c8409741dd83762ea20e7cc0f182d068e5d28b2b0f261baa026c04d08fa0e620d0caa119d22f5a0c1c3b70f5d05b61ad8344818b297c062416982da05a42fb417797b605dc3508be506f620ea0bac891151226ac3c64151853e11a2081c8a110962cda016c42d005903b662488fc805b00b444c87430fe2029c07688970ae2013442a89570706191414b8801011e31542078b570f5e171c19e8b4e81df20c435886dc81db00b400b88a101da236c2fe802d002e22840a188990e861fc421388150f5e23cc2358465096e227c1c184df0ca61bec57086b50b8903b644c88910fde086401687430f5e06840ba832881d700e405d811c818b0f9c1bf400f8152003a05ec6590ea1014e39c862a808f32743cc88f70e3d00b65de889b005a10cc1f5857d02060e1c08a8c0f17f6227444c8c9d014e17f444f8c8b059e13241128047022a040c2be80a70992226402680e50bfa0b3c1f58387044a236c4ee89970ab214ac0278106808f014c44b8af10f8e24b442a85e3081a2a7c61c89750c56255c67485bf174a002c502845f08ae1e6431780bb11120ffc1d8889115160f244d480c30476164435d8555197a2fb429a8acd15f6223c5ec8481114a311c0234053822a040c2be84c9044a17f416783eb070e22640ee855912ea18ac083853303fa2cfa027cb3f0a65013644b8855120d011e30e81ce805b10b405e889f0af622645ab8c8b005a03bc4d48579113a15fc450822516d60ab41558b69197a0d3c674857115e6225c61c8c0f17f6226464e85fd11362ef44f8808f078a28141b383ff14321a643e68abd0d761c7444381510bfa22742bc8571112e15fc4508b6b05560ab444d8367078a28144f889a916d230e46078899193a04f40a9898d030604f40a9862f131a0e340ab8579113a15fc5b488a1044a2dac1568571112e0aac44d808f13e22ef44d488fd06b60d7c3b18cbd069e33a45798c39181e2fec44c8c9d0bfa1fbc27d83b1133212ec3f188690be6148454f831d025a15742af800b0d4a222462680ed018a03ac5d2854903460cbc50c856b154e2af41fd821d14d202340278047116e097c2d78553035a22ac02680528347226c5798c39113a175c5bf8a0514320ffc1ce87b30e7a17a438e8afb0621060e3178a8b174a15c45798a330d322224239871d111e32f42bf8ce917f628642a5865d0c3a073c04d8a9e82a32e9444783410f32054450283ff0d321aec443871d111e1d8c65e889d069e08945fd899910d217cc54f8b290f66197431c861d039e0b04251837482a32294545861d0942152c3338b5b15f6309c60d88b3098210e40a881a3075a10dc2d9862b05821fa418840ef817a15ec44c889f0af222742bf8b6916ae22841128b6b055a0aac3b18cbd19d215c45798c8b005a30e46078bfb193a17f44488a890a2603943f784fb133228cc2cd8595030621bc43485f3153e1a6456d889b177a206c553888907ae101459484ad0cba187445484c101de0ec423688f50e6228345b78605092e25c2236c5d716de125c24a897081df32bc4bb8a57154230c460d80ef174a2d6a1a0c15506810d9e037832f1599073e5de889b17f62ebc3c58bc5183612a44598bf080a7014c0e7432f844a01bc315846c81df309c3e286a117ca2d1c1bd8c72817b02f444f802d113a226405385fd113610b45c482cf01de2284439875d00420eec2fb40ef83f610b411d89750a561fb424540bd913e029c2fe889b065e225c42a847f113e226c1978c55113a227c44d832f014e2ef401680bd135232f46458c0f113210b45d28b57113a089444b8855120e255c3cc87c715e230e45fd8c9d0bfa25d41678a050c560ffc3f68699103618bc1c1888901de2a2c1e48a9f0b221aec5f6853515f6223c58888a516b6187461388a9183613046188aa114ae25dc67488730bee0d9c1dd447f9142144463d88730eba1b141dd853b170910e664e881b0c5e) (q (ReplayFast.packedGroup 6 0x6d40db8ac107e625742a68a5f0e460ca208bc897081e21541cc88c3113a25d44488a4508861fbc49b886d10ce09143608a5f0e460f5421e81e7022e00e42524245918622443f7886d10ce2274311827f022e091412183d485ef225c5228855081e226c00b8975126e21c43a683c70e9e16ec3d081b709960fcc35e8a5f0e461ca40f382f70ef61b0436183d50eee150c5a644a588061bdc27287770ef61f7a1f9c897081e1d342c984430473225c42a85f90b7d08de44d889d12ea21c411c8237053e227a11cc891113a226444b8855081e226c4ba872b05861e042df86150b261c9418c893710da219c43887ef07e60e1401a81fd15322eb4643802b108608e21f9c3f3113d08e611c86928947185431288ac893322443f7821b10ce0e520e7c4c1039d0b6e6118a6b05b5124e0da8897081e2b844d1836f133625bc3b2447f840224a2193c327140227fc1a680d50cd911f613485c088d707244bc851486df0dbc56044098d821022234c4431911119606b814b0e9d1186418875d1632124a021c04318ad0ede60b83b685eb09c453882f4876f29c40d941c7838e0eda0baca1317b620fc0ba8c2084b3291406d80d709aa22643f78673069e16640ef84110daa0f1c52f8387153a290c53e411791221c5c332870f0ace045a128cc23184a094412c898a888b2e9444c8b2b1806305c16f8aa1099a22ec138849f04ba1db465a8c0b14e224346128a6b0b6221220e0c89100b2180c0e08563022d0bd660584608367322c23240d3991611f444f401781a6005c3ee88988357300c088c46b195a32bc17681aa81a7034c44880170366236c08841b3914215fc2f841ab85ba130460b82df15422d9445f846b04e232bc210879f04ba05a62b281aa8223005c44b857118aa226443b81690351034e00b889f08d215fc0d9811101a622620d9c47f113611a400b80dd113a227c27f884b088a15fc43a85fb09f61d742f882f5007614742c0889713f61a8c17d89c303660a244c5447f802e034c44c40cb934a032a1c6c2b507190f1616e8849095631941e2447d861226bc3b6825d07f6108223dc98f0a711016645889f182e0b7c550840516ca324445f8a7104e2309424f871908ef097447b8a62887309c421c446b85ba305c26082df08d511b60af898f073911ae45d8aa1141d0b6e3c58baf05ba2f1426088bb04e2127c12e876d196a2d94550898105b6309460b87190b9111a644f889d002e11a45ac82f5112d11a600b80d3113111966488404834322a44c084c10341118665a84398872127a1d0c8bf0741086e448821b09761404230439799220d5418489af056a0e5a231ca6304b9117e1a58a0e888332d421084398eda0972219caa1129d0d461a8827b093d1016645889f061226bc3b6825d093e0fee1a888bf06960b9464e41ab94e21db464889ae811b309c3e2808d0355032e0658382871b108465a838c87cf130455083c591762d941d0c2b5196a0e5e24f838d8eda09ea0e0c891103607043cd4375985a18621b3c87919650d563c788bc86a71e3c653434b94ae22f2184ca57194d0b7e60e8c3285bb306c45842db983630ca164c6991111002e0058888858f1a6444342b599ce217a159cce710c509ee673886084e333a442f425d99d22182121c3cd072d08763a4872504e1081633a889283e3176c45041e789fa0d9a0dfc825059106b61c68892835310bc12141838cc20f9a0a4c92b08f5051e485878482631cd4450411982be1462085c1bf021504561a9889482230a942ea40e18b16224a06cc66b1125032e184889080db01b432140bf80c60e8204ec0cb0aa9019e08a81a880c711cc3334017802e22842bf88730de20b3c2ba889a808f03644484045843a0ff2013c1b7006e018c13f893b12d207f411384d70daa097200bc405002e236c44840179132101446d80e10fde0fec19c889b09f617ec2028205002e08c411780450712138c03380350daa009a022c7ef067217ec102889f0f5e0e141d48a7b11a20df425880a901ae233200bca8914661a6407083fb0fde0ce444d809f197a13ec2fd8c0f017e327400b8ce9080a08143848c391916227c3d2828d1432057c35d8887008a11dc1fd4045813a04441c484b9096e29144fa85170f321c7454f8383005631640028ba5111e2ef445281190556019c1e28bf90c3a22a40a18a99098229ec022812f008e10745ad41198f3233a461c8c8b113e0d545fc861d15b622a457284c10ffe311421c409d95121e941468a1902be1d4c51987ef067213ec2fd8c0f040a1ebc04e8b570752060c14983830ca62b2409882ad05560acc3a4811882630ce4102809d030618bc5ab801706aa2fe409841198fde0ce427d85fb0f5e2b8c1d4829306cd038620288db07f617ec27d81ff01c21fbc19c81f102321a0c1c141318f322e9419c84fb002e33a43848c390f5e2b8c1b38bbd09a618aa08cc47707f503863f78950817f226420280bf11b6224205fc3fb002e101444f889b06320d8414f80bf113e0a7c00b835506ea226c04f87ef0bf6081419c83bb06c2023c35a822f0aa207c410d840d02320e1422086770746234426e837901c21dd43bc87e28233081432d84f50f5d02fe23188eb017e051c0a4899705b6019a05fc3fb002e101444f889b06320d8414f846311d625a43158147029209ec4cb87a50516) (ReplayFast.packedGroup 6 0x20420180e703c6032c35587d10d29072e36386c516ae25ea0e4c13f0061070643886bf00e506ee20788a10aee213c56081b502f20dbc2d285a108d5059e0b388988323228435f88710eba0bba0b3c16701be037400588a110e222443f786730d3905e654788a082cf059c338800b114219dc58c817910621ac4425894282f307fc03580db01ae284444e41679136002c45081790d6220c444887ef01be03742a7806b01b6238c06b8c3d04421d7419c87f90fea040c4328b190af2059c1d486b9031b10042cd851682f301ac06d80d7113a135c13f89691135059e44887010e0a13a410d415d86660b8a099caa116ca04ae4578a710982324445f8ca1196e10e2091c34b192209c41a98440822b0e2c20188cb019902365b28cb50eda22bc53884c119220d5465085de81171d34576401d9916300c60b8c6b03662d941ba88bf109209c45da849f107e09745f5876d003a2b62007c897081e215400740898e9a1ab437f40078c2a001a042c5a71581012605f8b46808711ec239400b80162262007c89709960e642bc85ba8017005c00581af02861d3c06180170086002c0d7814301be003c44887ef0ce60454436874d01b6035c44f806b09c60b8c35c85c509322a6c10c86730d5a1d343f78339098611a41d484f9134d003e00b80db01ae002c0a1889b00d6138c4b4808b05c5002e00b800b0186226c02480430672005c005819b01861a1c44b8855081e1d343568133001e08e2024c049061e08bc3b34049802e002c0cd80c30d0e225c42a840f0086226c0358bff061e1d9c3158abb0af225ac61a87531592194c609897912de0ddc2cc86d2801f06d44c9400b8086002c4488897148a08cc11782310daa01ac44f8855081e003c4488897148a08cc117840f0af20f1c1c286330985003e2dd818d0176275c44887ef0672130c1ea83850752145c00784e28017224444b8a450fde010c19c800b01ba01243a686ad17561ccc35b867308862b2426183d5087a195c035812b02ba079c1f984f91575012600b800b01ba226c0218891113e0a943f7889710aa103c4ba817900d607ec48d826d0c562d243d282fb0ea60a2c25f83b507320124044814d0296010c56486571136224452287ef06722154207860f010a2a6415d85990822130c26d8a9b07de0fa434d87d30f861f5c41b82b9043502263a786910676124c3e98bc08093225c564865301ba29143f78855081e063c55d8ac10b7e304c4b781c90b961dec3b783af12c6202410a87d315360e542d686268017224444b8a450fde010c19c8855081e0124005874d0d5a1adc33984ef07aa1a74035846910ce21b437e821b011a0e62005c89b002e01ac4b481231136005c035896915b632f4021896b0016022454c412381160b8a046c5790319012665e8891112e29143f7804306722154207801701be012435686b70ce6188c261843d08d2137c035815d073213e42bc82e28093005c06d88e30086226c035896915b6002c045819080171c24607897517f2225c3e38af1153e002c58e806b174a15245448a3300ca14d459485ab0c3a22a45de8b5b0c5630e44488a450fde227c0a683c70ade30d44b58a7b14321d4c091815f18b22b242a0808d0ca607a45d7898106f616645508beb0822133441f84c309b62cac1f78c0316860eda021c89f113a089402188db002e010c061804917fd04ce44b844908862aec08bc4d10b7d0126021889b112e2154207889d04fe005c0a680c3113a01ac4b5830f0ece27ec0248a7b041d012600b814d113a0d3c061806b12d60c3c3b389fb14f6077c0ed81d90422010446581828087226444e80170092050c0d788910086226c4ba86730fde04543a740c5869e2fba024c89900d6005c021889b113a25d433988910fde045444b8a45113e0d3c024874f0f4206dc1f986c10d7e1af43618a5f07aa181c54e867c809322741a787ef113625d43398897148a215420780430af20e64024838514be164c13f82c50266110c53e80c5044a182c12183830e6e0ebc0dd4049829a052c44e834f0fde25d43398a4510aa103c53d83c709aa00040ef88c300920f54234869d0cca08040f486f6822b037406f869c80930fac20440438086227c035889d069e005c0cd84c7112e215420780c30d0e226c4ba874d07a21a0455d85790b7e2b0426883f30d861ca452f895d070a25b41e7865303be1bdc38988c2808701ac44c80171136227408b8143119214f441c81af08ca0b8c44880db02ce15b44ba8937186e16d45448a3315b601940cf84d5197a08dc64e886d10ce21c45fd8c0f163a1fbc0e08bbd153e227c645834f020e2f1c02188fd095e2e9450c835f06b616dc3a28c5914e62ca408a88a5101a2ebc30e82dd13022f142558bdb1806305c6358b65117e09c424f804904ba0b045314167828625d426a8871113e041c47e816707b9045e448889b113a25d449b8867112e103c42a8a45022e0e1452f88990b26188c16287ef08860dfc0628bad04fe090c1cc8383075e227c1a782250375045e08b889883772264207874d062e154c35381cb03760dac38b84a3091d045e4488897148a2154207889b002e22744ba89370e9a1fbc44f834f022e224444b889f113a035c26a834f113625d439587250586096432b80490daa29ec62d411785ee000411582ab03be110c4cf8579022e))) (q (q (ReplayFast.packedGroup 6 0xf8a088cc9d1916227c61c8c0f022107164488601085a226421b848a8103067c0e28080825f2e9444c8bbd1136308c6128a6b04aa1c640974133980604ca0e1c8990ce2070a0eccb65196a24343fd41d5912e0a5c42a83a7075a165c32d84d103a902363f7807501b6035c3d684e30a45016602c808c8393019416340879806021a0d5cc9d1916227c40681aa816b2ebc4c08bc515422f6c5fa80b481a7322c44f880d175e26045e28aa101a62d9464888bf14e209c460b8421180609745ed876d0036313a0c6c2fd136904ce60b818d122a04ca0e0c599079a1b3c12341a580ea0a3430f4087982e021a0cfc31103370b741f3802904a626020ccc47509e21c520c8c0890dc9063664e8c2314d61c244c884048057322c44f82dd1092130448688bf192200ac4d78ca110ba2b5c6118c2514d632c438c88f681cf281450c80e6816b22bc53884c1016905d6502874682cf0fe42f0415f9846309453582710e3611dc24f412f825e30443af410f942a093a00ec4ab0039009e6018981182e009a05acc910169021e5508c8b115e29c4255808681cf27c420b40b586a60d541c640a389222dba04cc07700f22fda043cc8b113e32441a989af0eda09ec1fd849e81030b745fd802907ce300c4c08bdb00360422035cc3907cd012e4578a7109820e5a015c8bf06c900a660782dd182e0b7c1f3400f9142213c00740179142213c59b400b8d9a1772001c0170016000c0618ace801f1ac41e5400b913e002c0358897114221343ae889b001e15d4039400f8052327444d800300160644187801700d630e444b8a9117f6227460788a10aee066c06189a9163a289c5058993187a28640da805b001e15ac0ac8adb177a2a7c3cc8c8b00ca14e429a85b715ca2ca44528c5d0c3a203416e84c1174a2ebc5e28bdb1806305c16f8aa116ca00ac1808760805732f40b440299136002c44b806b114221343ae80811136000c00b800b032207e444b8a91113a2264187806b04fe2284426875d0aee066c061886b10ca15d44c98aef187a069459181b503720a8c2078357084a170c3be840d0f021dc42e9833d021e02c43a983690dde260c1c887e710121f7c096850f120600a401582b10d2a012c0f140818aea01ca030c5d3158100563f788a10fb601cc27b81ca8007002c45080151062000c3b18891002e2a440c8884b02061ac444b85790b0a160c17783e5035e01ac35c856d10d61d3c06b80db00c2226444887ef0986086c1d4818c80c301ac61e889a802b226c00a889d00061d8c00588a103220bbc364806b04fe25a200ac89d0006002c450801710e201ac13f889b12d2026411386d5002a18b429281c9132a265c0438a96802b226400b8a89001622844388003113a09fc03589690132005429a8a33058e2c7459484ad112e1f1c5788a3910961d8c11386d50b122074645889f1056303c432886b17f622443f78ba50b5618745de8b5b00c2002c450887100d609fc4b48003044e026436a889f05460202030cc9d00c22864073800f081e057c02d8a9f144e1d3c3d08c59037206ec5608adb02b21d2c2e58ae50f32260c53681ed18ba309c1c88beb175e094441f898116562ed4601885b078a0aa465e404796ca05a2013ca5902d100565198adb00c9000e001889e802722443048046801b228442781c11141000e00588a10eba000c00580268007000c00a8013001a005c035816700162284438852f112e2a4444e8c3d1135000e0058027002e01ac0b380030016228429281c90b12040c44e81911136265c61e8087152d009e450884b00e61ac444e827f0d92064403589691135000e005801700d6059c45085890206226400588a1032222746458bfb02ce21944358ba503322a245198af1112e1f1c1648017163a002c450889b177a2e942a4819100d628e45918c8b06ae09fc4b4822302ce162461c8c0f05ca009c50c800f02be2a7c35d85351652197430e8081016a2b6c5728c5d101a2ebc16e8bc5098205d46018c1705be2a841a58003112e103c18c88910fde228442581910faa07ec137875303761bcc192818f023e1e0430784030195000e65e82b5093e09ec3b68cb50612324453885650146000a0cccc9d00c2003c54f8adb151228cc57888970f8e0b2400b8b1d0a9228640af86bb0a6a2ca432e861d11221fbc035889b14722ef413f8c39181e059c0058ae518ba20345d782dd178a13040ba8c03182e0b7c5508b65117e05a465e8285052207ec17d826f16921d4c0dd818f033209441748a71196a32441598ca1093e32c433c827a82d322fc1d082b5195a32bc24f82ed02d209ea073c01700d6002c44b88910fde064444e889b147209fc4cb8c3d04de2a5c3a981bb010e063a030ca8914662bc444b87c70592005c58e8549001622840c8806b113628e45918c8b10562ef413f85891872212c60781b70eae018449d8acd006e0f7c0cf819915b6015c65e80650a6a2ca41f0865d16b60c6c18582070c3a09445e888a9184e13044c08aa116ca0e843ca82e9071e260c2518c808007206c00180e682eb2a2462c889b142605d417f883e81cf308c53582350db5020644b889100160644450801704fe01ac4b48223004e103c007858906321fbc51c8b2306ae212c4cb8c3d04de2a5c01a8753051600ac0c181bb0de613bc192818f0f02321c307819f0332) (ReplayFast.packedGroup 6 0x28141ff80df0eae28644f8846d0d760b1c2a487a9165216ac30e8897081e022c42788950aee2bc444c85e71872227c65e889d005e32741cc8a9f02ea09d462e878b010613dc1208bbd1516100c0608c790f32303c6018bb5182e212413d827f00563194605408397f62e940128b1d140a0ffc06f8757143227c423686bb0f522ca444a88990116225c54f817504ea31743c58baf0eba10c416385490b561874207884f0aee1f1c57885e7187215641868b57040603f40da8ac1018e020c4c140fd91322d5c44e889f0eba01dc03c8a7b01be26a43ab8a19069e2c7465e8bfb174a064c56d8beb107e2cac601808d1516072c07e810107aa163c52140eb85c6062c3d08969033a06e456089890b7e256c13c8adb05d2174c05d879915ca2a7c62e8227175e1e2c41f826f16561304601827b15420d2c0628c9d16ca2ef465a8bb515ae09fc4d640859122086427e83d508a60f645288085112a022c44b88990ab208645ab889107621824207884f0aee2274112889f069e10c41cc81370ca21664074408580a6062c04289da81930b9c05d8446818b2274112896904f2227c1a78319053e0b340588251068a0b4c15883590f7208fc1248305023a0cac104820d0c3d0236645889d113e00bc64e827b15422d945fd89a110b6303c015408b804a2274112889f069e225444c809916d61d8c045889d004a227c04c808d1636224a046c893004a2c745d28af1140a0ffc44a88970f8e0b242a4889d044a227c1a782e1193a23f442b8099191632f45fd889901be1d5c228807d031628640da81b913e211b454f86bb0f5205d459482750b56317430e8baf0f1609bc027808d112e103c2df82410e9a06a42178113187d023661c8969098209e413e82e9117609c4210825d0eda32d45b28aa104f6300c477883f15b6089a045c89305c6183c046804f012623840d7889d17f62c745d28a0507fe227c5b5876305c222644498a9f00861aec16385490f522ca42d5861d143227c40ba827518ba1e2c1378baf112e103c3e38af101322ef464e88fd10ae32f447089a9036a2b6c2df8beb0996134441f8b5716561f6c60187ef018a2a2c2178245011626843cc881b181e059a062c2e10221024e44882190fde05ea046c1b70eae23840468890809f2dac15682250132014c1c383eb018a265c027406d8186089414f83d3005e0d741ac89690f421bbc179875301d61512017c2a100be2a32012c893112a00bc44c889d00da2254017889d1132009444c8895005e2274112809280db227c1a7857f0bfa0b3c1868225085a156419783631662179c44b81b5014e184c3108053093a03cc4f583d90ffa0c743fa806d0712086425b80c3077a00141c1406d8ab20f643fe87f5061a114c5ab837f02e21f6c09b84970d161162002c0af059e25a413e8279000a008c3298381115a197c18a83930c6e265c05d821704d5009644f84fb11222774064850d0a16114c186857f044a17f4216855903520eec5ab83d9000217ac0a8802d097a023c101882b13ce30344a68025079a01b2049c8970a1a142c229857f0bfa10b43548559065e10545ab83d9059e014c4f583830c7e193a017c893113a226411288950bfa00bc4488219076213ec3f7869d0ce22d5c51583eb059e0a12017c899112a2274112889f024a028401680f3193a27741a78c8b140a0ffc56d81c9197a2fec5d2842d065e023c04989f11132225444e8225113e0494050802d01e626a450283ff15b607240328cbd17f62e9406484fb0a162a2c1e48a9f0352164457287451872196444784810b56187416781af015e06540b98969033a065c607835f06b609e4102802f006a00dc125810714322ef4454831508320422049c36315e60b3c0d780c3032a05cc02985c516d62a740ce8197181e0d7c1ad89eb05561ff4539862f153e02bc0df831d0086002c125816f177a2b9444788a515f618745888b5b184e068461c867302ca1a742bd84b70fd62cc41c18613000a194c01183810cbe0c54223837d006a0782028c05101263002092cba5140a0ffc56d81c9112a019429a888f112e21543e3857115e2227444f834f191626a444c82250bfa32f45fd842d065e023c30d840f06c6315415e8b770b8e0b3c2868a9f03522a2c1e485cb00a60b8461c859115ca04944f58c9d0cb22fac1cf881b188e16ac3c5861d181e0682142c05308ad09ce5028b2b13e21dca012c99716de0fac1bf800106fa09cc012874907661172091cc17024509fe42d84ce84f72b4416f426f981e0b72091c8af14e21304091425184a2224a0b3cc03182e0b7c63584cd10920dd40b3425996b6094c2d5810e84ab094c4a081a084a72e9444c878b05b60682128c129005e0472123c9f114322814572846d112509163a6894484870b3c0294105912206943ab81ff073610fc082423785ba1112115caa1115e133445d82f4803f2a244488ba511322edc5da801f135630820eccc1705be31940ec4227940a28640ba87208447305c0254221951a18b210dc64b112d057e150841a8097322c025889e82573274645889f15422d9445f815f0255079e44b833903ce165a108c1fb0c3d01ae438806a816b203405a41ab8672310c261413399160b742608c9d026504265d78bc5193a322c0d58bdb0982006c09d810901a5083e4a4838283cf161c62a41e3885e)) (q (ReplayFast.packedGroup 6 0x47603c81e4822f2e945de8b1d009228141ff8893153e010c35d87b116522d6c16385490b56030c3ab89f1143226a465e8895113230e444f8c8b053e2dac44e8bf9181e1c241a3861d11522a2c26083fd175e1f144c08aa1036629c460b8c0311de2b6c2094111913a1d0c10f41098c1e22741fb87430d6220c42798294820f054444e83f70e861ac41a388911442183c0a38532820306bc44e83f70e861ac4418834709b222443728a35144103f644b8577109a245c4df40cf8922225c1f88159036a1e8441e81928033006444d40c9885a3032024c893140a0ffc54f804315b62b92012cadb0cb1006644c8025112a006421385fd0e86012444883b10cf6226444883b104321fbc0e1837e8093227c00c8899004a225402480c9044a171419c84270bfa1d0c1fb83f5065e184420540c98e860fdc54a80838672109c2fe874307ee0fd419785070815012602481fb0191012621384db096e0ce435983bb16aa183460a87f50ff217f43a183f7085a0fd41978b31102a30341c1846708de194c27640199132009444a8019068e224200cc025112a006404183f711320ce42308893085613cc5104019913200940f1889f003208ec44940198106227c00c809911c206bc4494019819e3274041802517ba22540248af3187228645fc8c8b0e12303c5d28a0507fe22641a38a8b08e61aec16389f100c61ec44478b1d165216ac30e88a9098232f457d8743003206bc449401991c210c44f58adb0d1e1b845de8018819f020c44f836102e608c411780cf18de08844494049804a22640f1889f009208ec4494049804a020c5ee8a05174a1c2450c89f1113222541a38a8b0f8e30e4607889f01fa2fe46458bbd07fe11cc35d82c700c61ec44478b1d165216ac30e88a909821d0c65e804906c205cc118822f019e31bc6348892809332740248231045e04044f58019168e2b6c05f404999162e9450283ff08e61aec16389f100c61ec44478b1d165216ac30e88a909821f1c44c88fd02c6238421889eb00322b6c0244101886218b444940fd81320d3c11288e102c60cfa077c899112a0d1c44840d187361d5a041c895004a020c068889681c7191407740d190621ac44fe409d813a265a064c0d10602038c17c4083810622640f18024810700940418895113e226406483471121032611d8892810722640128895019232f4041842703cd020e5d28af1140a0ffc44a88970f8e0b2444c8923151611cc35d87a9111e224444989a9153e16445f6839f0b561c2461c8c8b113e2c740618c5d0eae2ebc63c86e3049e2cac0d180fd010602645fc8c0f0265020e44b8855081e030c1d283f705c61e84279808281fb30e414f82e516d6303c5fc898118062a8409140c9885a009444a889901fa225c218889911c206d4214842b081e032207ec3471121032642a8083822e130a03fc89107aa0ee2012c0c91132179c01281fb113a089422580250106032444e88950ab201fc44f40eb869205b203fc8930626089444a88990d1a0a9411d835f06b6224410c8b57035e03743b089b701a6288c4f1807f0072167c1df80b306fe000463440d39132090c0e240c9804a22745b4889e811b10c4216897e8107023444c85e7113a089401281fb112a225c5c0808d0ab2103c427889301ba0c4c44c889f04760be4448821916ae020c38a80c90dd9020e44b840f0aee213c1cc875d0d120c342ac80c50e7e2d7c3a9870d07aa29f43f286af077e1fe44c1808303021702064c7530e19031630489eb16760a041c1408d804a22745b4889e81170eec1b1408587d614fa00ccc8b113e1e2c069898100322a84175845e80b32d5c1f589da804b0094449402b87060fc429940258116009444e8225113e0d3c44a8899005602140618afd00b205440d7853d13ba288403b807918d206742f3884b0eba265c4638a7b03be1ff4225835f06b60b4c0f4831d1156032415b405997f6009458e8ba515e228141ff8895112e1f1c164854901861d5c50c89f108da1aec3d48b290b56187444c808b0bce30e42078afd1352213c2bb802b061a22741128c8b113e32f454f817504ea31745d7878b00b22fec5d28025163a28141ff80c30eae28644f8846d0d761ea45948895153e05d413a8c5d0f162ebc57888970f8e0b242a485ab0c3a226404585e7187215644d4802b197a1d7456d8beb107e2cac601808d15161fbc522817a811b030c3ab8a19163a2b6c046405985c6062c3d08969033a06e456089890b7e256c13c8adb0ba6172c05d879905d22fac062883f193a2cac3ae8bbd18061ff45da827b0ff21fd442d8058810b22642ac875d0125016655080588107103c0da8ac1018e260a015c08b004a2274112889f069e225444c80df0ab2179c0158b1b035e10c403b80790326212c3ae8a7b0c1e020c58d8077044a227c03c88c706b60d7c53d80df035e064c0a8834f15962bf40ce8c69132e077c22582d303d2049c45580c90b3d020e448821907621fbc1ea81cb16ae000409b865118d2166446680b30b6602a42cf86e50ac2095a015c8950116009406f8559113a089444c88970aee213c207808517f6009458e8ba5140a0ffc06f8757143227c423686bb058e15243d48b290b56187444b840f0116213c44a85770f8e2bc444c85e7187222741128c8b113e32f457e80eb13522fec0128b1d174a) (ReplayFast.packedGroup 6 0x1fbc1d8830d070600ac1a686510e7e0f5432f85b509cd0126024807511c206dc449406791320c3444e814702220fdc3a185570802271c2e586270fce2582024c0490186224a024c8950032006c40b889713ae227c438881110262064407889900921f443dd8b5700ce225c4eb8b570712226c05182a111262a3418c87a100da1092033cb3d09a2019c20784250ae61e842d1859d0862107a024c8950032006c40788191022021464589f11432227c4388c3910d622641868cbd163a2e9444b87c7140a0ffc57882c90a92205c0638c9d01fa1e6403e80d1044a224c54f804911362ef44d4846d02ea317457d88a50d762ebc36f8b110dc62f145ef8bdb023a09bc26080e30e861cfc5fd8c0304f62a845b288bf181e027430a81ed15b60764390873a813b014c03b8897081e109465580bb013a2d7a071c79915e2225c5d2889913d618bc1c1802b11762a2c63c8bb5180a09ec5508b65196a2b5c6588ca1192209fc5fd83f709be038a068c89d06e60fdc3a18645041d01f644a80190036203c40c8811010a227c06380fd0f3232746458817112e275c4f88871187232f458e8ba50f8e28141ff8af10592152444c84310856026447087a100fa02f41128adb00ca091c29a8c5d16522ebc2d586e317be06ac4498a9f11362ef45fd81b9044e25a45e2878b107e09e45ed826f176a0ba460184c104fe22ec13d8432818f225400c801b101e20644088899112e205c20780a3018e0a7c00c801b1132225440788171032204405183d306ba08941a78897081e0214435830d086224743d0845100fa262410d85d10b960cf406880531135034644c80d10fce22b43a580230eb612141c1898703ba070425340d19132108c34982d3075a0b341c186d90649031e0688749018e26242e681b50b82064c3078264818f089407680c7113503b620787a10db20bc2068c899112a006400d880f102e206440880a3112e021443589eb01a2225c44c830d0046226c06089e51306086c06387a081a30e0c4c487a1112600bc44d40c7805e224a060c32d06420c7a051c897081e22741fb8743013225242e784e10e22170204cc89d0e860fdc218891d08a2051c22a4085912e256c0da816080c70fc4051401b80c6226444888950036227c5b483471139018e00d889b03f6227c15289291125013e0688892805722641d88609087e00aa00ec899152607044ed401b9126007444c801b11221fbc1d888950c12086444d80ef113a089444f8b6b013223f4155856d00a614b442b8293070e056c5ab8c8313b60bf418182870a520c7a00ec893003a089444c801b11221fbc1d888950c12226c00c889f16d602643b1829f00a6013c396872f0772021454989d5018d013e44c889b003a089444f809900a6006c44887ef076222543048c39009e1d5c06f8293020a0fc44ed404f8036226444d801d044a227c04c805316d60a7c58e8ba5140a0ffc54484730d760b1c2a488950a6a2ca42d580ef17f6187444887ef0762182410c8cbd143227c44ed804f00c62a7c1f88b5718ba27543c582af181e030409940c780fe244c14087bd05fa17941c1401d8036225444c8891068e227200dc89f003a0264470801b035e224a00dc019113e007404c88e1044a23f442b8b6b0ec6006c43688670e5e1c9c396872b11321ce408b8895112e24b44498897036a006444a8899018606dc228840f0b7e031c24484cb09a2125437286530ca2197c3d3815a817b09f40ce8306803b006400d872f0e56226439c8117193a32f444a889d17f20fdc07f895306722a5451d8893113e1c246078b1d174a28141ff889900321cbc44a8923151611cc35d82c70a922f7450c89f100c61ec459485ab0c3a22a44a984a107ee1cac39c8c8b177a226c4d480c315fa00c4510807900ee099c130860f033a0fb456d80ed14f60cec085845b017a0d6c2dc8baf0f1629cc5d68bc513022f6c579801c81ff225400c801b0e5e1cac44c8893112e215444e83f70e722a5449680c312a6103c4b6810d0ae6251c26184cb07da2fa42df401b913e045c65e8c39003603fc04c88e1035e224a07fcc8b193a224c5fc8b1d174a28141ff889917ba225444e8347151611cc35d82c70a9228644f880630f622ca42d5861d09421d0c6078bbd113626a40618031144210c43078adb13d6237405e80fe8037006c03a88e1036e224a07fc62f04a5006e08b8cbd11262c74645889f193a006c54f8bbd174a225458e80c301322b6c1238c5d175e2f1444d8af1140a0ffc44b87c70592152450c89f108da1aec29a8b290b562d6c0878afd044a23f45b5815d033a238407f896904f20ba44d48c39023a303c12a401b977a2e9444a8a05143227c444c889d068e2a2c0318c5d07fe11b435d853516522fe43c58af1112e1f1c16485490b5618745ad89a91872322c44f8c9d153e31e406087090f6e300c48a8aa102562d9442d88bf176a09c400d813b093e0bac231411d95e2225c44c86f503462fec63c83471515045e5de8cbd163a006444a8ba5113228141ff8893153e01244d480c300861d5c35d8a19058e1ec44f88549165216ac5ad81170e721cac2178953113e322c14f805f16d622745fc8c0f07ee1c241a3861d152a22a45458a3b07fa1f144c084ab0246047429e4123940a2c741fe8af10182300c60b8c6b03660dd44248adb176d)))) (q (q (ReplayFast.packedGroup 6 0x2d5c427801510d603f420787ef07620c340c587a1158210942e585d1067a1dc43be82150e7e014c4d886c91012159c0364027993a03f40408bbd195a32bc5e282ed02ee159401340999132037c06d80d701462a3426b805280e300644508577002e227444980750eae0a3406f80db01ae135c0384081981e2e9450283ff0d760b1c2a48535165216ac5fd861d143227c413a8c5d175e1e2c3718081177a2f12041c0191142225c2bb8017113a213c449889f01861d5c2078083197a00240fd892905520a9c54682110f421d4c65584250a8a126c0cc40839872322c00c88a1112e15dc00b8b1d174a28141ff8893153e010c35d82c70a9214d459485ab17f61874061875713e205d450c827518ba1e2c13784c1175e227c44c8083163a28141ff8893153e010c35d853516522e9400c88a1112e15dc00b8bfb01861d5c4f88175143209d462e878b175e103c16385490b56187444e884f0f8e2bc461c889f05ca0c64017818b0f422b042628adb0ba6094439080b1107e092c4778c0304f62a840258c0f182d020e64e80fd019e1e645de8bc517b6300c13d8aa116ca05a46078c1680e32264448860917420d1c44e86ef0c56028a037cc030445016600c88a101fa225c2bb84510f4218ac620815a80a32f6c3838272803b0e745f68b1d0ea20ff400e8a88804b0fdc2798b92803b26a4012401b978a020200cc019003621dc44f801d112a006c00c889900a2055c4398b6b01062272028c89b113e006400d82a510e6225400e8893053e0aac1568099181e322c44c80e5193a32f461c813d02a618bc0ab85fd010622745fd822500e217145de8051112626a450283ff153e010c35d82c702aa2e940ba8bed0f62223c0378af3083a016412c4099912e15c442a82bc80df15c42e684cb04790146037805080b3224c50283ff153e010c0ba89f1143209d457d8c4715b6089a027c9d5009d00ee19781f4803b226c449801b059e225401d801b003221cc00e8225113e028444c832f00e223f41ad835f16d60ab443b85fd00a625a421b838300b2014444c80230ca600b442b886f10d20bcc2f680c3035e25342cf84950cbe0b62028c28d037a00dc0288acc80b317f444c84371122086402c848a80e3006c2fa80188077006c00c88950076006c2fa801880772264434886f0075012601b80c300e22e0201dc89d07ee1d0c2fe8b9b09be2054372802304261b4432986450cbe2ee434f866c803b006c44f803b00322254439889900922dac1a78225053e0ab428288571136014c44c88970ae217b4449802d01e617d443b85fd051e1bbc30f8997070e00742f6886f10d2225c2b8889918aa103c011837f139218fc4f240498032006c2f685f5113e226444a8873113a1d0c40a85fd07ee2e6c0248357106a226444e8743112a006c2fe83f71736205452488970ae20064437886910e60cbc3728c0d0c8a27943dd89470d6a0b840ea4049913a1d0c1fb88970ae201244b6838303e6074c36b85c304660d02024c89d0e860fdc26c89390da1007621b8c128037012400c801b1032203c44a8899018200740618892803b006400d880f10320074024889f102202644498151044a00c451089dd00f201dc546860f04ca29ec4e68985088e226c4cb81e88133012409e8899112a006400d801d102e02644498109144103064488609076212ec3f7855b0ea902763ea8ba08093226c4498049013a0e6c44a801b0032227c408881701de036c06b889d069e135444c88910fde0ec430482190ab22d5c051805308622a340ef808501d1028e44c88910fde1824143802a813b224c00d8019113201244488895003a0d1c44e8225113e0d3c10c855916ae1fbc1d886091022205c018843100f201dc0428a7b0dca2dbc2d983f103be108c1c18c690532071a024c89b0092030c4494049913e006c44a801d003221c4408881311320122048c37901a101260d38893006206bc51089dd0202041c03c8077033a1354634899714f6231c0ef844b119e07a4075835f024e22ac102859f060a0c2c10580bb06560b9c3c3401d8032006c44a88990092007444d88111032024444f823b112502464488609076201f644888970b9a103c2e087ef04d1013e0f589130705007644a80190036205c44b89d70092204440c8899061a1ed43ea87d310e221ac00e80491136227c11d8892803b224410c889f002618241d88347010a22743728225069e01f430a801d0e9202742d98b6f08460fc43814049912a226402488910c12028c048804f1741024644c88950092006c00c88710146227c03a88910fde0ec4304821910d60c3444b88111032205c4eb834716ae22740428225069e1b9403e84790f4211745b785b31126036c06b821d079a077c1be80911555028e44c804911221fbc1d888950c12225c00c801b1022206420780a30ab611f2051c899112a006c00c8049102e225c4eb889f11220d1c44e834f10e2089410c8b57081e1fbc1d8860910d60c34408881900fa185400e8749010a1b9404e8b6f0b660fc40ef842307060cf40e381cd117217040548013050602ec1cd8b8e813b10c44b4889a810b0d3406a831e803b22641a3889d16ae1fbc1d8860915261a4c00e802b02b61a9c4c382fd063d01f644c8897081e0ec430485c3067a0744349842301821d2437285b308622aa2036c9d71132) (q (ReplayFast.packedGroup 6 0x2c2bc8897109e0ec403e8559112608645ab87ef081e0c3406e829d0542281c062873f00f62264450855904322d5c44887ef0c120ec444980dd0af205f4546882d00ae00e42cf807308a61f3c04280ca80f70844315875304520c9c53089ed0f9e0e0c312882b0ace004a017cc9d009e1cfc607802f001227b43e7808500be1bc203cc079006a2a643b5852480ef1694259405f9056004c1c1886b0acd00f647489d1132900965028a1913e21a3a00cca9f112627c4113400b9132006400580238bce2282005c89b113200640128895013e02644498019114201dc44c8895061a00942bf85fd10e6225c00581bd011a01ec016884b0eba03cc0408b710ffa04c4415803d0fea1fe405d84b30b520322005c01911421d746078019114222542ac8025085a224c03b8899061a15fc439822d1056008c5d28a0507fe224c54f80430d760b1c005888f112a05d450c89f10a4e16ac00c88a1004a01dc439857f045a20c45fd861d112e17f421681af1132156404380c30bde26a41978c8b113e06b418c82e500be0a8405c80d90496047c01a812d06fa026c54583b109f61fbc290899909722d5a04dcc39112e22844398cbd174a226404d831518222ef405a4023805a1bc4010808f010203cc2298c15166212dc3fa861303e226c4011409f914215fc439889d10620fdc21386970d6208b420083d912621b9c4aa4099914221cc1b185590a16143428f408d8afe21cc448821909f61fbc3318a2b010e23c436388228047008c01d40878afe21cc448821911e22d5c053825e80ef009403b8019114222542bf85f080ef01dc44d408385ba006c1f38709130101de00c8025112a01dc21688a10bc621cc3ae86e9011501de0128895003201dc45086b1109621cc557407780ee07ec1468083113901de00c8025112a226403b842707ee2284418842d0afe21cc01f822c80ef227444a8899004a225c00c889f010e017403b889680bb2284449857f10e61d74116882f109614741778021085a06bc412802d0ab20c4c04780f3077612341678b31071212dc029861300760174011865f02d60012043c89303f6227c4ef889700ef224400c88a1112a00942ac857f113221cc10c80770919020e03a861e810303cc0a44077870a224c0d7809f113a0c4c44c807316ae00e4069880709ad0096012889480e719dc1df407194e204bc13f40698bce228202cc8a10bce2262012c019114200942f3889880a3179c4504045913210bc4a987390ce600aa018c0f700d1009600c88a10eba0092017cba517f61e2c5d78c8b11322f1400d8cad195e0bb42b28c2113022f6c0434027974a2d6c0878ba516b622645d7801b178a067c5488af300a1006e5ad8bfb175e1e2c00d40259136009c4498019114222640128891043218241d887ef109601642ac802f16ae01bc65e8009011a0bbc3ea8a1d010a1b945b783230b522072017c027004a0064450884b00b2327454f8a0515122264448860904322c745d283ff1126010c35d82c70a92322c61c89f10ab20d1c5ab889d17f601bc01880df01b6035c01784d7000207dc5de871506fe2e0403183a31432303c3cc862f023222943d8861d16520112018c0251122009c449803108621d5c50c80191142212c02c8a89191601b444f406f91221fbc1d8826913b20afc089864080db226430480630f320d1c5fd8b1d174a28141ff8893153e010c35d82c70a92164408c87b1165216ac30e89f1193a30e46078bbd16b60114613862f165e00a400e88e6808b2d6c613826f03360f9c5ed8981178a29ac0228bae80b3226444887ef0762182410c8893035e227c00c88a1017227442ac834716ae2274150802f006203842cf852f086200e4151854700c60efc054845304ae0f5c0428188805f22644488347113a182406f8ba1013100964498027035e2c745d28a0507fe2a7c02186bb058e1524645889f0032228444c80c3135206c451080af11c228640ba8adb0c1e10c403c807713e2156400e87450fe62ebc5948cbd0dc616ac087805900ee01e421888a1005e02dc44e80011096009202ccc9d00b22fec3c5802918062cac2098a8b07621fbc07c859f017602cc5468bbd00022f141ea8bdb0a0630845ab837f09761f7c1df8521063a1a92014cc3904de130413d8029154232b46578b650f3e05a46078c1680b322841fb8103067213cc58c4027913600644508897109e15dc44c830d1126020c44882190c120ec43f78559081e2d5c0138cbd0012037403e81790f9e01cc4158a1d0026028c43585a50e7e2b042e0866f0199009e61c8c8b0032228444b8577002e2c745d28a0507fe224c54f80430d760b1c2a48535165216ac5fd861d010601c44f88a890b22286413a8c5d0f1609bc2608baf11222bc444f8c0f004e226404182190032228444b80710ab22d5c44887ef0aee005c44e8893113e0a8407e809900da0a7402c8a8d0a8e02a450e84fd0faa04c202cc897081e00644508559113222443f7884f0422062c3a981bb0e1a1b2402c406d912e020c038801911422c7461c8893140a0ffc54f80430aee005c5448591113e0b9407e889d0542303c35d853516522e945fd89f1143209d462e878b175e226410c8891058e15242d5861d0f8e2bc40368a8d015a2b6c2b28721130220fc55088ef00dd01b644c80191142225c2bb80cf0ab2) (ReplayFast.packedGroup 6 0x2bbc14582e903b221244d08bb5151604ec01540019122086444f8001078e2a341c2852b0c3e0dfc2298a930ea6063200ac89f1126030c4b5814b06322b141e38a8d006a2a6430f826d15de060c14582cd01e203ec168400d932e0692003cb1d174a28141ff8893153e010c35d82c70a92002c0038adb0e8a2ca42d58141027e006c5448591112a224430488990762002410c889f11420c3465e889d0af2004c4cb8c9d0be21d744258c39034a28644f88559017e2d5c03780a5002a21ac006873f181e2ef4645806d004e10c4227844d08561c5465781ed0a62114c09b82fd0ea61a140eb870d0ac611c41ed400d9132225410c8b5711221fbc30483b1001615e44ed801d0429001e44a801b1122182458e8ba5140a0ffc4498a9f00861aec163854900122264450830d197a2fec44e800b0af2225c3d48b290b561874427800d187200843a4873f003e06dc0d28ab1181e07f40fb80330452135c36a894300ae098c56d882b0b3e32745728c8b0de231745de886b0f16020c1b6866f0f2a07b44c18006803f002400d8897001a30e444a88a117f62c745d28a0507fe224c54f80430d760b1c2a487a9165216ac30e87c715e22a24448889f197a227450c89f102322ef462e8baf0f162f141378177180609ec55084cd15b6009441f801f10b603f44f88a19151228140388c8b008e324464e8353135e0b943b6835506a1008600d8020801b228444a800d125a1da401740219132225444b88a1109e22443f786090762086400585790ab2276c5ab821501fa00760158021038e0c0c2d4894280372c7450283ff11262a7c02186bb0016006c56d874516522e945fd8899001201a444e813f0282265c0d2817513e226a450c801d0f16227c0098c9d18720b1c2a485ab0c3a322c65e8c0f005204f40a9862f177a020a014cc0f1132002400d80691872322c5fd8b1d174a28141ff8893153e010c35d82c70a92002c56d8745165216ac30e889d027e05044cb81a502ea27c44d48a19003a1e2c13784c1175e227c0098c9d018623a42f78cbd184215944c08aa1008e305c6018bdb177a2f1200dc895001615e400d804d163a224c50283ff153e010c35d87a916522e945fd889500362264004889715b62b9462e878b018606dc03a818f15de0a3444e889f017a00dc450884f058e15242d5861d191632f400585790052014c2988749006608a40fe8997012a303c4a1805500ae098c05583570b3e0f8464e8565025203dc18d82070de222a44c082cb00d608d41748097053500a64498897003600dc0db8bfb163a2e9450283ff153e010c35d82c70a921ea459485ab0c3a22543e38af11352030c44f88a1113a226402881a500ea07fc0c789cf15b62b9462e8baf0f1600a444a800b0af222641d887ef01f2013c0908479075500a6545859117d620fc5958c030052327412d863b05ae0b540184029913201446458009197a00a200dc01b112a03f4450401b9132227c44a80511872322c5fd8b1d174a28141ff8893153e010c35d82c70a921ea459485ab0c3a27c40ba8a1904ea31743c5826f09822ebc44b840f1142213c3e38af10186002465e800b0af22b6c00c883f1656300c13d8aa1181e305c0238c9d05ca0c640258565023601840584013854200f2004c8951132004c10c8009113a227c1a782a51122002c0a5814d0402050c44b840f0036225444c821911221824496842f008a01fc04e81130351006e1128855000222643f783b10016052c0a68201112a0df45468385042214ac29b875307d6320c1bf8303003500be44a889904322244304843500fd000644b840f112a182444c83b1113a002c2bc800103be1c540f485b307321b94010874916be093438985bc804322643f788950c120ec429983eb02b5006e17e86f280270024005814b029a227c152847f1125002602c81fb113a069450c8c8b113e228444a800b0af22264449831301ba004c474813f0282002400581411126037418981fb034a225444c81f9026a017403c40098432057c425875d00121c54218842d0002008432a81ef0f7e1e0c01a8a30801322644508895112218242ac806f109608645ab87ef07622a240058063009e1cfc00d86c90012034c036401b913222443f783b111420c342bc814512861f3c042805e80272e9450283ff00b207ec44e81a5143227c4449846d0d760b1c54f817504ea1ec444788a1112a226444f830d0ab230e46458bfb001615e444b839f109e02642d58b1d0c3a31740178431085608443a982890516004c60788a10ab210ac1ec8431112e0264207884f01ba22740fc80bd15de3274174870d177a006c38a800909a215cc4f687cf00ed004e4488219076218243f7871516ae114c03e89ed0f9e26d441585090026028c17e85a50e7e074410d8371094500be44a805903f622740d289f1140a2864449846d153e05d413a889f112e026458e8c5d17f62e941ff86bb058e1ec4447839f0b561874450884f11320c342ac8c39001615e4017889f00b207ec44e81a5112a225c04c840f1142213c06e83131872322c0058579174a22640fc80bd1252327402d82a701fa2a34607821115de2ef43a9828905160ba400d800913da08e419281b50dca273c2438b6f00720f0a017c89104320ec430487ef16ae2ef403e8063005e226444a81fb034a224430480631142))) (q (q (ReplayFast.packedGroup 5 0x1b242298b310ffa024c02984b70c260c743fa81bf000a00ea003c00111322254011800b0ce61ce40a18897125a21dc0458139125a21dc21d808b0226182a000c00b000e22740a5814d0002003400f8c8b000e22740058143112e227c42a88931352225400081b700ea273c0a5814d001a002444c8bfb163a2e9450283ff15b607242a480650a6a2ca42d5861d153e010c2a0878b04de2ebc3e38af1197a15e420785e7085e254c031862f003625ac13b8893029e007200dcc9d0732011440d8a8b0b222fac41f8b2b180609ec25588bb04e2127c12e876d196a2d946358c0f182d000600d889500122a240008b1d0016001c0a18a0507fe2b6c032853516522e945fd8893153e010c2a0878b113a2ebc44b87c715e2006441f8b2b180609ec4f88a19039215242d5861d04de32f400f8c391542133460781b3182e01c200fc89911221fbc44a86090762002c0a18897081e15e402282690ab621542e0401b9126030c0008b1d112a002c0038143140a0ffc56d80650a6a2ca45d28bfb153e010c2a0878b113a2ebc44b87c715e2006441f8b2b180609ec20781c90a9216ac30e8009197a08944b5801b0016001c4498001163a22540a18a0507fe2b6c032853516522e945fd8a9f008615043c58baf112e1f1c5788019107e2cac601827b081e27c450c81c90a9216ac30e826f001232f42bc8899085e254c42a8c8b09560e64022881b1516268442d8c6b03660dd46078848803730e4225889f017a215400d861f04da2bbc607828b182e0ba400e8c9d0456308c5de8236803b25ac112889301860a7c18c8ac506860f1c17980350305006e003889d0016050c44b8001163a225450283ff15b6019429a8b29174a2fec4498a9f008615043c58baf0f8e2bc400c883f165607242a485ab0c3a052c0048cbd151a0a8460781328003002c0038143112e052c44e889511320cc419b83350022213c2f3855912d6000458e88950016001c0a18a0507fe2b6c032853516522e945fd8893153e010c2a0878b113a2ebc44b87c715e2006441f8b2b180609ec0e485490b56187413788990012179c61c8aa1099a0cdc4b5844b109e004419a8331081e27c450c8cbd0186303c44f8c8b017a005464e80fd16ca2ef445f801b163a22540058007028628141ff8adb00ca14d45948ba517f6224c54f80430a821e2c44e8baf112e1f1c5788019107e2cac601827b039215242d5861d04de226400485e718722a84266840f06620cdc19a884f002a32746458b65117e052c4b580c3177a03f444f8c0f1352004465e8579086205f454681df03b604543cc80e3176a1d24424804111ee076200dc52b0c3e) (ReplayFast.packedGroup 4 0x63c07a863a801f322c54f8895174a226400c8347107e2a2c59581a301ce22bc0e7400d993a322c00680010e1230e4005896b163a224c50283ff153e010c35d87a9165215045d28baf0dc60b1c2a485ab049e2b6c44a88970f8e2bc444c83370d622e0450c801913e20d1c07e883f15162cac0d180e7115e3014260891515422d9445f8c0f0c8e305c3728bbd14e2101c648813b194226bc4a5836715ad003600681b700ea01244e783b30a6500366458c3900162b6c5d28893140a0ffc54f80430a822ebc58e8001112a226400c8347107e2a2c59581a301ce22bc60284c1122a04ac6078c168013000444b8855112a0fdc44c8743001615e4207842f073225240c88089080d001e44a80011522225a002c00b000a04fc0a08201113e224c18980c300f21fca002c8930626030c0058005029a052c1008007113d00160008005112e225400585790f96005a002c89711260c4c0618001112a002c2bc8005029a052c100889f000f0c0417c4005914220c4007400180022254449889d000a001c0058579030e06140bf8143029a052c4b58897001a10b430f87530c36103c1e08483005a096c42a84c4800b22640008009112a224c04c8897113e2284439830d000e22740058579030e06140bf8013027e00b404786f10eba0204079842d0ab2)) (q (ReplayFast.packedGroup 3 0x109c1fb800b0af22ab4498803e800b000444a800b0af200140a188a110621ac44258942800b2c744498a0507fe2a7c02186bb0f522ca400580070a822e945d786e3058e15242d5824f0296227c44a88970f8e2bc40028cbd135200041fb88990e8625ac0048709001a000438480091872002c003896b163a224c50283ff153e010c35d87a9165215045d28baf0dc60b1c2a485ab049e2b6c0a58895112e1f1c5788005197a030c4d4800f112e215400588950002227c0038009053e224c061857911320cc419b801110621ac45e0886b0ab2103c07e80150122019c218842b0c1e2aec0d5400f801e06dc03a80370092) (ReplayFast.packedGroup 1 0x112a000400188928003226c0028895000222441a38898800b002c0028007112a050c44c8001084e079a003c00111421ac444a8899000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080400000004000a000000004000000084010000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080400000004000a000000004000000084010000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080400000004000a000000004000000084010000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 76, 86, 91, 122, 157, 159, 174, 206, 215, 228, 231, 235] 0x8900080400000004000a000000004000000084010000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
