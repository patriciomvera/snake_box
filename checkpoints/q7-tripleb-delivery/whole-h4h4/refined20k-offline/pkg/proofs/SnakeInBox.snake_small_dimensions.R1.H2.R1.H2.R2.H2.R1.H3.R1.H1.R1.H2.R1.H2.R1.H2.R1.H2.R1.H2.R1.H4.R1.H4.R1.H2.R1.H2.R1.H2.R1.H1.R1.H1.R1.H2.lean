import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a6ed2a4)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xb215422815) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d636c6584b)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x10e18d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b616c2984b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21dc2b837) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c63857)) (.fork (leaf 0x1d21c434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x79072)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2dc53837)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61ec39833) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c48851)) (.fork (leaf 0xde1a433863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca31461845)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10317b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e891) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1568fc)) (leaf 0x1762dc59893)) (.fork (leaf 0xee1642b847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c71863)) (.fork (leaf 0xf61d439833) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1a432825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a224446889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21742a84d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e43b869) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xba1340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822e45b839)) (.fork (leaf 0x1b21842c855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d439835) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12a824))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x2023f478881)) (.fork (leaf 0x17a2844e81d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xce19431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15224444809) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1da1b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1816fb2a8)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c437851) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de33c6588f)) (.fork (leaf 0xea19431845) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742d84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x110a1f)) (.fork (leaf 0x1422644b889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x10aa13) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe214426811) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b3)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3a472865)) (.fork (leaf 0xee1cc31833) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16a2744a893) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63ac7186b)) (.fork (leaf 0xfa1d42a835) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12b826))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x4e01c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17def42a6)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa15422815) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x10616f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c4784f)) (.fork (leaf 0xd219431825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xee1cc33857) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2844f81f) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1131c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021f42e83d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xe21b43582d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1941a825)) (.fork (leaf 0x1c22844e821) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1578fe)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da39471865)) (.fork (leaf 0x1e61d439833) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc35863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722d454839)) (.fork (leaf 0x1b21e42c855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21d432835) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235469855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda13425845) (leaf 0x5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d232463889)) (.fork (leaf 0xd619431843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x10d1a7) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x184f022aa)) (leaf 0x1762d459833)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ca19431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x12223c46889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xba16c2a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1161ed)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1322240c809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2844e88d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21b42682d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2bb)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf61cc31833) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c234467891)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf21dc39867) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea35462895)) (.fork (leaf 0xd219c32829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5d03a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d633c6588b)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846f8dd)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x153876)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1aa1642a815) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1a432863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19e2444788b) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b616c2981b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc39857) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x10e1d1)) (.fork (leaf 0xee1bc34867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xbe15c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x10817b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b435865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda19416825)) (.fork (leaf 0x14227448821) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x188f0a2ac)) (leaf 0x1762dc59833)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219422825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x109147) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16625449883) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742a84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021e434859) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61b43582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23a4728c9)) (.fork (leaf 0xea1cc32835) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10714b) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2f44e895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1c619c32863) (leaf 0x123896))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15226444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6785f)) (.fork (leaf 0x1da1b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda19426845)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15587a)) (leaf 0x1762d459893)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021c434851) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ca1d432863) (leaf 0x12689c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x11018f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2ec5683d)) (.fork (leaf 0xba16c2a84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21a432829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4781f) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1b635469853)) (.fork (leaf 0xde19c31847) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f4768dd)) (.fork (leaf 0x17a2844e895) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842e859) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c59873)) (.fork (leaf 0x14622c41803) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ae15c23817) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61dc39853) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344678c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec35863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d636c678cb)) (.fork (leaf 0xd619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1141df)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x154878)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d6394718c3)) (.fork (leaf 0x10a16f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6384f)) (.fork (leaf 0xda19431845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xb215c2a819) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e324638c3)) (.fork (leaf 0x1be17c2781f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xda1ac3284d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde19c17827)) (.fork (leaf 0x15629451883) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x18c7112ae)) (leaf 0x1e62ec59893)) (.fork (leaf 0xee15c29847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf61dc39833) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea19422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1101bf)) (.fork (leaf 0xfa1742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x114a27)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61bc3582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b61742d853) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1d432855) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea35469855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x7)) (.fork (leaf 0x1ba2744681d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0xe619431843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15623445883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21bc2782f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a453889) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x185703604)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe1642b817) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1b434865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x106a0b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21642a849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744681d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18628c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b43282d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2bf)) (leaf 0x16e2cc53897)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc29833) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e234467891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x128820))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e2644b893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63d479873)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21dc39837) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6704e)) (.fork (leaf 0x17e2844f897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d636c658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2744680d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17aeee2a4)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa1642a845) (leaf 0x20238440861))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c6588f)) (.fork (leaf 0x107163) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1141f5)) (.fork (leaf 0x10f18d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc39867) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1be2844f88f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1ce1a433863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x104a07) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1887092ac)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xb215c23817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ca1d434865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a228448889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021e43a859) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf61b43584b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c54869)) (.fork (leaf 0xea1cc32855) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x2023f470881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0xce19431823) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19224444809) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba15426845)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x181efc2a8)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c437831) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xea19431825) (leaf 0x12681c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10d18f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a432849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4781f) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642b819) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635469893)) (.fork (leaf 0xee1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722844c889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x10c15f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x12622c41803) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1b43582d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde1ac1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b5)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d638c658ab)) (.fork (leaf 0xea1942a835) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba35462855)) (.fork (leaf 0xe21a433865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba14426845) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d633c658c3)) (.fork (leaf 0xd619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1962ac45883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1de1bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e6f52a6)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1d42a815) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x108a0f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ca1a432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2581b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4758e5)) (.fork (leaf 0xee1cc33837) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4b88f) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21642b855) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1151c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1b435865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0dc17827)) (.fork (leaf 0x14e29451883) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18bf102ae)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ca38c52865)) (.fork (leaf 0xf61dc39863) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d436865) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13a2644a893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c6786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61bc3584b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf21d42a835) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35469855)) (.fork (leaf 0x398370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x85)) (.fork (leaf 0x17a2744681d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a232462889)) (.fork (leaf 0xd619431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21bc3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde19c27847)) (.fork (leaf 0x1101a7) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1857032aa)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xee17c2c857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0xee1d439833) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ca19431825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14224447889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1742d84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a432829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1bc33847) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10218428821) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2bd)) (leaf 0x1722dc53897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec39863) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61ac2582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf617c2d81b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0xf21dc39857) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a433865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x6604c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d633c6584b)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a2344580d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1538f6)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1742a815) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xd219431845) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822f45d89d)) (.fork (leaf 0xf616c2581b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d21e434867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2844f81f) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21642b855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61cc29833) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x10e1c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10a17b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b43584d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214426849) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15787e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xee1642b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1a432845) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1a625449883) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba1542681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e434839) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac718ab)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x10914b) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1101c7)) (.fork (leaf 0xe61ac32863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19226444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1942a845)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1558fa)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xca18c22825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x11318f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10e1ed)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21e434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642b849) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e895) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x18622c41803) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b43284d) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429843) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2b9)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239462865)) (.fork (leaf 0x1e61dc39833) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0xfe1ec3585b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ac3184b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf617c2d84b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ea1d432835) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219c32849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x5b036)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1548f8)) (leaf 0x16e2d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c437869) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ca1b432863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a432829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b21642b855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ea1b)) (.fork (leaf 0x16e27c4b817) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae324638c3)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1021fc3b86f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1151dd)) (.fork (leaf 0xda1ac3282d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x18ff1862e)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1d432845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0xc217c2d857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1b61742d84b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1d432835) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x87)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619431823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fe37c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15687c)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61d439863) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xea1a432845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e43b875) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642a819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1d439855) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13224444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x63e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da39452865)) (.fork (leaf 0x1e61ec39853) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21dc33857) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c63897)) (.fork (leaf 0xe21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x73066)) (.fork (leaf 0x1be2844f897) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d636c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2023846e8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(finish h)⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dd42fc820a88173edc2bd8fb888133ff433a8ffe880b08cc32a43fda01a06e480743fb8f322dca1fac82d1056066a1f7cb3116b90fb643c8c3510fd0f963b88b7087bf1fe4542421184222dd21e2c9e313650ee61248b7e876b236449243ab8466199432843a78ad62fb42b643a592ca066a1cec3b516f90e6e0dc86aa872f0d0c19e8192872714d429e80bd0aee06721b4c34f06d10e360c7856486f72ddc0c1828e86ef1134224819c8417082c5ba4375925230e449643738eea2dc21b7c98d06dd0dc61fa83f703250dbe4c7819e86db1de45b84369868e064a1b2cb770d16029c1424363825a04bc0ce435b96ee1a3c055828486a32f7441b43398d1e192219bc3f307e2064a19ac92b16f90cce5b884a70663022c080432f87ce0f940c94257928e095a196c4bf099a0cae4a389b486530eec1e0819c864f40bc81f4247848e39da191c2471ce90c7e1238e72863b091c738430d848e39ba0e2c1c51b150bce0e28d8885e307146c342ed838a3612175c1c51b05074e0e98d7c85d3074c6bd42e783a635e2172c1d31aed0b8e0e98d7483b307646af42df83b2357216ec1d91ab50b6e0ec8d58859f07646ab42c78016353a101c20319f90ade1018cfa856b080c67c42b1840633da0ebc1d719b907b60f68ccc855b07b466541ef83de32fa0e6c1ef1979071e65781c7039a328214fc1c719390a0e5b588c485032dbc388427b96de1c3a13bcb6b0dfd09d65b6832284e726c461e89b484cb2dcc0568261898a047a12ec95d04af276c4d7425387da064a128c7b50f6e2e3204bc0970325093e0d1873512a61ca2126c12316e5092e7448e8b0493238c18e8b7c848f39ac0008e6c840f081c5ba419596da06440ca424596e6047c015812484832a8c5ba805716f908fe5118a250335081659e8a7c83f32dec1bf8047070d076e66a809919ad02c60588b7683b3354c0d28d5483a735c46b9819196ea06445bb41c99ac22f1c6b141c59afe06a46c041c39a7e34f46898bbf1a290436694810d1a55002e680800b03fe080c69c81c319da33f4686800b0406075c69c81c31a7634846918d131a2a342467d820519d5070e6958d2919c62ee4672400b847e09041018cff03fe33c40fc8ce103da334c0ed81c50392074c0ec81c3001640f481d8c628017002c63841c3838631fa0ecc1d91911074e0e98c968393072465341c5838a32da0edc1db198909066808d10847f080c0ff81d71a4a349c6898d151a02343467e8cef040b337466a8bb119ad071e0e38c8b034232320e3c1c7191d080e67981a719e907fe0eb81f919bd075e0ff820303ae07340e38cb1196632ac64f8ca11936323c0a98c8c840707bc66041ff83da333a0fcc1f903de076c66141f983da33420f7ccb9000632ea0f6ccc7034633220edc1c503ae32d20e2c1c9038a32920e4c1d3039232520e9c1d903a6321a0ecc1d903b640ec81c8c6083b7002c63741d9838631f20ebc1c5039a328a0e2c1c9038a324a0e4c1d3039232120e9c1d303ae40e481b8c5e83af002c63641d3838631ea0e6c1c5038e32420e2c1c9038a320a0e4c1c9039a40dc81a8c5c839b002c63541c9838631e20e3c1c51902071c0e49033206231620e4c00b18cd071e0e18c74838b07140e390352066316a0e3c00b18d1071663b81c396da31ca005cb6918c900260048c17001507060048c15001506e60048c13001506b60048c11001506ae0048c030015001e0048be1001500160028b9d000d06a60028b9b000d069e0028b99000d000e0028b97000d00060008b95000506960008b930005068e0008b91000506860008b8f0005067e5b78b6b171106765b68b69170d066e5b58b6f1709064e5b48b6d170506365ad800a83031fbc003417f8fa2000a0b6c7cd000505ae3a9800682d31d4400341658e4e000a0b1c723000d058638f800682bf1c6c003415d8e32001a0adc6f100050566377800282af1bb400141538dd6000a0a8c0070dd200120a6c0070dce00120a5c0070dc600120a3c0070dbe00120a2c0030dba00020a1c0030db600020a0c0030db20002099c0030dae0002098c0030daa0002095c0030da6000208cc6cf0011045e3668008822b1aa400441138d4a0022088c6150011043e30880088217183c004410989aa002207cc339000903ce19b800481df0cd400240ed86660012075c331000903a6197800481cf0cb400240e586560012071c32900090386193800481bf0bac00040db85d2000206bc2e700010316171800081870b7400440c1835a001205fc1a9000902f60d380048177069400240b98346001205bc1a1000902d60cf80048167066c00240af82ca000204bc163000101fe062800480fb030c002407b8182001203cc0bf000901de05e800480eb02ec002407381720012037c0b7000901b605a800480d702cc002406980fe0002033c07d0001019603d800080c701d4000406180e6000202fc06f00090176036800480a701ac002404780d20012019c067000900c60328004805f018c002402d80c20012015c05f000900a602e8004804f00cc000402580620002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x1dcc5b846cf90f62de2366c87716f11b260c88b6f0fcd1b1600082ee86eb0dd45be46bd925e2df235bc92d16f91ac64948b7c8d5706940b346a98346020207fc0ff16e104060808b708207040c5b84107820e2dc21bfc37f16f500d60d08034841b08345ba437d86fa2dea19dc00506751a9e2b38b7e8adb15b45bf4617835206ba0d6c1ad0c2d08261048b7480e3000c03842e1834a1f4a144c28916ed0a2e1458b76850f0a1c5bb4007800e0b82146c28d16ed0ebe1d78b7c8d4b0e1c5bd4385870a2dea1c0c38116f51a8e0e08b56876f0edc5be43ad875a2df2350c00916b904860908b72823f047c5b9469f8f3a2dca34cc1a30e511a5e3d08b728d231e645b9468d8f3e2dca341c87f16f119fe3cd8b728cf321e45bc42dd90ea2de215ac0090da107be16e82b51a8e352469f8d3d038619e415a8d47038634f469f8d490f5a34ac6978d191a0207ba33ccb71026a34a46978d191a0207ba15ac2b50cf219fc15a8d0103de346c68182b10b46076c15681cd0b920a7c64c8ba3193519fe15a8d151a3234040f746799a26346468081ee897b3cb425e8f2e8cef2de444884cc8ceb270c139467196fe1a545bf818f03b119be06a80d3032519a65b8888b0e760dca323cb7503060854108463d96e60b44028811e8c6f13ac0c94125824a2dca31ac05d033917262e48cac8813102480146318812400215ac2b51a69076e0ed8cd88b47168c673462d96f6010c02f83808c532ddc05682d10509189e7ee8aa51fbd187e76f83c31dc1165e0d183e30b2d186e16b84c90f2e048230cc245033903a65bd837f01d20e0230ac90106ae26c2309ce5105ae393a308ce231c0e37fa1c1c38316f5183e5b88101177a03fa2b7c31b0add182e0c7856c8bf72dec1c38ba1070517d6181840e8be72ddc14682850ada01bc28c405980b21c2c5b945ef9522160a2f3c3770bc30f5424a8416841f083c5ba45db860619cc29a45d98606198c29a45d78d2a0a122e9c5f9036a170a2e5c7f50ff6066a2b4cb4f0e010b5e5bc856905ae2dd22b4c8a716e50ece1d98b7c8a9b1ff43ff819a858f139c2e6853483ff15a45bf41d98bfe15320ebc1a10de902be05780df0325074e4a9894f033504a65b9824d176e04a20e4c44b088e2e2a0e2c9b3188626ba005c1c90b9607140e981ed1ade07640058d0103ae342416381c31a39002e16381c303fe348469b800b1aa1172e2d98d98839336ac6d485cb0392366a2e5c1ed1ad60ba417982df8b66365a0f6c2df0b960ad469b81ed03fe348a2e5cd4d056a34cc6948d2b1a9634fc5e08d3c856b07b468f8d0103df071c68241ed838e075c68541c7856a172c2e981ed03de17240e345d383b6336a2e5c5a319d117262e585c916e632a43858caa8b972df45ba8cab00b632a22e4cca900b232aa2e2ce5d000e397a2e0ce97000a3a622ddcea512023a9a2dbc5b716e63da42648f668b6f3d9c2178f688b6b3f4c2728fd4856f407c0e090208407409c004902883ff075c68782030b4607fc67641d7856e16d40ed81d68b6b168c67545b39b1a2de44008d8e84973a2c1258b7f06423a22142c28516ed169e1d2819b11e226ba2d2cb750432013410545a399c602c4672459d9a7a34fc3e287bf033d165e04680808b231be43b8458d833e162e0d3819c8b130c541aa82ee8b0f23dc1e2458580020d1417c82ee8b072a1461f8a7e8b033edc2c88fb88aff1be437a457d92b21ccc394456b8efa0dca2b1c3d3079606722b0cb7b0bca07e22aecb77051a0a14052819d05420a745c5455b96ee14342acc0a50339155e5bb81870a1d094e1f48252851f0a3c5bb455380d601bc135455180fe01e4135454f8872039421f426196e62a8c120826116f9153618d85648a972834507819a82d32dcc3cd81690a931e9c0cf4547845e08c40c9454596f60e1c0fc853d0a6a03cc05e819c8a87038c0ce45318b8e17445c5452f8eee2dc2295cbb304dd14a60da852782ea08540f34271852a05d413845238462020228ec8f311f2066a02cc05916e9146e2e784e90a6914662bb8579033914565be83b3076e2ea42178b7282d32dcc3cd81690f31144e19483808a23198c27386548a1f0a54146450d850a0a2c05a8507852e0672282c7c10f862e32281ca5914aa294c52b819f0f761ef45c645019f6e296c7dc44ff89be29f450d8b7e89eb09ac5d6826e89cb17845bd44dd8af205dc29d44db96fe0c4c2bb84d98ade2f342b4442587b21092202c68f0809135e5a18967135d13563998770874b259c1d244cd96f21fcc4158876898f401434d90068983224443b44bd9336265c0cf44b98ce6103a25acbcb041912ce5a3887a8963286450b819a87630ec45be44af9b8e3772255ce1305363852251c9e31375049e0938b72892f137c216449396ea08445e6820a890b292461c8a4c88f73f9c0d68fe888ef139c329444f9e5a113c79744719f6e3ee45308a63033d11b6168812888d304a45b9446787b21932230c3d90c9d048e5b98bb50245117e7818f1483573dd40d58f7688a3402422844598cca193222bc4e70c9511565bc8b4310f5114e5be85f907610ff61fe901288a30ff4808443394aa294c5c6442f93e2131c5be442d8cc6194a214ca4b16fd109e3fc8b3f15091096331864c8843199c20fc2330c9d10765a189b48837104c5f384148833) (ReplayFast.packedGroup 6 0x1ede25d80cd091d12162428b7e8f6b1fdc3f9819a8f67138c270819289f713ec50d8b7e8d570b5c0588690831705bc0c586aa81132dc406780888f630e045f283848f5f2ddc14b87ab814a0a2239ccb710e721e941b9479b940e28240cd4225940e1e6a10fc21f044a0dda3d4ca5714b2067a3d1c2d70d9d1e8610c80430dbd1e7e5bb828d17760a3a25acb75096a082a3cec7f915222a223cdc8bf0b1118de27486368f330b341698b8a8f1f05ec2ef83030bb630142994039807203440d980348f1b0c64362478782ee079a3bec667011a103a3bcc68f0c921dde11e823b032502265b882bf011204023bacb7b007a1d723b9c2fb0d891dc616b82dc8edf227c44186ce8edb085410c837685970b2c367476b85f2064c0b884ef04761da60c486aa8ecf13e427b81928ecb177c0bd81df83be2f440f04763842a08640ce4761812a103a3aecb7b0606177c1bf47598cc6195226cc4d916fd1d5e021821903c917be3fc85ee8eab0afc0b781e0807700ec0df80348ea70d741af81928e532cf447f89ae8e3312a45bd4715938a270c5bd8b710baa01141c04705889e3cea380cf951f510c767c48f5d06391bfe7998f468dfb3c2479146fb9e123c7237acee51df51bce75c8ece8b8b3ae476a45bb8b8a16ea378ce191c5d1bbe70c8e348ddb133c70146eb9bda380a361cded1c110bae1758ddc859f0b3c6dc469d9b3e36e2309c2cf1b6517266cf8db28b6f16dc2e487051f1516de2db8f968b93172418e87011ebd17262e086ff1e9117062da86fd1e6916d618686fb1e3d0c3618686f51e150c3617286f31df90b9615686131dcd0ab612585c11da1092e12582ad05ca0c34740424b84963aea156c5b3055a1bc472345b38b461bbc71845a38b1a1bb470d458d899e1bac70244cf899e17246f744cf85d616d46ef42eb85d616cc6e442eb859e0bac6da42cf85c60b3c6d043d3870e133a1e5c3d3126e25041e5858c89a3258c39881a3103a1d24394447b96a21faa1b3cb510e290b665a788c681bb0b6406e432589a20c92193c4d106cd066634e8198832f1b0c0cb41c7838e1c620edc1c71a5e076c2d18d4485c7071c17183271a61102623d84088e171c2c204471188f61c423a8c70b0e211d3e7da8fc48e9b3ecc7e2474b9f6a3f0a3a3cfb31f851d167c88fa28e833e447d0473f9ea60c8a39ecf2b1e7d1cbe7948f3e8e5b3c0c78b472b9db63bc2393cedd1de11c9676e8ef28e470bc476242479c76091a390ce3d048d1c7e7088e268e3b37946fc400b8016375238dc00b1ba51c6669782e2838f1c640e38d068e33340c68d4203a02e080a179d01504050ba680b901a85bf405480d41ed83da36f214fc1ed1b75002e0f6800b1b7d07be14f8da283db1c6416f82f305d207bc0f68d6c8e330a7c6d34717853e3692101d01904050ff680583fc88133fec20447119ff21022318cff70c611c3e7fa863088f73f4423d470b9f9e11ea2a1cfcb0a8513267e484c88b6f1c147c343239eca0c8a18fcf63063d06ae7b081ab0b6e3dba0d5c1ab1ef91c1638087051eb616dc7b5470583563de2380cf450dff3cc437ecf1b0df73c1c37acef90de73b8c309cecd0b83092c75b42f19d0e0bc2176ce8505d90b9e74182e68b7739fc172424b861a16ec2e08e7d04963a322e0c5c11d3516ee2dd8ea8848f393412342db9c960b6a158ce490561171672282ac861b1bc418685c51c86184c72945c58b8a3982378ce2d0ddf385c376ce010dd737ac2e4cddb0b6b37142d9cdb105d70b3c6ce42e39a86076a167c5a30b660bac1718d651a820b3a2d9c5b31b21168e69683279a06345a0e6cc9b03990ade64c81cc84070c9c10182b72049080e101902c864f0c9c2d182b72045168e101902a88f711ec7f285b51fb511ee23d8fee8a87150c7f185b51fb1150e23d8fec899313247f085b51fad132623d8fea86470c8c2db8f72864706ac7c0431f863e16dc7b8431f83563dfa18ec31d0b6e3db218ec1ab1ef50bc6178831d04963a5218ec5c11d450bc62dd8eb085db0bb4178824b1d250bc62e08ea085db16ec75742e785ce0bb41258e9085db170474f42e78b763ab2172c2e505ce092c74742e78b823a72172c5bb1d55091e12382e50c26396a172c5c51cd10b6e19182db0c26396216dc5c51ccd0ac618f82b10c26395a158c5c51cc90ab618e82ad0c263952156c5c51cc50a7e14f82f103de35a4173429f8b6636520edc1db05da0b9416d8d6683b716cc6c941cd8562168c0ed82ad039a0a7c2e4442f94261f6c40d82e0870f10bc2648b7285df00045bd838703f2150c177450d8a1a2dda259c2d70965148e0d180a70a45059e0d281bd0312059a2c4c00111e2236c45c408183460224040456f96fe1a242b7457f800216222becb79168621d2295c1a30af909c614a81750a5609c223bc66308ed143e0d0857e8a0b068c05580808a072ddc0c1850e87df294c52a85050a05002600483ee89ab13545b846e983461ca2373c43f17da1102372c815049d1b8e2218bb708791b865b88773183a0db20d7c1a90af2061410a8177035d1b7e0f18bc303c919463288c010c99048e091812687db0fb45bc40c7834e031a2b2c56516fd1b7600088b88db7293c5bf46d9800a23ba36bca4516fd1b565268b7e8d9724945be41c183821b2a082c10516e11b4e3b88b708da3))) (q (ReplayFast.packedGroup 6 0x24b676f8bf91dc11bfe37f831c92573e6c413492991fa1532493c05716e9249603d826a92472d345bc491f8ffa286453e491b93c6270c4dd491983d22e940f34917920e066c47e89ae820b04145b8434d869a2dea489c0ef03392446134807704dd05a65b88d1502d11fb62a1884f0fd908fe11f88fd0db9141e14a8506921f2dc402282bf01fd24361f086670ca9242e2b280e70ad9242634582330ca1241e4ad895f0335241647e895b136114461ec868f0a210ece5be83b317d20ec2279c4f30f191be637c81d69207254447dc9c313610ee670983b91c29223e44789ae91df2dec1c18be3070123b62e68b7a808f011c02e80fe8beb1c644e185f516f523ae05486a891d303240658192913315ec2cc8b7f033a298444c48e382de238a316c0e90c5a0672473c719136923964278f9c91c7190431d8b7502ce2dda46fc0ad1171234e2fc8206919b0bf40ce48cb813209aa464cbe30825231e45d8820918b0c0445b48c1823e2ef409048bb820e1b8a45cc43f17d210f245bc417175e1042124c8dd049122d65bc87b50981229e099812b114e2de2459c05708a522c638c89b0915f2dcc456c0ad087d22ae0568b729153222c39d86d2913b175444e48a791121ed436648a3936a09cc28a48a1902e2bdc572489d808a0782289cb7b0682144a44cc003033d225646e86dc912709744ed888f91ee169a446cb77051a2ed4144488596ea08345d3820e91072dec25387cc8e5305cc29a4305860a22fc207422d935e1ca4441422b845608b40e4488391fa0fd2019c0330052083243fc2d116ed21f6168820690f328145898ae490ef1b3c16b821090eb02b4090486f82ee15e429f45518aa2024c209424d849a01b408f486990d209142a7819c90d73b247758eb50de521a65b9812d01460492080c10100ea040a433c4c5015a10e22a4c7a50a9102e60f080b903c5219613480bb04d9218e5bd82fd0d49218607c819c88af23d4412405b8cc6115a02cc05b00b22df242fc5cd0bb521762bb885b85fe14ca0b4c1c305c605a4694480f8cca203a42ccb7b06fa2fcc1c2485790ae103241fc095107e19cc42bcbfb081d20964f189ae8fd306a40cf470b860a2dea0f7c6271b5e2dd46cd821d03de36dc6e542b7856e1c2a39fc8250e7d0c763f488250639132615b84c88b6f189c3f48825039a15cc2db8fac835720940d547178c4e1c5a2ddc5730b75092e3138573039a092c76a42e78ae60b9a2d1c627039a168c71a42ed8ae60bb2391c5730e450a7e313829e90ab189c0f742cf839a189c16741ed8c4e07b2186c1cd0ae6189c1868f1c855b189c2b981cd05591bb631381cd0dd9163631381cd0b1916d60e685730c4e16d2172c1cd0c4e15cc1728efa8c27073431386128b67189c0e685b290a7073431385a31c5d0bae31381cd05d50b8e31381cd05c5070e31381cd0385133e31381cd099e382238ec00b0e391d4615b875088130adc2044711856e1c422a1c2b70a851d163f487448e831fa43a0431f904a0c7a191c8251eaa0c8a428c7e91f19213e3f48f8e909b0c0c24a83d5081d212e0c7828c909312ac71043b990d621a40cf432196fe067c3d488d50851041e19083b8820b041c5cf8104908f08245e98210908b011415f876487973b7c1e58ee0908729c453b86cc90830d141a58192907f0254339840c883f1a3c20f483d9a7e1eb469e41db9e0a113c0ed483b96ee1a540c78286907302c45bb869b051520d60e686271b5e0baa419c38110630ef41df8b8a905f276c4dd482996e2040c5d68106904f0adc7d8880d0e9e1c442a1882387fa1c3c22888228e37153453e400b8c4e1c6c005821d1b59002e14f800a8fd33e0c27d8f848c4f35840be8d62856f189c5bf87e916e907365bd82b700920732412cf5909523d5a411d01d040520865698acb0dad07660ec8b7e892f1a2424b4787842a1e1a3e2c41b0f8a067240fc38713be110a300c6010be22a1a40ec31308921b8a0b4cd3f026a34f2025cb73033e1c1c0b44037806e012c01a481b96fa2dd40c786b70d7a01643008206895312a45bd4811807a00d2407c68b0ca9020e04e808280132c3c004480d9f7e3f042058fa51f55202e45d86dc845337041148dc2874f2dfc0c28579074d076e78681c79e423cda0e1c1c70386076a403cee9100b3af4769441b8122113420d421d9b8208746e1445b9e5a116c797403f833a1d8c01f87c68fd71fac5be48019f323eaa3fdcb73015a047a124c24908851fd6332865480132a9c00447f38c022dd2358c35906a6064a2bacb7d0d6230dc19a45739cf20c1c73d414f8aea15ca0a4cd3f1a7a05240a7819c8fe33c9479d408381061aa23f7c05500711fb67ce8faf1f7d1fae4708aa30d791196232819c8fd33f743008fde8ae715cc5c547e79be2381a3a1c7310d311a7e5b987a50e861a7a3f2c6670c951f8e2e785d28fc31d2434c47df8c521f740c886d68fbb2ddc34a818f0c511f6e49f893b17191f665b887a50e6e0dca3eac6490d1e2dda067c0cf01a2064a3e9c07b00ee041a3e8ca9d15162a1a3e7c8c10b111f365bd85d5008a0dfa3e5c28917960a2a3e4c799041d1f1e0f18bc503d11f161808449082d1f0e34784208ad72dc4399856b0dd11f0616e8c270d9d1ef616186ce8f772ddc14a81830f3d1a4605880ad0d211ee645e88cd0db9) (q (ReplayFast.packedGroup 6 0x265c68082ad0dea22cc1724823898e1c444114a9d895637f2355c175123202fe05f826e8aaf2ddc0c38b77052a155c355828895332a443fc8a7e8fe71fcc2f88204952f278c54ac8f513651bbe37782b0951301145444a9386fe2a365f7837c951305c453cc5df03c102ee05d879e94ef03e4538c0c1033929be03e805d1225130e26182b494d72dec2ef837c93ab05ec4ea48b39d9224b476544c7898e2dda308ce0d0c2108864598b7c843f087c11081c8854f0a9c5bb4a6992461b32532c1b716e91da60b8876894bf375c11a8dd890932ddc6ff8e0b1091297633183e10c9508d611a8b76949f0fac3478a1a949b010c1c04a1b94361922525c13f0241014e029819c94931a4c15a4a1d8d1e2872523c043078223ba522c0430a25008e181896300460dfa521c8e51f5d23de47888f70335290627384258d1e1092163c303058d28ee37885ba94730c0c331853c946f01243694a35816e03043cf4a3386061a92220c4411776110a3d5c68f0f550a8e70982a31c2928be332826e907f129c41f4a2d8ec628a60bb81e4944f066c48386dc85c71a3c314416782e6059a0b4cd0105c605a24e7cdf31c0e273a230c68f08c128960e989b09447214476b405b8cc6139c02d8bdb0ca51fb64b787ec94431a3c1ec86670c9a30342104a1f832602ac21c4a1d89ce1ae41f587f4943730243274a19902620540cd42ab86520aac4184a1382f209aa171c2e3038620f46954a11912219e2499ca8518822a0a2a8c3d90cce024c2a8844d17c6104236ac42918761b52018c03100ba0e0a41fc303107d14be29783731266012416181e08b9712442e54a0f86361a54433438b96f60c0c3ae838b06f9282676f85631dc128161588e1d1c65280676f87e91dc127fe38c847504e50f5e1eb819293fb02fc0ce49fb87b227c24fcc171108127de21c8bfb087527d603d819c8457010c11586de93e7076c49f49f186ee207421f80a3033927be0b8853493d3103c03c84168563266415845bb933216ea16dc99905b51c864cc8720848f266412342ad93320ab2172c99905c9279e18586c493cb1c6447a8b3d0789278650a89dd95462a1a4ecc6370b9a170a32fcb79167e19da32cc0d500a200d22b7c6590cbe086a2b2cb7f063615bc05b856480cf0cdc326406580ca019c1424571831e15c21f9c44300e610e2040c23907e602a404049d7941e17ba4eac67304d127462728a2909f614d24a0cedf12823b824e7c4ab1c39198633081c08e033eec7de85011f261c0244ccfb71f72298c44c49cd95e621e24e5c2c30da5272638c87cc937b0a5413740bd817a14f24dcc29905262e2a4d6c60515460e32234c0a108d122365bb8295030e22324d4c9a916fd26ae302859f1509095e47a8256935317fc1c649a586522dea4d1cb79167e0b724cec79f052a156a4cdc0ad097610e24ccce41058638fa0f6c1ed1b5e36da4cbcef707ba3bd244ccfb711323ee2302c6050fe62df44cacaa316fd264e5be830f088603bc1ce426797ae099a20acc411369038607080e5082903b607c80ed08290cc65b88193019e0cc21c6cb7f0d160e32307cb71094e0114307421b8436085c5c5499194160fd457249578e661a6249cc19d0a0e024c49ac9351272255c063498f950e30a453e424596e612ec122498d96fe07642ff831b180a1a9a4c5cb7b092a0c0c0fc48fb83a623ea4c4c1d30db926064c081d6930b0904103450f8266143a2e5c49b1715089e0d485488443088411383768a1f172c2874983882a2ecc20b498180922dea427c0630be91c7e38f8e0b1bfd20ce49186788f93003c00a8253062a12dc21c453196f614c4419466b83922e2c33584108e8b2dd422584470eda1f223a0cb7304a612ec2a786188be717cc5bf473f8e7e1d12191c3230e890b9e191874085630ac4173429f853e373a0f6c1ed1ba11d16427874485e3213c7cf41ab83563ccc7a642ed85da15cc1788ec6925f0bb4761485185da3b020d5c1ab10a10c7e7a8831e8c0b18145ba481990321fe444486cc8f3723443cd470b828624ba0a2c1451446147438586dc845b2cfc11647e1896e0e1c44d4735928e1cd43f0496b828625aa3b0c6730ec11f3e50387ce8fab205c40c87d48edf1dbc5bc497f902a1cd434c418b8362062a01dc34f007510b650a8a1b0859182e5bf868b0c1525f64af87e08fd324dc2b189410fd122662cd889892f713a41eb82fb0afd211e4238b74801327a400444e189c20fa418c85848f831f045bc456796fe038c07985668f631ec45bd4225929e0892141c30705051a7638b869c9137270c4da443388660fbc44d837292f323fc4bbc8fd033525d60bd826692e30da4362496f9e9e0c7a4b6c05500691dce3b9819292d704cc4a488dd125d25a641886a492c713b427781928def1bdc0eb448f897e123a195c9c30655049e5b98125174e049a4b0c73f0e8125662808b7e80b301645ba446996e604945d4846892af01ac037826c928b280c551879c92873cdc49fc8511e9606aa3e5c01f002e2ddc28380a10f9524f61a08b7a827304e43d68b7292771f2c5bb493980f201fc136493580ea01ec136493396e20dcc60c852e924f249c30d440d8e32270c206830316f5052600f801d1a7e34f40a4813916e220f45b9492580ea2492498c8f5135d1e6e3cd88bd0db924be2a588bf0db9) (ReplayFast.packedGroup 6 0x208a0b1cb7d052e141c194809f861e0e72003cb79000e120c239847d091212345b88b7f16f61abc04f8b7b0d76181453284f311fe2dd40d98163140612c40d185e482c7122424186050d76299427988f516fa06c40d981630bda07ec0fe8b7b022e11cc49984e50d4a0ef43578b770d1e26e4146409f84022dd413a8399013e20441a6409f8402043c5bd8b71022e270c1c783991022177c1008b7b077a2dc41bf8049013e0ca40ba8527156a0b0c5c586d30cb60abc5684275821e045c241847d09121aec5bf860516fa181c47a8aa50c1a247c2798b73064a1ffc32c87cd0bca19940bd85df0026068c05485350a66066c31580f311b609d421c434d846e058a04fc3f30c5619ec0898831156a05bc0c98085013e1aa2100caf916f5058e11c86390226064a0aac4fb142a1162089c3150d89001e003823316ed001e0b18b7b067e2dd45d586030bda2de45a48b71069a0fac25b89c316fe18144cb8a0316ee1a3c08984e50bc62e945438a8511ea23fc47e892913262c242e582b916e21ccc5bb8217059a0a4c3dd855b1276001c0aa80b106e621b44ab411396ee1a3c5bd833f1756180c2f68b4916e20fac25b89c30f4208042938215030605d43dd829505860ae416086df05ae185c33c86cf12d2012408987fd0ffe2c1426a844307ea25e43854b0996ee1a3c582829907ea24ec058852a8e17041c385420196ee2c2410082d10f5e2dcc0ce8aa513252c265bb855b15b2264c0568aa516e5172e5bd833f0b9620c41c24b058cf6196c327496996f60cfc4b44661858219824cbcb7b067e180c2f6866502f6177c29989970bca2ddc3478ab7015624ea4cbcb7b067e265c01e8b0388ea0dfa403c80715892be63528ba5070923ae4b187f48bcb19940bd85df12c614d21a6cb7f16f61efc3028b7f14ca2de45a484f316f60d345b885e516e62a941f58163096e24cc2728b7704661a3c5ba8bab03fa07ec4c987bb0f5e26741948043070516ce2d985ba8bcb2dd40fd85e48f7f13ec50185df153d17965bb823305c514be06980a9023d13ce53e8a8109fe280c2728a9e82c72dec27984bb16fa23d45b889c316fe18141f5816316f62df447a860514ca2de45a48a8114fa13fc2f28c4f153d058e5bc8b49123e2a943e6866502f6177c29a84fb09fe13bc276866f16ea2be400681a3047223ac05480850a9a0264093880b0a5e058c3df819f16ee06a4168868f0e812be62778963108219623e6cb7916920fac25d88f516fe280c54385e516ea1e845bb82d104661a3c0568ad88f3b16642cd819c89e72df45b88b73154a2d245bc43f187e213ca2d8cf0f1e42113c79b459f8b3e2dda2d4c2bd03c5167e1d58b710b3e16c42fd8b7b16ea17e45be88f516f22d245bf85a90b5e1814119868f0f3a08cc50e479d904a2dcc05682d100762be43ce87cd13920afc4ff89b70a52049201dc051019600ea580c19b0e12075a57fc23b0ed12bf61b387028e1f1c3c0c94afb815a2302092cb73070e276c092836314de038c21d4af98e520cdc3fa44ad93b623d44db42c5858a12b43304af38dea1bea394c6650e5125fe3a4897e95e3187c75948a1942a2cfc58988a08deb1bcc37a4aef82ba067a575cb7b093a0dfa574c8c116e52abe28e8aae95c70f8402d42a79c260a9c70a4ae18f76156a468cb3d12f2240a405c8d110152b7e1f5849d0f6d2ade14c829316f6172c55b433987d60ce256ecb7916921fe4366479d94061e7256dc2350d9905860b0837295b3153c28648079d962df45bd8eb50c3e201a56ac9c30da52b4604c873b04d505ae0b5819e959326e414649ed8e661d2434c49cd92962732350c9ed0d4120be4a3882e958f22fc46d86dc94bf297c5bd46ab85862244355428f81420a3a37bc97913be26ea0b1cb7d0a3a058c0af86f711b60cd237bc54d0dee066a3f2c3e10fc92ae659e8aa591ea246a52fc6e100922666552837287570eac5bc4937926e067a4cbcb7b007a00d41cc83829257113c37f470f866e15fa380cb7f1f4a3eac38046578e1e11422e0c5731882270c4a385c08c4f195c32e8b8a8b83277c4db4573928e277c44d43ab8756254455c44c785861b3218ec4c7125507364cb8d0114be266418e8573039a189c2e08f46904f131c413483594be340441a45b7932e297c68089990b6d1bd64cb86f48497297c68089990495168e6808a5f0b451cb64cb872c88bf265c22f42cf9a020b3a186c9971a02297c4cc830c8ddb340452f86ec8b1b340452f858c8b6b265c52f8d01133216d2309cd010c2516ce6808a5f0b65214e6808a5f10a50bae6808a5f05d5070e68081c2895f297c25744cf94be3404267471d94be1c72005ca5f001637946fd43fd898e0ff2228c4c708a12b164cb8efe957f297c6f14abd94be378255dc9971e012ae62d4859f0b6216bc55c888116fa174c5ba4ab98b5216bc33283eb080a2dda55bc6a503f203cc2834ab58572085c0f34a3796f628dc352482f91ea20ba559c17b0cca14fa558c73b11162a9c0b086d2954f2dec4458669154e1b82557cb7d13d61c2436543ab96ee16a42d7868f07552ab647086da8ca7194c5ed864a946f12a451b49698b9625a2555c9c3169226c2554c0a102412a9e0248aa589520dfa32cc03d0cb12a7e0bd86650a6922065a48674905f270c5a4882e85cb2d2444042ad94be)))) (q (q (ReplayFast.packedGroup 6 0x21604d808486df06cc0d88192851f214c2dd410f821e2dec4228b74823325ac2a6410f96f22d241b7828f16ea2df408c8b790c0a043c53e8a6516fe247c5be8b7b051e0cfc4ce84e516e22dd45d580070e76222c5538a37072a2ddc1fd814310162dec19f8b7111161cec51b89c30dee1b4c1e18b73009206a41688b03165d0f0e5bd8b7111161cec51b83bb0da62ac4024819f034e28b4194436f96f22d245bd8b7d16ea180c2f6828f0c0a2de4087899d09ca2dfc003896b067e29f42a6847b16e22ddc119873316fa2dec3308b7f067e0d344f6886d146e297c1e188cb0f4e1e943d4836f0daa06a40c887ab065111ee5b984bf166111d60d9865887f7222c53e8a650ffe153450c897f0f46191c1b3c65d0651043e5be8475051e2dd4087811996f6177c332817b0a66198419f834d0bda180c5bb823302322adc517893b0572154c4b485950b2606720f9c093018d043e0f98b7d08ea2dd4301828f16ee2de45a489a1021d07ce0038b75051e2de43ff87fd14ca2ddc1198b7d0bda180c5bd833f175618144d089a712f213cc5b8873316fa2eac5bd8b7f12fa1d24436887106e60f9439c87a700921ea413b86d50e060d9c23d827b0d920fec0d485df03e513ce5b984bf09e511d65be8475051d264e4c98fb68cbb2dcc09c8aa888eb2dc45bc888b0e762dd45d580071692268447e88ff06e628643668b7b067e29942a6897f0dca2dcc0588b77097e0b44323811f024211d409c865c851f2de45a4800716e21704555890116fa27445ba8b730bda180c5d58b7704660a3c0fd82e2851f2dec27941f396ee0b441a68b7b07061b7c1dd832903e6141c1474b3196f62df45ba85ed0c062eac53284f389e62dda1fbcb4911ea29f212acb7704660954146437187ee0dc2596c28500de0a321b8c37112c61de257cc82d12f128de51b8382939f387437749cd9bfe273a08cc10b16f6177c3308233067e046433e8ab712d20ae451748cb95f2141a36cc50704d9043e5bd85df0cc208cc19f834d092a199c59682010092043c1de83bb137224e41618bc311961b4a1b7c36f0f521b640cf45a3967e2732158c5a3056122a64548b70965f0934194464b8cca258c3254aaf96fa23845574b0389162c0a596cb7b0c0a29f42ef890106fd24e6138866712712a7e3478ae089e7058c279493193b624c2378c963153d1bb637684ab0de110ce2198b708def270c37b48d78a861142461c9410df9105620a89b68db3235c46186d8838f071c18f41e783ce2e7c0f241ef83de2af2562ceeb158927e64fc8756947f1d8c0f24a2b947e28ac4ce4b2b96ea36bc10e82ac913f2104408465d86520802318c7e90401127e69f813f1a79114620484c907fa18c41748451040505060a088fa8593227c34141c18bba197424f82c903811da60d887689653222c5344b21843201c2341c6cf18561a0a4abc95703352bfe1f58a1a84cb09945b9458b964216ea238cfb71f7211c42cd85990b152bee0a88b7294af2bec5b948d581562102460c04314d5209e5bf8a5711aa1b6a3bcc1b115fd0c86168811e815f0fac5278779047a02ba0a8c0ad05a223020a6c03d0705052e0a8814b029a0c8213acfaf104e1d3c7cc8f930a0209d2593cb4911ea2c2a2d4c2170b512c961788fae96470124369428180b20a0252ec96314b92c8638586f08a7314e4604853292833ad45bd8b7d1d96187c37a49379dbe3b844a08936963f055c369416182c21b4a496c10713ed21ae562892d10d52c767698b0496372ddc2558e1c96131904311826894f3011453c4007800e2d245bc488d9c6e0b6a003c88d16f6001c3028b0916362c2c5328b1d1642001c5ba85ff163e2a945be4b1f96e62c7a590cb71008a127458887550112210258fcb7704661f7258ecb7916362dd45bd8aab108a2dc258dc00716ea17fc47a8b7c8cc31abc24d8660962f1d9c4844b1589be14645594a2f82f628ba588cb7b008a2baa446c5df16f5155e4468556961f017c4894b0d9b962af2585ca81189e29f23c6c8410f19287e1298a1e9613137c54f44678cce119a582cee915890996168826482ab08cc347815484a309443d448b195d622c41bf4af9878e26e2568c2370472064a541c06f00fe22e2003cb7b000e21145ba49d1870e0e544da871904010cee1dd833a933b2a0c6158a86932f062431449938f3a3ee2136c26b178609b2499c4af1be523ae3b186de9103274454047cd9276153c28344cf96e634a441e84ce8e1712bc37546bb87aa11661bb84588cf702dc144465b8992183631884508b971a3c47544d59d7e3b4a04fcee9158a3c32003cb71000e2de44408aab1202270c5a489b5070e2dd45be8bab16f6058c5bf87bf16ee1a3c1198605013e29940fe81fb12662674272834c813f2dc40038b7911022df45558b7b16ea2ddc4e18b49136a08cc3478901070e027c5d581630c0617b447e817b12320b0c27984d50092177c0f244d589aa1b842a687850cf1156601e86de89e71a3c1198b7309e6060c17144f396e60b44056855b05160484241c7a105260a6409e85e31715027e0fa809e82c72df418783bb0739027e5be8bab043207cc10a816305220294194809f03390c964728ff306491166221843f061e15621f9ce330561021604286a887330c5421c434d96f6010c1e08382864b3ebc13acfbf0a86) (q (ReplayFast.packedGroup 6 0x8d42738b490bf2199416289c316f617343fc81370bf22dec3fc82bb16e20b144e181bd16e6015c44888ed046a2d240df867916ee0b5c1748273136a0e1c11089a50782174a09bc5c30d661ab441982d70b2a2ddc1f48273136226d45368a75070e08841d683bd077e0aac083813710961b5c194869b0a050fa64aa89510d090ba627389510e190b1627386b90fc506f615d8b71112223b411a84e7169217e416289c316f617343fc83e90bf2139c5bd82bb16e22d24162857311da08d417481bf037a2af43878abf16ee068c0558ad710561a3c59987e1158e1f321f4c5c3152e20cc5638acf05ae174c55f83bb061e255445142c589ce1ae43f142bb8576295c5bb42bb87b223b411a84e716920ba415d8889102a14d45bb87d50d721ab45bd85c70b9a1fe42fd8b2f0cf20ef41e083bb05ae1a3c2ae818306520294541828a85771074476823509ce0ba42fc866516f60fa42e682c505761fe42fd85c307761ae43598b77106219f427a864c8a6b2ddc35986870c910fa6332823507d22dda20ec5bf083902ce05b80b30a7102f605e8534934b26941104b5184662dda20ec4e70bf21072517c3b1134b038c1d648ed8ff22d2447688890d99165616b859491db19945a482e90d9a0b0c4488b77134a0fa45b8441d883a269433284e7037e06f45178b76883b23b42e143e9883a2dec2e685fb07820eec2b8435387d20d4a503c3bb140d2d3e119893a826f2ddc5b982d104661f2c050867d024204dc5c54b4d846a1b322e3c5c7077e17ea162c6ad05892d2e1c384bf03890aae1dd83c105552d1e0c1819c813b027449d4b45836a2d063b18212855f0b4c26142ab855e0aaa503c30f076d0ffe50383fe926b0d045bd45718a0e24d40ce413f96e6197409f422f8d2a15c20b3c22f02cd15c618d85709677064c2a38166966f22443664b3585a22dda599c8f71235088e111819c966322441f64b2f9692277c36681c5102625e22cac191040d0ace2ca839a855f0acc157819c963f060c148423796ee0b4454f418b846e062a58ec21d161915965bf86890ac9295e5b9805705a2295a58dcdaf0b1925165a4894485d30ba41ec8abf8cca139c3428b76957b06fc0de833694ab2d244bc89ba926b023c49a494591ea2512529c0eb0a0d1a16119868f0c9909465298a5504a1130e34284c2953f2ddc345818f0509212e5bb868b109527664448a190d9926961198b768ba72a7c5bb45d18baa174a162c5d105891c36119866502ce019e347806685d3139c3fc82e888d32dcc096846885d31c345a189d9157e0ba45bd893d134927665b888910cee1b3441688d0934b2dcc01d85f90102276220ec29515790ba655f870d16e621fc4a8893d0c8218bc5bb87cb0a060ba45b9805714ad0ba65b882e9138610741c389a50441295e5b984c514ad2b7e563855a957f1c3455f862f0c4619045678adf16e12afe49e85f9157d2b7e3fc8b7b05fe13d2567c7f91686224433b88d1105a1b3227acb77168625445bd8457127a17e45638507127602940ce850302f21dc440b84f4958f013c1e083b2957f2dec3328be50b8606fc0de89d9047228bc5bb470d8e1a2dda3e4cb7300ae1a3c13280ad0f9219ba4ecc2f913b206f40c94abd82f213d255dc81711121b3255cc88b0d990b6e70e82da8f1b1e340c9499190a2264255bcafd0501254e4a789531692153427f413f827e0672558cad3159e29f2495ceed0e59167e186892a800f167c0034aad89be1a243264aa998862c7c0e94881910229f21a9c353022529de1a48ade829b2dec1a1814c94bf2df4765861f1639291e042819285d32d1433a420385d2080a172c88b05c928be34783370ca9287639d8b708c9308d440b8648939b0fac4e6490d846624324f6cdff0561274608388e11335273625d88ac93573cdc18f463d804a18f24cbc92f1dad101633383d9080922b634788ac917f2ddc347823b132d0ffe45f889487f30fe41ff843e85e72dfc5898aac85bf0b7c17949a785a202b425d8ad8891f0cfc24749a1838617224c8ced70c1b3bb43d544c99f363eac7e0854308120ba4101860d0992102c7dd496b96ee10ec283867b033910ee07c830f087525a66f48df10d862c6a484cf271e75232e056812690db19bc31e44519f761142429c4df0cca24223cdcde90b1a28ec54e828e847f08f411f47238cce24221b2c9b9079a232a155c2ab055220c211fcb7705a20d920a1c133028608fa0a0c12b02811c8609981430f350bb639082ec848f091c17643fd848e1c8a174c3fd05d10b7e1fe82de8e5b2aec396480b95763c4a3d5cabb1e210a7e14f8abe83db07b455f42db9c720b6a3d3cdcd15791a6e34d8b76824b278c092402380462dea2e5c2330b951de659f89908eab08d4366452f8a5e2dca3a4c95115711ce65038ac68e67291c5bd42e385c62dda386c2331439143e095850e828b050c0a2436192020d82330c4ef0ef1070635781c08bc7178c33046838d062de236ac6d516fd020606480808e0713944d5427b80b209ea376c05916de1c32364c9cd16ed196603f8a768b770ffc10045938dda16ea184c3090d89001e0038b7b16fe1efa291c65d033913ce1b88475869611d223dc08d0a450fee11d823d10810f0e4c98fbe800f001c5ba884516f5043e0d8875481372d2412b400796f2001c087882f16e1) (ReplayFast.packedGroup 6 0x2dd40da851516ee2dd420e85070ba624ec16b80a506f20672015cb7d13c620940e289b309ae259438c8b75036a19d410c87a1008622d43da8b71098e2ddc04a80ff005612d2362cb7b0baa005c00c8a448ceb19ac010837905ae174a335c71906ee1ea420b8093119914565bd83bb061e19ac4f185148cd726cc38c88628c2b23fc0be819105c225da2aec449061e207a2a2cb750ec606740c288848523063c16882908a5300bc0ce44fd8ec6083a092c12506062dea259c0590d95121622b87fd0ffe0e921f8c7a103390c2e4a8867482ff01dc388416d83062d120b5c215061504960b68719024a2df431f86230d5a2dd40da85f907e205ac0928b7d02fe05b20b5cb711386105c5bd8201158e0efc0b58b7687e30d045bd417f927a27220b6c92302da25945bc881712ce2dd44a8812516fa18fc31186ad0d660fc445b821f0a9a05fa1f8cb7916e2153455c430b8306083a0c0c54d157105fe5ba85f9036a15f416b8b77041e05940c1837682db2de440b86b9124626c40b68923024a2df430a888282db2dc453d8ab882d72dd4185837682af173c4f741258d72248c0ab89510cea2dc409289c904e5049649186b902ae2544480882516e619d45b88109024a23a4471412582d6248c35c815712a224044128b730cea2dc45ba862f0c822ddc29a82d1015a2dec0228859024a07120b5c9230d72055c4a8871904e5055e2de8b7516f2205c31f86230d72248c0b5800502ae238c08489230d722de4317863f02da05fc40e895d126105fe5b98b7b0baa00f44f280e882db064c40b864111062dc444584b316ee02ac54f415782ae18fc3118449116d055e5b88ab9111611240ab416b92461ae4320862f11062dc41f88b7309fa2de440b816b16ea14d20b5cb750c7e188c4918b7b00a206d42ea803d102205ac4b28967116a1e84294416b93fe0dfa0abc411082e026438c86d302c20dcc139815715a62b2c56083a502fe05b42428837030205aa27ec92311062dc45bc8817157213f44b289670a9914a61bb819d01261042293cb7b081e0dfc04c8b2289fb248c35c863f021209cc38c88e30efa064a1f8cb79102e2ae422b8b7912ca259c2a6434783061572177c9e90a89042617d810916fe0fc41a38b7a821304241a38b7a8213248c60686b916f2188c31f84fd02120bec35986ad0c8218bc2938529116e2dd410f81b505de2b2c56986c50632041c40b866b1246303435c8b790c4618fc27e810905f61904317852700020bbc4b3854c8cd70b7416b85af041e064455186d68a53149c1778b79102e2dc400089670a9a2ae2177cb790d8a205c29489e9082e108c1778529012a103a177cb7111162dd436782d716f617541778b7703060a12294c71904e5149e00a800f00261c3c5be41ad95ea06b2185c1830e8906b64ae88788213042417b8b7a821300540078013181a19ac35c84fd0c7e18bc60689230212149c139895d0892279c18586e3120214a2084cb790d72042404a8093013218fc3178641181a248c36480d7035a1c645bd85d503f20bbc5ba81b505520de416b8502835b2dc4000827312ce2b5c45a81ac8d9318fc60686c5068e2dea335c70f16f914a61e28b728a4f0054009871913062dec072897086f31f043de852685532b5c416882b11ee224c4478b77104a0e1c45587cc835b2dd45bd8763036a17543d086df033a01244e58528821313f431f86230c821ae4606892304da042417d840f0d9210440d68b7b0e32005400080130baa0da425386c516e20394139896715ae22d45ba81b50ec61e8436f819d0092272c43241ad802a003c009870f16f905965ba81b50bf21072084c6b909fa18fc311864104da248c60686b30d5a2dec00a8001002617541b482f70f521c44362840f01ca042438c84a716e206b4155837916fa09cc0b28ad7116a2dd40da88ea835b0bdc00a801306d21b1407285d50002235c0b28ad7116a2dd40da87a10ec6067432c82a90cd617a40d648d7802a003c00982730e1e2df227ec4fd05f22dea023cb71057e2194136890f008e27d2137c2b904dd13f631f86b9124600540098b7b06d2254427e8b7d0cea2dc44e482728a3705ec28d47019f4a3e6c7d587011f82235a464c9270d9d228e3478866875f2df43028241075a2fbc1d7482398a629fa2bfc2f7072e044a27ec4fd0afd01e603c806b087d01f603e806d087d1f564bc8a248f532324208471180fe2324364470d96e21cec4e183728ddf2df44ed88f511c21b2a364c07f00ee1042354c69508891a6628e8b008293052424f819c8c9305a438b8db7161a1b222cac5430b2918a640a86988c1f2dd4107890b0ec5175e5488a7e84a32dcc3d482510e0e19fa04ecb770a8e141c04e428f9bfe0a3a190cb73014e0c822e3c6371675165638888230cae248c16f4229811a1aa2111cdc11b862dd411482228b1b222c3398093058625d205bc0c1016e0a1a29acb77030618a20f0c2c302f6078227ac32911dd02e611a881704d9014e3e380b900a512be21f83870d95107610c804f09690fa61bb876d14510ba62ef8b7a858b2dfc3d984d883d72dc404a82bf0c1d02fe0ba80bf03d50ac60b487171b6e2c342e484af12d237a42c682b1153a1bba09bc13706822dea15dc68b0c9906fe3dd8a0715bd06f65bb818f0bad04de0de8b7300ae0aec5b8889111da))) (q (ReplayFast.packedGroup 6 0x88a0b7c021003a088a087cb79102e222c36640118912004433b8a4e81130b5c14240118d1e2dec19f8b7d0456278c0088b3d0cee2dd42378481091624041488aa3142a08844f0820509ca299404487490f420d7c2838097108206240b78ab50f3e24ec3d782d705a61d8c0ce869103ca246430b805906d60b04106898302160722044c011167a2dec19f8b7d12022dd4148822113c213941a2834b08de2dc40228b71021e02240c9435f85fa11244c1435d92ce1d0a148cb7b16ea19dc1a58b7f052202ac42087b30ed10a465bd848b16ea19dc2cb834b10821ecc3b4422b891611e4240867716f60cfc3478b7516e60b44056811f00b20d742ed835f16ea2dcc16880ad0c0a08ac5bf818f05221a4c283435f8d522dd45b980ad0bb60a44283802106260d7a354cb7f0dde01f42a7805f03391a4e5bf83130d4e03e422246778cee0d2c5bd46778a8e0d145bd435f96e6176c05683770d510d764658b7280230d7c1ae85470021176e5b982d10bb5171e5bf869509b500461af835d16ea19dc00885c68cef122c3a980ab0b2d19d63498681043518be1bb8440812f02ac2cb402781be009c04b4615942a2dfa2edcb73015a09122e8c17b0ba1169e5bd80430b4d17462ef85da8b7f17340fc45ad949207222d5cb790ff227622d3c3c10f6112f60d484bc8b4b1814542458786520e721dbc20f005a27f21cecb7d073a2eac1db45718ae224042e88b7a8ae323d45be456596f21ed44ec451b95a21f9228ac67305f6146a289c02b09eb139c3f14269811a08c4134407780ee01ac143407380fe01cc14344d7852a085430b4465852a06ba133c17b0ce6099c4ea445b9e5e116c23243f191221aac1f844d385fa218c0778982898f0c0c3b0446996e612fc02b824c81171264045840e84d7024c135444396fa2a8c55744018cce0f8420743f396f2222c50c86cc87a712d4107804f168d088650a8220805b083c016820687a3278c0e243c98cf230b416e43c790462a021dacbd104110de65058a9886cb27a4587841686172d0c185431196f6173451942a996fe1d9c18889a884c3024c136422b96e602b41304221967a07d655188f5131d050e00a800f066e1a3c21c41258dc20db436880990952103a084c387097626ca071cb7b0782230206ec10711c210f206cc19d05fe0e4a05fc64907e502e61c389db087d02064ed83b480bf0a5458f404785a211a201ac7a9081e03ac0ce801700e61432015cb7b00be020401a89230d72017c480890316f616ac2df802b024a18fc311864104da1ea4388844916ea011c2d2887e81030234471836880bf1ae401a802b16f6049431186410d5a1acc491805f04da02044a8830b138626d45be8387055608845ba408181721904311812500be09b404086b900562dec31f86ad0d66248c2078719017e2de44b2896715ae153436640bf84e626d45be8387055608845ba40b98c82188c092805f04da16fc5bc86b9006a00ac5bd85d50c7e1ab4359892311221aac05c8b7b12a20c2c4e189b516fa0e1c155822116e902e63d4822b06ed02d62fd8a3680bf00ac5bd85d5021218bc32086ad0d6602344718193007a23bc5bb803b00bd02061818b7a80bf2ddc5ba80ad127500ee14a803a808f2dd40ce8763016a221201dc29706ca0f241e8819c806b238c5b8802b021200d45bd8b71005600ec5ba40358102064a015cb7b0baa0494311864116e600ac2d580350036010c0238035002e238c5bd804300322dcc01585ab0b5a2de435c85d5024a0424311862f0c821ab4359892300be1c641c0862d0a260f4436f8b7d0cee278c5ba8b7706ca09b449d8099011a02c40c981a10b4e0e9441686e880bf2dec02185d50e6623bc5be805f0b0e09cc36f86770749011e5b888ef094e0254023403596e600ac2d585ad16f6175409286230c82050c05f8035007a036435c81090c7e188c491858704e60c2c1d281a501720ddc15440d996fa00ac2fc8b74806b248c35c86410c4604945bd85d516e600ac2d685ab028602fc0fa85ab0b5a1ae45b98b7b0baa042431f86230c5e1acc49180e911c600d42538b7a806b23bc1dd80e3078e03bc5be83c504e623c4185895d12ce2b5c3d48443116a02341e986df16ea064c26981f701ba036401a41f586f22dcc1e2827311e2259c56b88b50dbe2dd40fa85d286f32df42fc8b748553064c04687a88493024c388826c83a3254444d40bf96f62dc402280bf094e03a205fcb71008a0afc05f857116ed050e5b9802b0b5616b45bd85d5024a188c320871903a203a41c0824916e600ac35c8b7b0baa050c5be85ad0c7e188c317864112460c2c5ba8b79055219d2124cb71008e0afc04780bf033907460a18b7d0d722dec31f86231246011401e8b71061619ac05c414396e600ac2fc8b748173049408486230c820084471819316ee023436c402b96f21ae45bd85d5021218fc311862f0c823034491802b16f202e4416882b12f102e65bd85d51202248c47a8b7d0e660494084864116ea06d453d8a750afa131c16b8b7711c624e41dd82fd017205340c981a3011a2c240e88615041d02e600f802111ea2df427a8b7a805700ac56b89b1135e20945bb8719070e2df41a085150d8a141c05c809311c606742b2808d0326068401e83f506fe0c1c2008249028500ae5bc8b7b0baa00ac5bd85d50682) (q (ReplayFast.packedGroup 6 0x26360c7898c8bf70bfc2fd4a37801637dc38f4a3393be245a468c82b11a1017602e819c94530b0c3664a27836206241084491896e12440df85ed03f62b22198c045066111ee1f1847a921f2dcc25f86d68ac7158c535489591e62252462c2410c0a2dd41048bd1121d1ac633086b08997069c4c942d596f60c0c1f082ee856b0b5426582b48e5313bc39446d796e6015c190453d954614f22bdc449118914f652886d70af614f23ebc0210fad09965b9805704c919ee00c81770a72196433d47f584661fd2512c10302ee077a50ec3d506bd26b65bc87ff021d21f64d68b74876b2dd42ff818f10fa0b4402b83b490d73c640ed451194be21ac58241f3852e11340f9425380561442091c253148d0176017805d02450aee33284df04660aea278c6670c9e00ac27886548de72c1456288b30de5281e1dd83c10ba526a61198b76898f129c263487d96ea015c2ff887c862f2dfc18b89a88973004c25c49fd84722b4425cc2f90bc9118e04684b888bb118c22e821a8b870d2435c85c285370a6c5bb49fb8952125454b4207876a081a4facecb16fa1c943958af110a11f5e00d830f0fad27763328684875b23d44ee435596fa0c541aa83ac92ab212444648d396fa12dc0df464f8c9e30343264133836a234a095c133025625524f5c9010022240a115c37704560672432c86511b902ee05d8b7691bb1a3c46e44c38c06130a4f3cb77014a01bc14548dd87b211623bec86516e908162a68204897b2374513436b897a0daa393cb7516fe182c1c680e7030913e61f3877c831713e40c547258e4a1c9c4598ed68d131a244fd439983260cdc1cc4143898a02b418a81428b9305a42e449e196922a5a4b4c18f12d103de07b812893b308d449186ce93ab1abc35a8b8a93972d2433b49bd87d6266a43ecb75031e21f207dc9e9081e1d8c07d81e2934b36dc58648cf84662dda03cc3d900f10ce635c83388c6b2df400f80211349040e08180e90c690abe35a82ae82032b545b840538206040402945bf8b7e2dea45ec8cf117a289a2ddc3970f9a1dd2201c901080616ea4dace0b1c41269e4a589b512be25e224bc9010e6510fe1ec849680ff2d0c481406f80de01fc21f462f87aa18ba1bccb3f06f1269625b8586933337a425585b2930b2d2454a497f93861dee39d877a92fb2d244be42b19b5e2dd46cd82b092fb07144e188ff03a610524bbcaa311ea26721efca9107bd1ea6399845880f30ddc0ce80790f5125d64a889748d1b19fc34680b1011125d64e1841490cb060c10a886490970bdc3624213809e0864109418596ee063c016884b153e01bc0c2496992d22dd24b8cb49126125a62ff82068fd72df44f587ea856b180c15a49558a9a0fda44bc4e515221e82351cb43151e225c4e38aed0d45253653e8605040d252e4d98c47136124f64ef889b122d249e4838930824b012409242fd85fa0802350cb19114a2a84350490f8c0a2612034c29506f5008e5bd83031812008c03488f180c6103a158c21d056123b60bc89bc87ef2a8c1fb48eb8606179a35dc4b70d75161e5be833f0b0d037e47a87bc804b037c01281928f0f177c3c348e3969223d447148e786ee1ea2471c4850f791e1e3c3876d06ee010c3e348d796e6013452540bb830602ea466cb7b094e01143ae48cb843e0f4a460c5cd0bf2170a2f0c6a509521782450c753133117865bd8383009217ec36843538606178217dc2fb06a5226e398897c912725e447d42f585ea0c222f9cb77031e17ca447cb4911ea0f422bec2d70af922163028aa3076513065bc87f90981220e5bd830301c50a9e5bb818905c50a8e15382a290f303344d747d787b20ddc222411392c6064c19b82f9022505f60be87d714f10d3e2fd8a1d016906ee0dd834f10210ee626f814f0a750a8e1dc8b7700060a8c0ce486596ea083c5d5821090c71fe45a483c6906f285c47e8a8680db01b403d82868c6b040431a87b0810302045be482783362364513482596fe2a8c41348238626112421e4185876e06140ce481d8d120f6440e424596e602a4122481f809a04a2407c5e90bee2e2a3f7cd3f027e34f23f2c66309be0aea179cb7f15460bca3e6c49511cd0f2e0b783ca8f8301b449d47bd942a1ed65518a7c8f5b04cc095871b942a2a8c38d479f927e113c79b41f3814a07ca3c6caa316f901f65b9868f015a0b442a7812100fa06722e9cb510ba51d8640b888b0f4503ae07580f90a651d4e1b6874580922dea388cb7b069e1dd2387c177042a079a135c67304d51c0636686cf16ea0b5c02b81b7040d1bde2558b768dd3105c38c849513610a7e14f8dc103da21546cd8bd51b851afe5bc8b490d7d09de5bd804904ed06fe0df8b7c87e3222c1f846e1934e2dda36cc7cd16ed1b265538b7087a70f4c5ba409d8026027209fc7ad027d1b16129878c8d57251c37b46998466203a324c54d0d31134e2698b7a85d70bac32440bf85d602fa354cb3716f1025e1188096888704ac221441d883a2dd2023c04716e505ae0b58b74890b2cfc24241e1912207821d7caa3075d08be2ff822e8d272aec5bc469196622de233bcab916f1185e5638b7c899313243804607929622822edc6050c0d0f261e48b7882cf13ac0b3435986b21fba240c9230d99116e4a6897e86d7116c796429196f612543ba422b81261ea2106c01b002e) (ReplayFast.packedGroup 6 0x222c4c2814b075a063448a89d3151e10a41f78a5908661b4439b8aee822f2ddc5be805905ae082c491864716f6177c3318198821725bc05cc86b14bd00c6012878d16f6129c24a84a905ae016405c8b7b05ae01640da841904162df45a4803081732d24509820b092608443028b7f032202e45a48b7f140612542548985075a24545188428817302e43e18b768173280c445853d02b623f421386d30e6210bc4bc40318f1a12a424a84a5036a17dc2f48b7705ae0164323868f11ea0f144d98b73015a186c05c837702760722012c78d16f6129c2528be3092a12a416b80590bbe00944918a770416124c108803105ae0164012892314ee16bc10540318cc602cc2308b7b17c6177c05981171246129424a84a900b227ec4c289210216248c5b988f50212252c16b868f015a27dc018811f0c7a035c0ca8361064e1b1a0cac48d0d7d042e08584ef032a065c36086be88c32df40cc8445022e06540cb86c10d7d111627789ee83332dec16b888b00b21a3c0cc89010e66239c1bb809911560dcc3a2878111de0ca41ca865c8333252c4d983870f221ea45b9839f1145042e2ef80b30cc628e44f7810b03320652018c3c5129626cc5b983870c3600c403e402596f6177c3c68be3092a12a416b888b00b2198c23b8b491426082c24982110c0a06440598571088a1e342548b7b092a2f8c2ef8663111611dc02c82d71692284c249820b0c0a08440c880b30ae227ec47a898512960e1c5bb8b730cc62dec2ef84610ca61984056807d10ea08f408f8025006111165be8b770cc62dec2ef868f08c2194c330823d04fa0e5c4b18733029a0ddc1c78395088906660cc86090bb515c65bf8a150ae223d441045718a7a2df4480815b0e66109c1bb88aa884f0574213827b84f62bf413b453d942a2d244d88a7d123e05641d244778cc62dec2ef82d700b206d420c884709ce082c2498b7d032215c43028b7f104211dc34d8985122a210c29e4821968626cc4d8891510411e365a4878c818f01b40634a77836e19da217c54d085d29b65bb868f00ed28861818663082d284e5328676884f20242134a09956e09da4dbcadb08c110660da8418923308cc510478d96f619dc3c6426384be098c48c478d8ff206dc18189830f0e097c2bcc3030cc6103a0ffc901067e1e3453e418796fe15e426f81870d1607fa2dcc34d08de038a2d0c4fb14ca16e453e458389f61684272858287971bac51d8eb516f61bd41e582ac93032544572448f87c21254247405d849a01722c5cb771bfe12ac2c549738d722b8a09ac13512fd24de70388db8956281245bc303071122ae20b88b708222dc404c84a911161b4a377caa30ddd1f061c389e313b622ac2a744db96fe137c26d407b80f61f0223cc901070e11e44d7446f92021c6423789b0916708640278070912b3af444a477b91161dea413c4e7104d0a2e5bb8329051620c22cbc92311650b565bd8663092a0b52054c0a90b2d1fd675f85c48e732ddc015868f09ce0f643fa43db92a21ce2141c97305050f5e1ed83d691671ae44d748878e3212544db45b19e3216c240fc93716f6187c5be47dd94122dea164c88705911eae5bd819d0652010624e80408f4f0a545094261852e0982236c60d0f560d8e4598ed281932dcc053805706c603242364157832618dc0ab46dd91fe2602340c9cf100917ee5bd83bb0bf508a605583db04510a2e0528681054a0a2a354cb7b07760bfc1c145178122215a26ec82d0d5104be5b9812f103d0ace5bb80ad0fba2f5c41d42ab90620aac159445d8a3a263a0b4c1690f4e36bc2e440d989ba0362103c20716e903b62ef86de81c303b407086a683cf11743b14067860e2a8c53e898f0a9a29945ba88db0ec61b740f389510a5a145c03346db8d361a2c36d467d8cfa1a1c418404180821ec2465c8cb16e9297e191893f04e929465b98d29107a184a525c21d161909d61788274803712dc00d830f0c5d232e22684491195292610e870a90eb2dcc16888748d77086410a86ba89e30f6427845919122164250bc835109113c6345823309e127b62e4870a84e7074c13949cb8d72248c0e2498d809a0dda19dc2ff067514de29d8be50a6d218651c80bd10c10e4e4c9874b0ea2080c32b85431f7e3ebc7d284df072525565bb8dff0956381c16d492f931a2dfa0e1c1c30f4e36bc4d0471d8e3a255247bc00b106a1c7c4248a4890cb21945ba45f38be62dfa167ca45059d1eae77787aa90173bbc405472d9dde1cb2460ceed10151c964978724917b24bc76c485190a21c9244ac8511db107b60f68df4906b07b46fb400b83da002a361c8350d851bae41a86ea8d3b20d46f9416982d21a7238bc1690e2d070e0e1869c824719bc091484b917a066a393c72716ed004e009884a830b06145ba457f802615fa413c34111811a8647b882682270e5c089409d802e0272175c2eb13d91a6650b8894826704cc5ba425384a6290234bc9cb16f10abe30182ae80d301a45bb467f89be1a6223dc0d308f5047602c82d7023a19fa08dc2d70162046c34b44b9801e12e2221cb390d4104c6098844287ff25241ff4a47834612c251bc9df120e26ea14fc6b914ed091e6d7829f03de28dc7148247111a291a0a8c4bb02a1255638f895494932234123495592aa091a523cdf7109129160e18716936b2ddc6ff84ab1369))))) (q (q (q (ReplayFast.packedGroup 6 0x187c511892b0546113c3978961023d0d1e5bd85df16ee169c1c0819d062b0ef41df834685470094409881512f22ddc439897d11f6270c3c8815314ae22a208fcb7b16fa187c7d28b7f1e323c143068f251e7625bc47282751f5e24fc3a7886b0b2a201c7df8fb71f72298453185990b3a0a8c5028e071266047c309431189f61092153cb7716e60a9c3e4430989fe1092066c025019a205c11a8b7707b21f92066c0cd004a20545bf887310e2204c28e8aa314fa13ec40b8b77046a1092066c31116fa2dfc012881716ee21cc40a8813046a0b5c44580590612280c01186ab01990c26188815b804a2df45bd833f10e221cc16b888b02b61e04092415b80b2204c40a8b7716fa2dec5bf830916e612fc23a8327000228640ad8a7d062a0eba184c1b1031225e44a640cd8cc22dec2ef833f11162dcc23a8371064e13b417c8585061203341a6834f071e06740c18206864f2dcc337890f0325008e5bd849507c20cfc5bb80ef05f6177c092877514ba008c19340cd96e612fc234865d019a1b22193c781121d0c465be8b7f004a21c44398815102625e45bd83c71296139425489c3062213ec50184b10bb228e40d081710a421494197832686232df4012887316f6204c40a89791296270c2548b7710e20b5c02c8a7d0c0a081c0c183031106198c1ec8310864f038c20b431186ee105a0f3c49503cd0bee33185df060612545108277067e02f4194886100860e22145cb0510150a0648786b080bb2dcc30288c5145e0ec40c1805c83ff0d240ff419991ea06620fccb7b092a0c0c13b8a211316244c10040ef96f612546008a210af209dc18185df05aa0a4410081f90c7218ac4b180ef00c219ec0ce412587c22dec24a83030cc62334092875c84ef0c0c33189e884bb12a44a540e396f6177c331830301c627a443041399d7a04e2127caa308b909364a4869883cf0c0c3318a2113d2079a10fcb7b0606288418885bf13d2244a10bc933126d069669587931a5106665a1825c832f06dc3664195893a19a20c6c0450ea506065518b0a80cf2dfc34a892e80732dec0088b110072019c523876a80cf0be417f8661019e00e43b587770346020c28e806682c3063c2ff820682bf13b417d415796e612ec5bb88bf0cde1fea0a5c1b7036a1ef20a0c49304321a2208bc153022d04e645e846c826b38a446d41298d3a047e41f8d1281fb0e1c25d89ae81e321d435986ad16e60f64456844b088e087c1058211101e060c09d807c81472ddc056868f169d00c6551891e804b0f645bd80251386222c02c80a300621e043c8878b0ef619a45bb824f02a603c424e80fd023e24045a48a1311ea1f54494881116fa06943aa85050225047e24e89c3169226ca018c88b004a1cec02c82d7014600c408081531386047c14087130ad209dc4018b490ced028e01289c31692028c3c087910f161dec127815302be23f449483f28147055c5b980a316922dec01289c3023e0b5c02c8109027205041a5833f068a14bc2458b7d032604a40d2813502a6052c14081d30e2626ec2b4891d04ee200c5404141969200940a08aab129e153433b4139804a270c5b98b490212284c445873b16f6012416b805902c211d4297818114d212343fc824d027106065b98b491386047c39d888b0f6e19dc56e810102b228220b0c02516920504555894f0a9a19da0afcb49138626ec4a7818082af00944e1811f00b2056c14087130ad2055c4458add04ed055e5b988f516fa13144e188a915f62dda0a5c1531012282209ac9c3111604d4454413996f6177c074837f05f2064c0b88a3e81472d2401289c301461e043c8878b0ef6093c0a98139125219da09cc9c31376074c3fe8676823f057c0ae877a8147047c4808b7316f6175444580250e76012416b80590146047c5b984c511ea2df2051c139042a028c316413985ae016420c88f516f9028e0518ae90272048208fcb7316f600944e1873b1116047c14f810102c22b740ab411f804a270c5b9810916f6222c39d804900b2071408f814b0ec62dec2ea84e705fe21640798ab2823f00940da89c3136205045bd85d511161cec024811e82af054c504414b96e60b5c0518ae90c3604e609c870c823f253c45a86de809301140248100804b00941ec40f796f60c0c3888156804b1e34012849516f5009601282150f1a12a416b888b00b22dec2508be3094e2d2408f815b11ea23f45bb814b01ee047c47a8b7d11fa056c4808b490f1a2dec25384a517c61284012876d17a2085425482d7111601645bb867512d22dfc0c6895d0f9a06544c384810e8615320cacb770cea2df40ad890116f61db410b821505ae01644d484c3051615bc1d988ab0caa181427d8426831b28545be8b7b00b2237c45c8b73014a1e0419486d1110a109a0a5c18d02961e041b987310a9a19da0a5c8f516fa24044458b73098a12040b18875125204fc0a5418d96fa1db416b84c30ade22ac4db815d100609ea0a5c73106e5047e5a4878d004a085410c84a900b2252c4d983870f2201f45bb40f7969203dc5bb411782ba282207bc78d095200943b68b7b0942129433a80f714f619da07bc94b13660e1c3c888ae806303c407b40258f1a12a416b805916f612545f184a7004a00c44918a770416124c10886050322045c02c82d70062248c53b85af0415045e08b8b7f1406) (q (ReplayFast.packedGroup 6 0x7ac4458817167e1b341ea80ad09761b9c3b6869513360b440c781b70926083c02685fd0bd615541d881af053a072433685dd10de0c0c5bd402d83d6205c59f802d12ca259c2a68676805b2dfc5bb869516e602b459f81eb16fa23d407e89f7062626c42548b7b102e29dc18582d1031e0c0c0a086250aaa215c103802d0a8a021c1ff4141967e07ac5be88f516f6177c1818b7301fa205c53b8b7705a22dfc1f7801902810ffe02887b287df198c437868883d72dec0f58b72828301340a043af942a2cfc06f812b0ffa0e920cbc88b102e065c1d743c59d7e3b4c28843b187aa12ec4f843af86060f543c3898287332ddc0528a83073208f449d433196e21264270833086672dc4270804506660dba045cb7b0bbe1c3c18188cd09320f543e2808b13f10dc65bf83130aee1a9a13fcb7116f6127402280111449014e5b8849d008a177c54480cf00a509e613c827f11710d8659f836116ed00961b88817004a222c22a438f836e268a14dce150536384a1c4c021003e1f721b9c01700321f721b8c81706e2222456e437196e221145bd436195f6295c1c38b7d11ea26ba1abceb5027109f62d8893e84f309e413e82068643011438783030ac50c461ec837711710466494811886132dec02284a7060623345f78a6a831b063470342e580b2181410342d98be217342e142a7965a2d02151cb49042d0a0e5a183a513610a061b88a1a82a305445b9427b883a18ba0d6cb73097606b20abcb7702ae2dca02ecb7d16e612fc168828100b908963798f0c843f36dc5254217836e0f220d6cb7305a21fea0abc2d102ad06566ff821716ed063610e893280832dec19f83c1008106061ac837082bb06d4413415382a605720acc6610642064a077c2350d0500160ca8b7b03022dfc2ef83d900460564002888b031a1ae424480ef0d06280c50c8977044a2dec24a86630606233451e8527133e16220c6c18d07b21f0c5bb418196f62df4002833f032a05645bf80231116016410f892313b2123434181290302205450c815d12f206dc40880ef035a270c0e983ff12fe26ec3c182a6835b2dfc4bc8b7d16ee222c0008b7b092a0f8419f85df0cc60c0c46681ad0a4e267c390421f800a06341f087c316ed06b61f08b7b067e177c330812503f2089c19340ef96f6125444580ef0eba069639d804882bb057413d419580462d241e4418d8046222c40b845482ff203c105400596ee00140bf8817123105fe44580230d05031e34783d9014a1134536817f018d05b640b8b43035904a65a487f90791045e0b6819c800b008c0c08b49000a23d408b88fb02b20f2208bc00516f6008c5a483c90ff2177c0db8b770d1e0f64331811713c227ec2fa8a2104be1e1a08bc88b00461a0c11a8b7b06062d241e487f9036e2dcc08b853511561e841bb410b91ea2a8c06f84ff0849038e5bd8a2111060dda002c02303022d2444580050d060f2440a8159112500160028b76819b0f6400a84ed0afd00160028f19089e3c145bd8b7d0c3e3b2c5a48fc71e863ad47d28b7f0046038c6cd821d10aa033416887611a523fcc6ff81c31b5e091c50b89a10e560394499845f1446381c397860d026a3c944038f3b021503360118b491116033440a86ce81cb24cc4aa40cd804606044bc8b7f16f62df400280e31b36215478c844f1e0a187c7658b491f8e3d0c75a8fa511160164072883d1c521a0c1e48dff102e06dc0f782471fe6285c395888d08be288c397860d1e4a3cec4b780cd0f2a13144d988650952220a066c32304ea34a449f8129019a21aa072cb7b0bbe1a3c1ec888b16e6131445188df0eda1a0c1e48235036e14d4105839f0f51038e5a487f9079100165bb8b7f1116008c0c0821f16fa19840028b4916f6222c1f3832f072e06843ba84a9120a0692002cb490046222c00288150d9d00160028b7b0606198c5be802303022d244bc894b0952220c4f48a2114062d244bc8059079206340ac81b70a9a0e1c4ef8647097a2dcc0ce8a3d01ca0ebc41b40058046060400289df032a2d2448b8159079100165a480231116001440a86ce800b2dec181866316fa008c0c08b4900b225e44a584a9110627a451080e309f600141e4421f96920b443d183c916e620540ac8a32834b28643414195902a226a0c6cb49122e05641e4418190261ff4172400582b206dc2a686ed0c8e12f4389819d05b20014141415b86ae1ae427a40b98cc6087a011c023004a205c11a84e7084a2dda011c025102e08d401183d90fca2dda011cb7f004a21c443988151026008c0c080b916fe008c501815a830314740c040cd900e381c09a40b996fe008c5018025034a36bc5228db7149638a447b8a17111a3ad44288b7b1f4a033478c8fc7102e3fcc6ff8b7710e221cc40a88131e8625e41fb85d716fa3b2c6cd861f0546288c10e89a11e0a24ac3068933089e3c94703872f1e76236c4b788070171008e5bf802516ee205c066887110e6205440982350612008c28e8aa3062229f2011c025102e08d45bb868f15fe1ad435783eb16f60b5c445805916fa008c19f84b7054e1cec0b189e70f0206341a384a903290c265bf802516ee205c4388873102a204c11a897906c22a8c18443619e8608747c98025034a36bc5228db7149638a447b8a17111a3ad44288b7b019a3c647e388171fe637fc4398b7d1d96) (ReplayFast.packedGroup 6 0x21e40987fd0d2d00b65a480c7005a2df40128b77010e240447988f905220fcc2a681a301c9021e0168495010e0d2c3ba40879c52366c42a80c716ee05045be8aa3005a03740f78a17111a091c10e8daf01f6344c2e481950e4a3b2441e8303092a0094331844f1bfe222c1f585df0cc21a3c7f98fc71e3204d47d28005010e2ddc5be803111161cec48d8aa90215021e782884d04ee117c1ab80990e5e3c9479d80870cc20d1442080af090e025a043c087114228040cb8d290b260f140ed831f064609d40d586fb1d6a1bd20cbcb7d13a21e24365413586060fac26f87e5047a1b1207dcb77005a0c0c2ef80111621037618186630bbe19845b989cd08ea037405b898b06ed02de05682d10d1e14d405b8177047a258c29f40e587d6258c4ee40dd96e612ec05682d107d61a3c1fd83450a6a279c3378740818f21145b8402d8282177c6cd8855043a38a40128b770d1e3b245be8ff31f8e3c647a18b4911ea00c40cb888b07b20374782844f0cc60c0c08581b71b5e03ec68981ef048e172441a8933026a366c0128b7d16ee05045a4819711161a3c47a803107b203740858daf0cc606dc07d8d130b92091c0f7844f1e0a3d0c5518855043a38a47648ff31f8e3c6405681af018e285c0728195000a1c941ab802d08be3c943c3872f1e7625bc19181c91a562a5c12f85f48393366c0e1821d1b5e26840ca8dff05a23c640638fa504ea24fc0ed83c50b26127c2e94135899e18445b98d2901ca04d441e89fb0e4a0d5c6ff85931d6a09dc22f8f25078a1cbc79d81db12de24fc191827505e23e9418e84df10de1bfc3ee8af2835f02b43478449103a001401640c7815a0b4418186630bbe1a3c0c7883b035e031c1db855f0dc503ee18185df008a15ec07d410b95b6042a0d7c76d0cc6137c437898d092503ee25380fa81bb222c47a8b49111e270c06e81c516e6042411a87c105a202b44f38535033a013446b8afb0e19065e4228b70828300945bf84df16ee0f644ee410f89f21792054c0d3015103fe1a2808a81db2dc439d89c30b2223ea06ec69715561ffc0e940d79b5e1722068c0a5089a22e2012c817167e03444458025036e1b32012c0d7167e2ddc068876101da0f5401284b70efa116434740d781da00945bb8b3f0032037407980d70c29037606e802481db034440b80ed0d2d03ce20e86050e06125c53e40ed81a2222c40b8b77167e1e8c53b80250d1e03743fe87ff074a1df440b8b3f10ca0c441c380b1135e0d7449440dd96f61ff43ff83a5167e010c1e088830606177c237838281af12dc2ff831b04f503465b883090049024619488b30339022e02285df05f22baa01cc30f0c6900a65bd873311d500965be80290442205c59f802514ee2df447a8038810f1e9439b88a0805b00b45be403996f62df40148b3f0f7a021c24280250cc600e44fd884d04be065a043cb7d00522ddc5b980250cc600e45bd8087139a213412f8786810f0c0c3318b3f07b21eb4551891f05060ebc37485f504be1e1a036c3fb05a900e65be88f500522cfc1ec8b770d1e00940bd8b7d06160ba444587610072285459f881715ee260439d888b154628ac1ed83510e3608cc41c852a807319845bd87570ba62dec17f853901f203cc073834f11aa10f2016c0dd095d00965b8802916fa2cfc043814b16fa00a40128b7715462dc4016806d0071021e48088cc80db0ba438783d50932106c5bd808b119a01b430e834506960dd419a8387020e18bc50f81710ead00e65be8b3f05d22a8c06f88f5036e1214347866316e602b401c8b7b00da129c181851680db2dec253832080730dd419a8387125900b60148b7d167e00b40db80de805b2dc40168b77167e205c014868f16fa0ba4036801f014a021c48088f916222dec17c805314521ff41f58038810f2ddc03680a500522df459f8b71005a1a3c551891f0f5a0fac01cc661003e2cfc1748b71102e2dec01c8011093a011458882f900a6033c16187d30f460a1c0f880ec80db0ba45b8870f005a01b44808b1116f60bfc022876301d901b60148b3f16ee2df41748aa3123e1eb41f58b7b0072004424e80450f6203a4294402d96ee2cfc014868f16fa0ba444780df11ea25445b981b70cc226bc1b082d1015a0144387838716f60cdc4348439008a23a406280d7116100a65bd8b3f00521fe4349402996ee2dfc34a818f102e2cfc016806d005a0f545bb8b7f028200a4052844d08fe1b9a036c087021e01b2043cb77102e2cfc087808680db12545b880451452024407f877100d9021e5bf8b3f16e228a40438bd109c22a2406781ae810f2cfc5b88a29008a0724068808703620cc20e4cb71008a0ccc3e341af8ec62f445bf8695031e06bc1b840878bbe078a014cb7716fe1a54014876309b500a65bb8b7f036e205c0438b3f11161e8c0168493005207220a0c817010e2ddc59f888b0f462dfc34a818f028201b40f941eb94ce29cc3654141902e021c5bb8b3f11161e8c0db802d16fe1a540c78141035e124c0e4802996fe0f54014803d0a3207ac0fb831308ca06720fbcb7f0d2a10f405582c483d711941bb41c9836e03b20d7c3d516fe1a543b181f70b8e208c27180ab113e1eca0a0c37109f9021e5bb802d16e20044466402d828200b45be8485010d05064228b70810f205c59f8676805b00b45bf8b7716e6))) (q (ReplayFast.packedGroup 6 0x137c43c8b7305a2171c097819d030e0e9c08384310c0a12cc57d40cd96fe17fc11a823716ee03345da818f0d1606cc10985f282d705ac406854302c206bc10141c9843a26920dec3d9098e2dea085c21d021506ee397860d12c21fc43a3896f064906c610187ed02c106be20481858e9a06142058fa483573e640b541a39d6a21420cdcf370355065e178874a832b0bc47d8418591ca1d2a0b5c8e51f61002e005871e82cb3fcc3a841619fe6195a0a4c49b067e124205dc0bb16fd0176551805c81e70594079406d80da2dea027c04f16e901be25e819a802b01bc5bb4013802a004a080c10116f102be00780ae8287289c5ba402182c22dd200dc0210035027626e8b78801b003404e403980722df2043c08716f105061188228826b0b245bc41338d8605a434e411f804a116c5be8131096204540808813049d04565bd849d0022177c022837f060e022c012845b16fa04c4126854d07e62864514827e82170b3c586410191121fe4366408b96f6198404580ce814b280c5458a9b133901ee5a480a480d701ec3e9810500d624ea07dc43506321ddc0de40f588be1cf2078cb7f09ee0c5a076c5df116d03963778b7c81c30b5c1e440d1889e1bfa066c05716ee0b445bf80cd16ee063c11f40cd85522ddc5bf80c7031e1a2c2ff81b104760a9a063cb7f0ece0c5c0c940c593be116c4bc89ca8187277c5a487fd14f61ffc48389ae817f229c39a856480532dec2ef86a9005102ee5bb868b031e1ddc54f8727030a1d9c03080e081732dec24a82fc809f17fc027841d02c20b5c10b40b780aa0582052c45b010e1aaa04bcb71138622a2048cb7d0aea1adc083887c80cf1ad434382b480a301440dd40658fee1be2014ca2d033900960128b7700522224129823515b900a6014884516f5016e59a82b2805b235c0ce40299692009439c802907b22dec01281b5005a2df45b8888b16ee016c12989730b7a16bc11a87a302d602e438c89fb130a0e1c032402996f600b45be8b711386009427385d5036a00a41d585c312060f444d9838700cb2ddc3478b73015a27dc1ec88ad05a206d433185cf1482016c078804d00a20ddc3bb80c5016d00b6012802d005606d44138b7a805b0f640128b77169206d42fc8b71111629044bd805b046a1ddc35986ad0f4601544658279026500a647e88ff14f6286434b4025805a00940338b76804b0094184802c804b2ddc6d78d130e2e36dc58e8b71004a1a3c71480290ff222240168ff31f8e3c645a48697010e2dec75a8adb102a37fc50b88f70c3e25e444683d9078e21442728a911f26286c0328f4301da3c1422780e501a21f94331830308be1cbc7658fa512c2288c3068f251e7625bc4728faf07261d3c1068595023e3efc6958993113202944414065804a2d2404380290ff21a5c40a897907b2222456d868f078e2a4450d84e51422008c16b8b7b005a12dc15780110d5e11cc05f806f0a1e0fcc01c80910962041c4c786050c2e06740c180bb146a0a1429c8423060e2624510402980520c24016402996ee00b40338e29012e01946cd802d16e2222c0128b771f8e2d242278f1910aa344c0b48a17111a08746d785c9032a3c1475a81391e4a3cec47b872508be1cbc1ec868f01a23fcc33180c316f6033418185df0cc61984008849506a600a414886a50896111c0c1877703260efc1ad8a4f059a2752061cf4312de0c8c0618b7b0606177c3318d1302d208742e481951d6a3af430f8dff16e220f41ec8807160a27ec2e2838b01c6164c01e80b71a51030e0ed893f04ea3e9455680c3036e2b6a061c5ff09be08bc20e8518814b1c643ec40979a2601940128b77005a3fcc7e38b731a5602947a18e291b3621540058169106a1c7c75a83fd16f62d241ec84c5115a1db45078fa50d1e02b42a788a305a2015c2278f05043a3c646d78097134224cc308888d0e4a04e422f8f250e5e3cec4b7832304ea24fc0ed880707420ea42ef820903061ea2052c3d916ee00b45b984c5115a1db416880570f9206240d8821081230cfc25b8039073a161c1e0831480fb3c64063406580ca01f41f580a5108a2dea03ec07d108a2dea01fcb7b0bbe17ec387804501220ca401f80f50f6101f603280a516e2021c03e40a596e2222c38689c3010e2d244be87850efe0f2437287ff0fa901be052806f127501f65bb8011005a009415784b716e21cec44581010e8a2d24347866100fa06dc0d9821715b60e6416b8aff0d5e11cc3d88b7b07760d1a03ecb7700222dc439d8065111604043a2870d138600b4012807d034225b40e9848d149e08d407787850ad6295203ec01116f6177c3548661055e12dc3478113073202ac11e8763117224ec57f81e301860454357847310621ec2032c02d16ee295c5b8888b04ca2dcc0a180ad05a2131402b8b490e1a197446b83d916e602b4168868f0a9e01f43b181830a6a019411a836f10ed031e38280c71e49037678c844f0e5d031e46083631015014e5b88b7b008a177c029833f093a03a2016c02d16ee2df406380dd01cb248c3fc8889021503765bb8b7f004a0f6411987e4818f0f6401687f916ee1a3c5be80c7085a0fda063cb7f004a10fa05fc9230ff222244198a690046204c40a851d049e1be425840af96e602b425d886c805b00b45bd40979b3636bc168821d1c52233c05f805f0291) (q (ReplayFast.packedGroup 6 0x2ddc5ba8b7316fa01d402b81ad00ea007408b8b77180219945b980d301aa258c342409b85f60c0c24a809b12c5045e5be8b7300ea2dec2478b7300ea035400e80d312c62df40af851a81831e7436a407596e62df42628b7d16e22de45bd8b4900ea24041a1894b138612a418184f90bc900a601e802880eb2dd45be866502f601d408b823316ed01d65be8b7b16ea177c0bd866516e60c0c399853300ea0304051411796e6015c0d382d116ed02860e18df11c0e281414d4075833a01d442d401d96fa2dcc00e8b7b067e2ddc0c3401d9a261c5c6f481ed136a05bc714888d05da27d45b88b791e86007459f8b7f1f8e2dec5ba8b7316ee0b442558dff16fa015c7d28f93014224041a1833d098a01fc2a38daf1e0a087c22f8df11c0e28141ab85d1021e3c6443a844f0fe225bc4038f0d1e4201cc2c0815b110604ec32188a3115a18ec252839f0b59043e480807f16fa0d0c1818b3f12ba11bc08740a196f60c0c5be8b7516e62ddc1688057098a058c2ef834d0ba501d65be8329033a039c1ce401d96f62ddc5ba8b7d16e6015c5b885f902ce007425f847506aa0c9a00ecb7d16e613145bc8b7d0bf20d045b98b7705a2015c2298a2f0782045c00e80a1024229bc03a8b3f0ce606c420687ff0ffa29ec14141b182f6141c08b858d01ee08d436641af8682144a0bec29102f903ae0758301082d069e2a989250241065621b8194833f2cfc260419596fa10d4215839d05560ca20c4c3d91559061e5bd85df060611ec14886f083032dec2ef817b04661994181812d01ee22040ee890111de1d7419484070f4d05f618184950ba2026c31b4171912213344bc416f83da002a076c3c101d904161b9810482d73e4c1ab8ebd0fe23b4c4b7806b14863e643a6894302ca3c841018f0d02c22c142a183730785057624a809a81f72dec1818fb71f7203ec2cd8a6114c6051c5bd819f0a92069c19485e0827b04f44dc415b899603ea0a8c3b90a7604f428c41378b16230a074cd1301d22dc2076c04301d903a65b98d2901d104be4168a54825b2dec11988ed02f62444194830304d205342f2412987d6035406985ca824f344c5288b70823f27dc187850c822b19cc3c74105819e1bd2081c96b02030c3c075833a819f37a4238820d019d03fe34782330cca0f6432740fb9f6e226428480f7852e09aa074c83d0559033e38586f7147503367cd819481973ad415640c988162562062cb7b0606173439484e70ce6252c1ec84a905de13e41b440c390ae023407b40bf87c219fa04dc3e308c5023e4ae8b3d1261022e3a684c88113159c05c403f807e2de2041c9930fba1d1c582816500fa06c2039ca431f7e150c39e894312c23e640cb8fab08a101c67e3854280a723d43da404782de1f72022c3cd00e101065bf818f0d16182c4858a70807f01040de804716fa04dc2e7802500a6277c4a38935036a139c0ad8b490fc6105406280c3135e1ab43598b7b007e27144e4871510260b745148a75008a0efc1de82d7113a05f45bb82e10b5214c43138525032219f415280730735011e0de802500a6277c0208947008e23d42cb404796f6010402981bd02ba011c5bb808300a606f40128b49022a095a023c047111d020e0de8053111e0094041804109ce06f45bb8b490c0e206419c4083808206f4029888f008f2dfc273804680d73e4c0b5405380a606f4020806b108a2dea035c025169204dc12b8b7c80a72dec020829f16e5011e0da82d916f501065bd8845169206f4012804713be01040e288fd11fe286405f4041837a00940238b7b169212745bb85df008a03fc0208607002219840e0808b01d21ec408f807b077e0d640c083bd03261ddc04187ab0306014c5bb81bd008e2dec2ef849d008a010400880e91692047c0c080ff06b21ddc04586610326020c3d5818302520b5c1ad405384fe00fc15e82a30cfa0b5c140828d05422752020c1bd004a011c5bd80ff008a177c5bb849d08b62d245bf84df031e02240208235102e204c3b486ab019e1a2c008806b0ca22c4407487630a5a147c0f284d90ada06cc0fe80fa808302245bf84df16f603fc5bb8b49013601041ac85ff00a606f4012807b008d014e0478a6500a60b0c34587770f4617ca04dc08916ee2dfc0c781bd004a011c5bd80ff008a177c24e845b13be2d244a38b7d11ea2a9425189c1011e1ff453287ff0a9a1c3c46c866103820044067876f16221ec4081830705860b2c35087a3114a07ac40d8059079e1f6c1038211037217f410d408f81122ddc5bd80ff008a177c5a48a2903be05c4067827e81132ddc5bf818f037a00944a384df008e2dec02285df08b62d240478235102e204c4bc80110d1622c432880890a3e10d426c408f96920402044c0890251011e5a48025037a251c5b9809b003a007c047805716ee011c05082d10192032c5748b4b065a11e45bd88fd11fe271450c85ab0bbe01141bf838105f20e540c9836f03122a241618700811f2dcc04d812d169200940de894716fa276c47a882f10f203345b98b7d11ea00940de89471692276c43c882f013604b45bb80a1024e11ac0478104819b12b45bd89c5008a20a204dc025037a03345bb8a5716fa039402c8151013503365bd884511122dcc0978b7f09be033456e40d98bbe0362097cb7316922df45bb802513b623d40de894716fe) (ReplayFast.packedGroup 6 0x20bc5a4895b12be03142a68303022a2654440402796e2009c5bc8891046a2b72039c47513f9017e3328188804f0054332802707b22ab2028cb7316ee199434786850dc213b40268156804f2ddc5bf8015000623d45518b7916920f645208155131d00760938a48802b005408a8b7a802b000c5b880150e922dfc001805f154628545bd83030ce601440358b75167a1744041801d1202009c420898f02e601cc299401d860619cc4c585e702f214cc50a82210039020e50a84e50759017e0288b7b069205f2028cb7100a200543a4800280a300545bf800300be2dec181867300a2005400184e913ca030a02fc8e316f101462e88b7a802b005408a8b7a802b2dd45b980510106000c0458b7716e612ec31d86450c8618cc2778129002a017a045cb7f154613ec4708b130c8a1f7c319401d96ee19cc1a9844b088e213424a830311ea0eb4008814b0ac208043c385e702220072028cb7f010613ec5bd85df16ea05ec5bc8b7300062d0c0cc805116ee02b427380df025623d40db87fd074a1d5c07e86450c8618cc36c405196e2000c5bc8b4316e62dec5ba88910442133404581a100a21c441d289fe81172dc40018b7901062dcc5bb8b7516f60c2c2758515036a21fc181867302f618dc1eb8547011a118c13487bb014209b447384a1094a075414c804d02fd020e2e88b7a80ff2dcc25d82f905fe19bc091861880fb19ac08440738bbe05ec3ab83030ce60d4c42685e7088e112c3c3858f003901ae181815c80bf2dcc16880ad015e017c3a040298cca0f645564003800604545bd401d96ee0b0412187991469000e5bd8b7d16ea05ec2ef84b900e6000c19f8b770466198400e8b7b00e62ddc119817b0cca02845ba806b0005007625b83eb0d1e0abc00e801516ee1b64055836f0052064a035cb770466178c5be833f0bbe05ec25b80390d1e0abc00e8b770d1e08cc33285d30a0e2f2c49d87af032900762d387570c2e07f40a4400396fa2dec30f8ecb1a261c5c6f481ed00e6366c0b48e290e3a1cac424888d16e200746f8806b0bbe2dd40bd80cf0cca3e947c98f430ae63ad4511892b16ee37fc25582331c0e28144038ebd01ba01f44b0896f1486000c34782330cca06bc1ec864e80073f1c0018e2916ee12ac6f48d1302d237c46ff8e07140a201c5b885730d1e08cc75a8f191e862de45be821d0c3e20f4765895100fe07444f587e111fe23f46d783f50b92162c4a0827d0116167c69480570f2e1f2c0b18455071e0fc2001c0f701ae000a039c06b16f6177c5be8b7502f6033c3328b7106060b1c299872916f222443fc87550cf22ddc16b80f7030204b430281dd039e07543be820b07a60ca402a86a901f2039c1be833712020cfc1d1825d088101ae0398b7116ea2dec0678e2916fa2dfc68983d90106366c04d8daf0b9201aa041c3d916f2177c332817b060614cc5be87bf11221fe43aa867916ee0b5c51a8a07025a05340e785e501e6050403188e680e72dec2e886450c862dc400e8b75019e2de4714866502f60b1c7e385df060614cc7828b7d043a187c7d28b7f1d963e4c68987171bd207b42a8844f0106366c0b48df110921c74446872b08be026c7a18eb5144618345bb8dff095604b470382c3140a201c6d78f0d0b9224242c5809312de250408786fd01f601ca04dc5df0cca0cfc24a809b06a603b40d9803d07d1020e5bc83030bbe1fe4260809d0d222b5c0b882d70b721ba451a837680d73e4c7828b7d16f6187c7658d130e2e37a40f681690e3a1cac22f844f109222346f88dff1c0e2ddc2558a0506ae1cf44038f0d12120b9c11982531f8e1a3c18186650106033c00e8fa51e8603544b784c5015a01ac3eb8f99044604dc4a140d59a262dc441e8d2902662814765871703da1c74395845f1e8621244468f931d6a288c306873d12c2201c786890912de290c035874d1f3205944a182030dfa05844a0854314763efc4c9820d1635034e34788d2819f2d245bc40039f4a2dfc7c9896f148601ac3a68f9902ca09f410181610a863efc4c9800302090286149826e81273e4c7d2844f1e321fc47828f0d1e4226ac521872f05ce2dfc03989f31132264c045814706e61bfc0678af2808f1bd402380e881070f64049844d082101d6186844f033500765be8b75003a09945bb401d803a01d42468b7d16e60f540af80d280eb2df47148b7116f205ec5b98075098a3c6400e866516ea015c6958fa51d96344c38b8de903da3d0c5a48b7b0c3e177c08b8fc716ee12ac16882330d1e02b40d3805f01422dd403a801d16ee1a3c5b982d1046602b402f8b7d00ae19940bd84c5034e12ac5bc8b7116f6045c7e385df0c3e2d247a18e291a563b2c68987171bd205bc0f68eb51bfe26d41fe888d0e56288c49580d5010628147038df10216127c08187ee81ab1a3c1198fc70bbe187c5a4817b1e3219947d280d507b21ea409689f704320e7c0e784b48143366c424871d111a1cac75a8a23125602840418a0502661fbc21d81008143344c38b8de903da366c38e872b10922234511892b1f263c14227860d0fe21cbc6ff82e70141020e7658eb514463e945be8f931d7a0374769896101060fe444140d59f2615444c980d4822f05ec273885e81ab3c1422781ba8143344c38b8de903da2124446816b1bd234ac05040d381a60354568864a80eb)))) (q (q (ReplayFast.packedGroup 6 0x2dc4019895d13be2cf450580090c8218ec59e8b7516fe17fc5bc88170ec229dc393400996fa23d43e889bb16f2271c4df8008806700cc06a8b7316e213444ef863f0c762cf45bd807b135a021c17d891680672df404787490912177c16a402f80162dd4017802516f100be0058b7101aa2dcc5bf8b770d162dec017895d01aa2dcc4ef8b3d00162dc4505803316ee2dd40788b7f0bfe03545b98b7112ba277c59e8b7b0f9a2de403d88170ec20f6453b802100aa02ea019cb7d11ea1f444dd89c7137e00245bc402f89be00bc5bf84df01aa2dcc5b884d113be2cf45bd807b135a021c48b83d905f500be5be808f0e920f643ac85df00d9002640b8009019d002e5bf8b7700160f6415d401d9e8625bc08589431e42250406e4015867e2c5c1b7809c80233d0c2e08eb512823c14112805101ea01344b783230215003e1ec842080172ddc1198b7101aa2dcc5bf8b75031e1a2c5bd8b3d0016004431d86230c7e07645be89e30e9227ec1af818b003a1224246847d001e05040c9836f006e204400a8078803b23d45b989e316f22cf44d98457090a2b5c55886cd0afa0b943af868c802b01642ab401196fe2ddc1ec867e8017000c5058b3d16ee08cc5b880d516e62dd45bf8b7b13be2574005863b0c4618fc5bc86a3002218ec5bb867116e900465be89310e9223d43e8800908e6122435a8249137626fc067882b105a004430287f3040a21c446c8145004e18c435e401196fa2dec4ae8b3d1262178c47a8b7704662dfc5ba818f0d1602241c68011036e29fc2728129086a24ea008cb7516ee0e340838b7101aa2dcc5be895d167a24c45bf818f0d1602243b189df11ea26ec5bd860f096a0b5c08e8059004e1d6c04886490fd20514100400b96e203545b9895d13be000c5058b3d16fe2ddc3458b7b16f21a8c0088b7701aa2dcc5bd861f16fe25744ef80bf16ee12ac68980d51a522dc45b9883d16ea37fc6d78127022a37a400e89cf1d6a38a451d87f50e2e029c41a884905b6225406f8b7900160bb439280031f4e3d0c04785c1045a3b2c4a08f05015e037402880f51b36013410e896f0b6a0c8c592874d01a20322008cb7d07b224c43a488f50fa226ec443890d137e0024067882b105a00445bb82330cce09840018a0b16ea2dfc5bd80150c0a18042a085a109ca225c0228122802b2dfc27b8b770466199c1308b7b16e224c42f18b75031e1a2c06a8b7301121d8c0198b7516ee0dbc0db8015011a160c0218381007600bc1698206806712d41078059023a155c3ad819d0c9200cc01788d9028a0e12094c50700762932091c4d30339033e50580cf026a2e32004c8a5001103065ba87630bfe2ddc25a841d00b20302090cb790cbe02bc57c8378822f100c4814115814e0632088c0f901e6080a064c0ff00e203cc16f80f901923eea07ac44f01e9043e44a813905163c1440289c3152e3b2a085cb250e9a03dc101816101920402084c2eb051e3afc12541058e2e07245ba4103839a3e6c2db40719f8201c2080cfbf00e103fe7cd8faa81f73afc45e40f99f8e196a07bcfc702c903ce7e382b681d724ac39740e98e5a1cba073c92b0e79037e379880a81bb2c1478740d992460b5c43d40bb81762dd203dc07b16f102be0cf8b78803b00745ba401394922dd2007c00f0025007e0578b7a801b007c00640d785da068a06acb7f00b62dd2067cae7160e2b92054c4750152064a063c815122d019635c8b790ff2248c4eb85ef141a2ca440a8a19079214740118064818b0c0c2ef834d1629030e2da844f033503062ab819c816f2874115408d811a08c401440af86960a42055c82d11a1029e0858b74813b00f44b6409b85ae03ba039cb751b5e01ca049cb7516fe02dc063408b9322021678c844f0fe1020e083839c80ff344c5b88b731a5220f4375407d9b5e00745ba4073843a27b2034cb2b00a101160c1804480bf3c6422781c680a31bf43cf404d889e2422022c17509ad00a6136841314a6103a013cb7313be1a7a00bc01700f9000e001823316ed005613680611275000e5ba8b7b002a009c5b88003005201340398c010d6a011435c806900be2dfc5518b7916ee1994028868480fb2ddc00f87af17962b82039c02716ea000c5bd8015005201345278b7680d3009c5ba800316f60054014804d16ee248c527405191ea254c55240458bc612e42ef806b0126079c022404d96f212e42ef817b0cca223c4f084a907b20c0c2a884f901d61d8c378804586de1562014cb7b004e12e42ef817b0cca000c5ba8b7116e600a411c89fd00e62de41b781a1007a1e843b281e103ca090c10a8b4907b22d342fa88e70ffa09ca014c01516ea00a402283eb00a100a60228b7516f600540138b7316f2177c332800316e200a45bf88f516922a8c1ec8b7701460b4407f868f0d0a055405682950062168409587a111f601f456c404596ea2dec0138b7316f212e42ef817b0cca000c5b880830bc611d40458c010d6a01a426f818b10ba14dc0c9866f010a03643b18043009a1d9415c814f02a20112034cb7116ea2dec5b98b79000605ec04184750116300425c85df16fe2a8c5bb866105a2064c3378085014e01a41ad815500fe09140c880c10a71024e2ef806b06061bc2045cb7516f600545b8800316e62de4041847507c2192c417806a810705ec332897111ea) (q (ReplayFast.packedGroup 6 0x20f46948b77095637fc6f48d130dfe033408080f3040603e47dd80ff02063e9423287dc80032ddc017802516f22d245bd80050ffa1ffc5328b750cc200b45bb8b750cc21ffc5bd8023067e0c0c33183e1092a03b401a82351432000402a840f14422dec2ef8303092a2ddc00f8059032605dc05980610a7219643478288806b2dec5ba8023067e12541818a6516922dc444587a30efa0162016c065005a00d440a8a19122e24144ef871916e601bc168803d0efa0cbc071403596ee1ff43ff8a65005a198c5bd830316ea19844838b4916e224f45b98057006a0d0c19e839708f211bc19788f102b100d65ba8b7116921ffc3fe893d16e6015c5328b7711161e8c3be8b7b005a198448385df00921c644a589290e6218a40588b7b060622845b8871900421b4c1c388c90e8a1aa409f4005805e2dec2ef8b77004a2de45a48b7111162b6c02e806500da205c409881512f2252c4e187190606198c2228b7500de00f4197804f0fca17d403180050dba00d448b406d96e22de45a4867680931dd4197806c805b2dc45a4890716ea2dec2ef888b0e76270c386832b0b8223ec0248905070e2dcc48086a91432255c168805701621df432e802c80ab2dc44458b7b0e760124037402380122dc444580e500aa008c40b845480df0c0c2ef807080db0c0c037820080cb2de40128b7d011e01545ba405d96e22de44458b4916ee2b6c0178b7b0bbe0174032833f0606198c1f0849501da1dd43ae80590e8a05dc05e8097115614e44b185790cb201845ba80e106f501965bc8817004a01545ba405d96e22de45a4867680b32dec2ef8b71111601640d2837e805f01b45bb800916f200940b68b4900ba1ffc5328b7500aa0b443be8065005e205450c8119120a1c641ec80e2805f0194012800916ee2de402e8b750cc205b402a806d00ae1ff43ff890716922dc45bd893d0cc600bc4808343067a0e5c23c894b065e213c0ac402f96e22de4445802516922ddc0368b7b0bbe00240b6805d16ea015402b82d114ca1df403287fd0ffe24f4181802f0cc201dc5bd8b79004a00240b68b7700ba2dd402a8b71169201943ff87fd00da0b44532877d0bbe241c181888b00ae24f401787310c520f640718987004101de2a689050e321dd4100832f00df09dc194402f96f62dc439d89c30e1a00bc196836680cb2ddc0368b7900ba2dd41688a65004a00240b680550efa198402b8b7b0bbe2dc44458065067e12fc23a84f3064e13b417c805905ea0d34291870c80bb2dec2ef806d16ee00245018b7916922dc401283f716fa01dc409881512f22c2c1e38b75076a090451e800500de068436e8079001219845bd85df00ca017419382f9160501e64a58719060601c203bcb7916e22d2433b4071951a1d72036c02516e6277c5bb8b7916922dc4032806d0ffa1ffc063893c80db2de45b8800916e62dd40128b770cc22d240b6805500ca00dc5bd83030bbe277c4458adb0fca00140368813102a245c01086dd152501b65bc8b711692222c366406596f6177c5bc8025001205b45b88b7500aa280c44580650ffa1ffc19f806d102a0464494884b00b2089c092406d96f600240b68b7500aa0cfc53285df16922dc444587a311361df408c805880cb2de45b8800916ea00943308b7b0bbe2d24501816d11160fdc56d81ff16fa0194409881512f20f1c51e8303006e12543f2806f06fe001436e406596922dc444586cc80b30f840fc405580122dc444580e507b2008c00280ef0fc9010e1e08043164100965bc802516e9013e4b1839705dd012e4b18397065e1dca020c38906e6207c0d4822a80773b240748eb5100900de4ef8b7b07ce0f742dd832e806b0e1c4ef86d6805f00bc05a4033898a219c1d087a88043125438c89a6801f042c00740158fea0892007cf930356061407b820302c20404038840b1f4a2002006cb7b16e2240419f890280132dfc5bb84f10011002e7dd874d00e20442004cb75001600240128b78801300240058b7101aa2dcc5bb8b7f16f6277c01b800b16e203545b98b7f16ee2dd40c7868b16f62de4043888b1692003c1ec800d046a18e431089d90eaa026c019889b14ee008c3ff8b7d12f21534040854b13f61814350860f00ee0c12006cb7101aa2dcc00583d916ea2ddc007807b16f22d24445808713be2dfc0c7868b16f600345be88f513f60054244806500420b5c06c80270792085c40a87ff0a9a241c2a587b90d42012c18381a9006a0802010cb7101aa2dcc005807b16ea2ddc1ec800d001e2df45bf868b031e277c5bc8087169223d400a80650d6a1abc2448b7b13f60024010403789be2de44458b49006e08d43aa889b00f6021c3ff85df00da245a01bcb7716fe0f643f240358cce10041b2826280432ddc0c7868b051a199c28182550e46096412d803b006a02e40218219025207a40db8582802b2dcc4d389270ffe1c240eb875b0d1900365bc8b4916fe002c5bb8b7101aa2dcc5ba80f10bfe2dec007888b010e277c004818f0d16008416b80d90792085c40a87ff122e0cfc246808916ea2ddc34586670182003400a402196fe2ddc0058b791692013c5ba85ff031e1a2c1468b2d0042010402a835b0ecd003e0048b7f16ee1a2c0074033911608ec11e809b012500be480894a80132dd40058009004a2de2004c02f0c76002c06a8b7316f6) (ReplayFast.packedGroup 6 0x113c01d861f01d500167148b73004e00145bc80011bd2344c6ff8d2916e220f45a4803500262ddc255871703da26d405387e705b605bc176800900063ad442889cf112a001c00789451d96201400a8b7b0c3e0a2c1198a3b00223e941ec87e4802b00045b880090006280c5bc8b4916f6003c4a28a910ff2169444880070cce2dd41f08038801f2dc40008b7316f200145a48eb516ee12ac68987171bd207b44da8dff1a5220f405387e705b600d400989cf112a05bc176885116f6009c30f8b751b36087400b8f430b82043c782801b009a25bc0078323089e039a007c00516e6001c5bc8b49004e2ddc1198b75001e3e940c580370fc9003e714800716f22d24007800516e22dcc00b85c11e0a3d0c6cd80011bd237fc6898d29107a029c3f38b77095600d400989cf1d6a28ec00a8068803700546d785b28033029c3f389cf1d6a28ec00a8b2b00a1005e003800100062ddc5bd802716ea178c19f84950cce08cc130830302f6080405083290cfa01142858650800f00045b98b79000a2d245bb8b7b004e277c003895d0f9a2dd400b8b7716ea2dcc5bc800516922dec01389df000e25743e6833f0eea01ac3308112802f26bc116890104660c0c3ba866100de080427c8049009609c40c1821507220b0c0e58876800f2574000800300122dc42d189c3105604ba002cb77000208cc00280191e8612ac68987171bd207b44da8dff1a522dc45b9883d014e1f9c16d816f05da2de45a480350026273c392844f1e322dec013861f1c5228ec07d80eb07b2000c0038b77000208cc347800508ce00645b98b7916922dec5ba83d90cce00240018a03154623d41d6803d152e168444b866b0a160112003cecb09aa0a2c042896f064600743f28fa4800b00647a1800116ee12ac6f48dff16e22dcc5bc8b49006a004c2278f1916f6009c7148a3b16ea08cc347801707b2002400188e302423ad44a08ecb1b5e0014782895112ea27ac05587e10aba0c0c2ef80c5000e1ccc0df893905861e8a00ccb7916920f64000866716e22dd4004800314062dec00c801b152225143fc889100c1006e0008b770956344c38b8de903da26d46ff8d2916e22dcc41e80a70fce0b6c5bc8b49006a004c4e78e29147603ec5bd80270c3e008c76584d5051602146cd823300322dd434780170036088c0b782ed0e4a113c78c80eb1d6a250406e8daf00be3c841918075003d008e6cd801900022ddc2558d130e2e37a40f689b51bfe34a45b88b73107a029c3f382db02de0bb45bc8b49006a004c4e78725089e3c645bd80270c3e38a451d80fb01d600f475a8f0502721fd4595809f0dfa1bec042805f0336008a00cc0090002000c5b98b7916ee2dc45a48b7b004e04840148b7504661a3c25b833f092a0f64333805d0352006413882950a061b64161826d05ae1e8c04c83ed15ae2b344168ac30ffe24a43bc87210a920db40a9811a80532ddc3478b750d7612dc00d8b7b067e12545a480010466005c1ec866716e200240018a0311ea278c1d6803d0296177c44b80c10dbe1ea41f8886500521d140d487a301320db456688250a91009e5b9800916fa23d40318131004e2de45a48031124d009e764800116ee12ac68987171bd207b44da8dff1a522dc45b9883d014e1f9c16d800900c601f44e78daf16fa039438389e311ea2a8c0b780d70cce08cc5ba800314062dec1f08b79128a2d2401e899d164e366c7828eb509ca299410e8261027220143d089991c52011c07a836b044a1bf402689ab064601045be80090002000c5b989e300c62de44a2803d07c22ddc5bd84950cce2dd45518b2714ca280c47a899d09ca1e840468b7102622d240188a37137e241c1198261151e110c05287eb019e21c41fa802704a21f3c3f482f30402062c4204041803e030c1c4804080c73b245be8b77000208cc5b88b73107a34a45ba84ab1bfe00240018de91a263c64347844f002e018c0008b7516ee08cc347801707b2113c78c8b7d11ea00245518d130e2e37a40b781ed136a12ac6ff8d2916e22dcc41e80a70fce0b6c06b8ec90cce000c5018b7b092a2de44a28b49007a2674593812b1b360ac4782835f1d6a13945328daf043a1d8c4cb8805027200ec3d083f113321b7c04285d3045600a43d182250e8a06a404c805f1e420f941b68e2907960c8c4cf85490df61ee40cd83f5003d018e7a18b791c5225145a4803d1b363c1475a8daf16560012030c5a500732ddc20f803905ae20ca02ecb7716fa2dec07688dc80b32ddc119868f117e119c4de80db015100965bb8233004901065bd8b7106e601042e982d70d3d00160008de91bfe344c6cd81690fce2ddc255807f139e1c5c0f689b505b604e451d8015009a05bc176885101ea25bc19180510df6001202ac9011109013e5bd800116ea1f2c5be8b7705a21eec19484c500ae00240018a030766058c44285ed0c0607ec2ad83df0906010a016cb7d16ee019c2f1802c807b2d245b88b77000208cc4e18b750012000c5018b7b154623d41ec882f164e25dc095803114ca225c47d81d30d1e1b842518b7280732df419f8b770466034a01acdaf024d00be6898daf020900b602b833f16ee0b44119868f014600e43dd88d30ab617b409e8042804b140c0228a5b0db5008e191801f801e214c7d24005801200040018501032e2dd410e8b7116e6))) (q (ReplayFast.packedGroup 5 0x60c0ba8503118a0284012867d0105003e5bd800d16fa0cfc0028b7508ea2ddc000847b092a015c119866704c20b44194820101720bdc3b18143032500365bc8b4900022ddc333800716ea001416880090006280c5bd8aa311ea276c02983ad11c20f6401e812b0062299444b8025124e008405b400b8606198427c8396800f2ddc5ba800505a20024000800314062dec00682330cce1a3c1ec87bb083e1f2c49180071522002a003c00116ee12ac68987171bd207b44da8dff001a0f64333841f124600bc3f382db16ea001416882330f761a3c3e587dd05c6028c45f8007015a2dec6cd821d00b23d0c4b78085001e001c5bd800116ea003400280591e8625bc0428d9b16ee12ac68987171bd207b44da8dff07b2199c20f8923005e1f9c16d82d104661eec34787cb0fba00240018a03075a139475a80331d92288c14580730d01003e5be8ecb16f2015c262811f1c52013c24f8043140a0e5c4cb8141051636bc0868108801b00045bb8b75000e37a46ff8b3d005e1f9c2558d130e2e07b44da82db001e3b2c5bd8b7d0c3e2de400282330d1e028c171802d009e3d0c006896f1d6a3c14045400f80022cf40028b750012000c5018b7b154623d41d6814b112e0042003cb7716ea001416880090002000c5018b7b000e2a4400780010006001c0908b70801f08cc333868f07b21eec20f87cb1246002e0fa8b7d00ae0ca45bc886300aa0f7a003c00116ea001402d8fa516ee02b42278f1905a212ac68987171bd207b44da8dff000605bc5bd8d9b043a05a43f382db05da003c7a1800b0466199c34783d9117e028c17187bb04c2107c3ee8923000e002c0008b7707b2199c20f892316ea001416882330f760b8c0c8868f0c9a016c004800314062dec55188f5075a168444b8377117628c4214400796fa27d45bc8057098a047c027849f00860e5c0a08daf00e638a408681090f36273c06580fb000e0374145873f009a0072005c00500262df42628b7116ea2ddc02b8b7b0c3e344c38b80011bd207b44da816f095637fc6cd81690fce0b6c17689f51d962cf40078f43043a016c7d280ad089e3c6416880090006140411986670d1e0f6445f80a305c622b43dd82610db20ca424f804316f2013c75a8117072e288c782814101d636bc0398e29021a1cfc0e6801901fe2c940054013967a00045ba80050012000c5018b7b154623d41d6814b112e00465bb80ad00b60b44119868f07b20b8c2e986d90322112446380fc801f00145ba8b7b00b200445ba800116f22d241ea80050012000c5018b7b11ea0eb40a58897001d00465ba8b7b000a00b2007cb7704661a3c37040079e32) (q (ReplayFast.packedGroup 2 0x99a001c001007e2dd2000c001000600ac48c8b7680070004273840516ed00060018b77001a001c5bc8b7100022dec5be8b4916ea24044a589c30e32002a001cb770d1e00345bc8b4916ee08cc0028b750146013c1714001801a2df4000866716ee08cc5ba800505a200240018a0316f6178c25f833f001e) (ReplayFast.packedGroup 0 0x16ee000c00082bf012a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000800100000404000040000000008002000a000000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000800100000404000040000000008002000a000000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800100000404000040000000008002000a000000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 85, 87, 101, 115, 154, 174, 182, 204, 219, 235] 0x8000800100000404000040000000008002000a000000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
