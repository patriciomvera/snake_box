import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ea1b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122894))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x10d18f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61b43582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e899) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0x11e23445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d459833) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134838))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x5)) (.fork (leaf 0x1622b454831) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc3a873) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a625449883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xda1341680d)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1ea3cc5a8b3)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c43786d) (leaf 0x123896))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1111c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc758af)) (.fork (leaf 0x16629451883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d439855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1de39c578a7)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844f899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x18624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x5b036)) (.fork (leaf 0x1121b1) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e234466851)) (.fork (leaf 0xee1cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a839) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda19416825)) (.fork (leaf 0x1ea2f45a895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac668cb)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce19c23827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822c4578ad) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da39462865)) (.fork (leaf 0x14224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21e434867) (leaf 0xba56d236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233464851)) (.fork (leaf 0x1e61d439833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd214424809) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ba354668c5)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21a433865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023f460881)) (.fork (leaf 0x1e22c457891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021c436851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a22c448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x15222414809)) (.fork (leaf 0x1722d4598a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec39833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45582b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63d479873)) (.fork (leaf 0x1131a5) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1422744681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346288d)) (.fork (leaf 0xde19c2782f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ca38c52865)) (.fork (leaf 0x11218f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x20230440841)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744c821) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19623445883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1111d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12689c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61d439833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45a899) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d236464889)) (.fork (leaf 0x1da1b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1121ef)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc2b837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045c8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc54831) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c437831) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1111a7) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x132834))) (.fork (.fork (leaf 0x10218428821) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12222408809)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x17a2ec568ab)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1101d9)) (.fork (leaf 0x13224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x6604c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61cc31833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1da3345688d)) (.fork (leaf 0x1111b9) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc2782f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10f1a5) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c71863)) (.fork (leaf 0x13e2444788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239464869)) (.fork (leaf 0x13a26c4681d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 27 1 2 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4d88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2bc53827) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca31452865)) (.fork (leaf 0x1a224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ec3582b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844e821) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10f1dd)) (.fork (leaf 0x19626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x18622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x5702e)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234466851)) (.fork (leaf 0xf61dc39833) (leaf 0x12581a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x10216d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2b452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x130830))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3946a8c5)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32849) (leaf 0x11b806))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43a86d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023c460881)) (.fork (leaf 0x1e22c457831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13625449883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722dc5a899) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x73066)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2644b893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15e27c4780f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1622b41882d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c69857)) (.fork (leaf 0x106a0b) (leaf 0x129822))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021e434839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844e899) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea19431825) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d83f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x85)) (.fork (leaf 0x1822c456891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61d439863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d234464889)) (.fork (leaf 0xda1942682d) (leaf 0x120810))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10d1ef)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x15a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc33857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023fc78881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c437851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1cc32855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x18628c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x5d03a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x11718d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1b235c6a8d3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14227c4d897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da374668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da39452865)) (.fork (leaf 0x16224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844e821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d439865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844f89d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235464859)) (.fork (leaf 0x14622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x5602c)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c234466891)) (.fork (leaf 0xf61dc39863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622bc4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394668c5)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19631461883)) (.fork (leaf 0xf21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc48831) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c434851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x340580a012223846010) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1b23542c855)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x19222424809)) (.fork (leaf 0x1722d459895) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1f63ac5d8ab)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c48821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1c23746689d)) (.fork (leaf 0x15226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x72064)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3986b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc568a9) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da374688cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x12223c46889) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc53837) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844e891) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x13623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043c841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x87)) (.fork (leaf 0x1622b448831) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf61cc35863)) (.fork (leaf 0x1822e45a839) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1131ef)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1141f7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d81b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1f63cc5d8b3)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d638c658ab)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c23646b859)) (.fork (leaf 0x1f61ec3585b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c436869) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a228448889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c629c51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1322240c809)) (.fork (leaf 0x1141b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21d432855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x13583a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0x11d88a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844f891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x6704e)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1111a5) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c17827)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c69857)) (.fork (leaf 0xee19c2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17e2844f897) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3346288d)) (.fork (leaf 0x108a0f) (leaf 0x123816))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde19c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15629451883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x14624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x5a034)) (.fork (leaf 0x10e1b1) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1181cb)) (.fork (leaf 0x10616d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2d452825) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10f18d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238460881)) (.fork (leaf 0x1e22c4568a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61dc3a873) (leaf 0x124818))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x16625449883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce19431823) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b43284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c5786f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61b43584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f821) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ba3546689d)) (.fork (leaf 0x1922a444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x79072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0x101163) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec598ab) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e63ac71863)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97e490891b023909765ba819a84b725cc4b8811284b335cc6c4425796661aac3ea424d91d22ce2110c39b0441092e7c081351f05091676d832b1db9090e7a88f5313ca279c08e42418fca2cca11fc11d106e23a211bc6af145108d67568ec284673c540988f1684573e8c115422d875612f2100c2011f5908ae1008faa840f081c59c422993aa274c5a54223871a2cda110c4d3098d087e4e58b3c843718845db8622842b090410a42198f361e5210ac841167508361c18b368417134c26042098e76196a0cfcadb033d081e1828b8b060d08167a884211ea5080e7cb84db1f3108067d381391f5107fe568819f8d161e2a061c19f165902e605c80c3023907be0f78b388117022c2dd8b3883fb04cc20541fb965a1a1c37e41f9824a197c359865a83ef0ca419281168333066459641f58c062ca20f9c4ed097907b648581ec83e30db41a941ef81b223940f6c90f023907a627684ef0f21079e55d8aa70989079627884bc83c720ec4eb899283c322d445c811281b32ce447080d911c9077e16782d5022d07767e48fd882db05b471141db82da38820ecc16d1c3d075e0b68e1c83ab05b470d4141828234d20e9c1411a6507460a08d30839f050469741cd828234b20a3c1471a4d071e0a38d248387051c69141bf828e34820ddc1471a3d052e0a58d088373052c68341b5829634120d9c14b1a0506be0a58d00835b002c67c41a182be32a20cac15f194d064e0af8ca48323057c651418f8292321a0a7c14f18ed06360a78c7482a30544634416182a2319a0a2cc5902c20514625418b82c2311a0c4cb270afd061e591856a830b08fc4218b3a83031a04381417f84aa0b020bec6370c722d2a0b8cb3b1072275c4ca403b8076043a0b7ce351c6e095c59b416d9c2e000470c416b9a1619b468641698f321e6c3ce879f023a22ac4578b4a82cf0dcc1ab4165832a2cb20adcc7f190205362dc8b2e829733f40928cfe828f346c68e81378d1a2cb409b86911679050e6858b731a190506694812b1a5504fe2f68b32827b33ac6748cc316de3312005c00b19b2339a005c1650282057c655815d193a056c646814f18fa053409f8143028e052c09e800b1fae3f54606400b8016306a09ec13d1851052e0a58c32828f051c62041438286314209fc13f18c105360a68c6e8283057c0ae8149029e054465f8cc1195e32a464c8c9b1922322463b8c6902ce05140a08c491896311461c807f186d059e62c861318a905960af815d0292335466b8cc3198a058c65d8ca91936321c63f8b671901058e6628cc3195a2db4657416182c230d408f8c3682c3050461c415f993e049c650415d8292056c645414982ba057c0a481450282316c62e8c551892312c6228c3900fa30da0afc15118d505760a78c7882b7056c0a8814d18d9056e0a78c7a82a3318c0018c64829f31c40918c72829b04fc0a48c5e827f050c09f8c4e8287051c0a18c3e828f052c0a38c308297052c0a68fd51fa6302a0a6c00b1831052e09e8c26829304fc0a28c4c827f050c09f8c3c8287051c0a18c2e828f051c0a48fd31fa230220a4c00b182d051e09e8c24828b04fc0a08c3a827f050c09f8c2c8287050c0a28fd11f9e301a0a2c00b1829050e09e8c22828304fc615814102863f347e58c028287002c6084141827a307a09fc13f02823f3c7e68c048283002c609413f984204f65928c1c80172c84607400980122ebc005413b80122eb4005413980122eac005413580122ea4005413180122e7c005400780122e140054005800a2d6c003412b800a2d640034127800a2d5c0034003800a2d54003400180022d4c001412580022d44001412380022d3c001411f80022d34001411d964e2c8c5a34117964a2c845a2411396462c9c5a1410f96422c945a0410d80162c7c004410b80162c74004410980162c64004410780162c5c00441059616002a081ca7300150406538800a81ff29b400540eb94d6002a070c9530015037e431800681bb218400340db90be001a06cc85d000d035e42d800681ab216400340d1904e000a067c81500150336409800a8197204400540c98d52001a063c6a5000d0316351800681871a8400340c18d3a001a05fc699000d02f632c80028177194400140b98bb2001a057c5d7000d02b62ea80068157174400340a98b9e001a053c5a5000502962d180028147166400340a18b2a001a04fc593000d02762c880068137163c00340998b1a001a04bc58b000d02562c48006811b161c00340818a96000a03fc543000501f62a0800280f7001c29f800480f3001c29e800480ef001c29d800480e7001c29c800480e3001c29b800480df001c29a800480db000c299800080d7000c297800080d3000c296800080cf000c295800080cb000c294800080c713fc00440618922002202fc39300110176135800480ab0984002405384460002023c14b0009010e0a3800480830514002403d821e000201dc10d000100e60858000806f041c000403382020002018c0a7000900be0518004805b0284002402b81020002014c07f0001009e03d8000804b01bc002402380660002010c0310001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801300050036000800f0005) (ReplayFast.packedGroup 6 0xb2666d828d9962331a0adcc4502b50776621815a834307740d082c91f7d06860d08fc683bb077414682c91f790a360d08fc48497092c7bf828d1ee9092e1258f88857f0afc7be828d1ee50afe1258f8683b7076c1658f1283b708cc78f41d983b20b2c78841d984663c720ebc1d705963c320ebc2331e3107460e881d702de39020ebc2d11c9d07461678e5c839f073c0e8816f1c7d07461688e4c839f0b3c72d41c38386073c0b78e3c839f0b4472541c3859e39620dfc1bf038605bc71d41c385a239220dfc2cf1cad05b60b681bf05de381a0dfc2d31c2906ce0ed81b305de38120d9c2d31c2506460ec819105de380a0c8c2d31c2106360eb818d05de38020c6c2d31c1d062e0c581d102a2344c0e1418b858e34fa0b0c161039e06fc0d98d1082c30b1c69e415b83220afc0ad818d02c2062c16a43bd8cde2cba1ddc563009a2ca21dcceff06de3bf215ac799166a1e743cf879b023a0acc15a43b7967e13ac25e42eb9db63b7414782ea85fb0da417e42e7967a13ac173420b84162cfa041c123010e020a1d7c715037a33ac67486350c5e0bc40798b2882a72cbc3be8bbd0ef50466095841f0252068c08c8152875b130459f43ab8dfe2cb21d2c4bd167d0e8e2638b3e873f102c59e43998ef22cba1cbc777165d001e0038818872b1c0c59643938dce2caa180c3011671000600088288723264c59d438f939e2cf209cc13915d90e3600288668713271459e4387939a2cf209dc13b0a3d03a60748b28870b17fc59443818bfa2ca21bfc1270bbd0df64738b3886f3238c59c4225800208921bac8e516710dae4518b3486cf228459a436387d62cea088c12502210c0e1818b38860b0c1459c430986122ce21b0c1230105038e0718b2881db03b459440e581ca2ca2073c0e716510a6614c8b34806b047c01a419b83362cb21afc3f316750d761f78b3a869b0fb459d434b881a2cf21a3c41516790d162098b3c832f065c596417b82f62caa0bac175165501d6001807482ef05dc595417982f22caa1a1c1250cb50876003821c85870b0c59b42a185422cd214fc29f16690d064ca8b3a867f265c59d433d8dba2caa19cc6e516550cde36f8b2a8663266459d432f91362cd2195c89f16690b061608b36864f1dd45974323931e2cea18cc4bf167d06d609185a683271f54599400980121492027cb3b149209ec135404d809e013459a8567165505460da819319e633d409e8151032633cc674862f19d505465948cd919ba33240a88315995a02d4657419399b2064a12fcedb04be3b720b9c17316550c4e59e84f7167a04cc0a541f596521f7c2db81f4862335b43878d6e85ab0b5462b419383263382101c2031f390c3e1018f9a82b7056c64142bf857e324a186cb39107a25044704307913a2cd217dcf771ef20bec2438b3c85ff12042398b4885fb2ce41b68373166a20f447442fb9eee29647bc42f79d160b5c74642f59b821e846e1429b9db6244476e4055966a0a6402a829a85e31c6c0e2811d000a045a177cdfd035a37ea176cdcf1b82370c5c142eb924e2d2a174c35116d60d6a173c25508290b960998412833b067459642e386ae2e541a842e1916e07ce0f98b3e85bf2ca40768b5f01d1056623f815908a10b76580856c835b201459941958712063e2e5861a82c72cb4345826282bf1b2c366811282bb103c59e414b890a0a220a4c11f0a9d051e36386bf0225050e597877d179a1de20a0c03d00a6043a05bce8b05ca3a32005c14305ba05040a3814f1a32052c0ca818f001605240ae815f19f233ec0b181ad195e32b46758ce918fe320405b85f3165106b66438c9b035a32bc675860b192106b66548c97194e32f46688cd919c5063e0c78cb7035a04f46664195835a04f40ca8cd119ca002c67d42dd858e350a0a1cd571aaa0b746a281431a8d0b760a78d15038e074c0dcc2c71a81053e0dc82dd032633940a7819519a50b7667b819319b233820c9c14f199e33340b18151828a32ca0a7c145031e32e20a2c19305ba0b7c0a7815105aa051216fc15b19090b7615f8c9485ab2cdc16a8c550afa314a16acb2d18aa016c62942d39c12001c70542d19c86001472242cf966e39441438e5285973c241118f0a851b0b2c1468b3b1ede292c7b642cb966a0b2c1468b3b1eda29347b742cb96563db42348f6e851b3db41328f6e8407080c7cc827b1f2d080e59d82031f320a347cb420384062cfa164cfb902763eea0d0cfc100123f0a0cac18f197a068415f815d1931063e0ca82c902b6063a164c2bf192d056e63f8b2f1902056c0458b28858f34dc59986cf1a710b1634587f90f250afe64785cd19210aee0938116856b20dc45142b3927a24dc5a542af851a29dc2634277800209dc1178224855b1dec59742ab947228a2154cb2d0dfe0a4c051811c853b2cec4ca8bed132d0a5e46f8b38852b1dcc5974293965a098c05f86fe85232cb4403868504c502460488116851f3b6c76e8245125e2ce2146c4d504f62cea145c4c3167d0a2612a840a8503259c4b4811284fb1b84595427b95722cba054c61f015209e6314811c84eb1074139c41f022d09be45488b3023902a630f80a90c3509b64708b3884d7264459d42699ea2276c7a94267925624c408e426588ca290c59a42638dfa2cb2130cb3b083e04641f742039f2e3e641018aa91671)) (q (ReplayFast.packedGroup 6 0x774028815a8907120c59c849f095e2cd21dcceff1dfa147c1dc84ad1669147e1bb8b288a3b05440a7437d86fa2ce228dc3111a8d146659c85b512620a5a0a5c14b1679145e59f84eb0441144673b8e7e8a1b27dc4fa811c81fb081c07e81168897112c59d450b9056211c00040d581aa0e1a06fcb3b166a20e41b580df0645141e12a8383063d125624a8b2c83f3044c12d868903f114165698ae10745140e31080950c35140659d8b35023a10c441c80df06d511d62df847489ff18ac3168b4a89fb189c2df862089f70e0c59b43079496099459d40d7860e035c19744f584a208921bbc4f512920ddc59a44f5928a2ce2042c08f0109035606a838889e718cc3188b4a89df0a0c274c38305d1139675484939d823b4c24944e385b6045a270cf4b080e12247ac8f5b040a3cfc7a241b79ada06dc6b744db826e1e4a0b0cebb1d9e3b8a0a2c5c50f1504f60a2813d02c113660ee804d02b5135e7348e7e89ab35b43908d6e840f2ce40448329040d13266b681ab1add0cee76d833b1db9131e5958117082201142204345967a05745c78344898b3ccc7a244a989522cb2253cb2d02c61a2c25344c19ada1c6c6b744bf9b2e367a25ecb2d0cfe0e54063879489772cb433f8793018e0e52133cedb04ce3b7225cc24d015e09b225bc28504fe043a25acd6d0e2a35ba258cb3d1e8208142008f491eb21222257ce25042a389a256cefd06f63bfa241ce25030a389a20dc41b090512ae41e899a89531a2c52b8163094f025c1ca449387ea102c1fb8ef507f6076424944a38f32128a224c79b089112966758ce901e603e408b42ad818a0ab2251c79f16950d867698ee6810b02141b044a19dce3bd2154c07300de0264154449f9c4a08f4713449d80b200d224dc09b011a187224cc36906a5125e19b809d0671125652b816289271004794848909233cdc247cf491eb1122616582bf04020c3c0dc822b0341120e20c8b4888fb1e7408e447b86ae2e5c1a94479860e2fa419544758f3a1e42238c79d0b861e4213ec26b018a0cc2051c55f060e028c13e446f8aa60522236c67f0f361e4a235c0c901821e4a233c625177e187a232cb35147208fe41e809f865e027c1b541ef967207bc0f685b5047d0df60f6811d106e0df222fcb3b14722574228445588aa056222ecb39107a2adc136445b965216dc3f5838488b32cec41e866b009d115e59c811d03da16d41be44538d16172c56d878a881f2aec2078b38815b0c9c05682ac88a32cec0cc8430861b2ce455b830c84af1f7412b444f816202cc087423d830a08f459c444d816202cc209443d822610f40a4444b8cd227dc19144498d061e4a220cb2b02ea2dc40bd40fd967208e4192830881f703f407d8b48887f155c0a4443d8d821af4089443b8d6a1ac408943b592fe2cfc1da8975167910ce09581f684331a0c10c443196760cc419f88390cd2047206dc33f01b609aa217c96112c6044a214c5bf0f3a09763ca8bd30f2106664eb89d9023905360a68b28807f2cb412e8198806b00fc0598157006908861108b3e884f2cfc27883a5084b072c0e4810e8847068c0d381f6882b04b4088441387660ec408744118346069c08b440f84f6136c59d440d8bde06d21bdc37b12822ce20c2c185107e2cd2205cee71dd209147678eb11d750b5e45482d71669102659e841b09c60d1a0ebcf251e02075a1e4cedf1de10f1675b8ed087873adc76543c19d223a921dfce651cf50b4e7328e80859f0b4c16742f19b8e376a177cdc71bc10b561638db085a3366c6d8428d9b3636da0eac28d1b1106fe6a58d64835f06bc6af418d9a96357a0b7c16f05de3a4a0b7c16f05a239f20b7c16f031a06fc0ea8e2c82df05bc733418d85aa06341e48df285ab0b541e28ddc85ab0b241e18dc885930b1c1e08db2858f0b1c1df8d9c858f0a3416a8d8a851b07341638d74839b06bc0e68d60835f06ec0d78d4c84971c540de82f084131af44b181250d0e198c10441c796021cba0a2c145038d05860a28cdd02c20b2467841bb828a06ec1468cde8407092c10142cb8596080a203cf4f1ebd10167a68f5e88073d3c7ae44019e9a3d721ffcf2b1e790fee7958f3a87ef3be40ed43f59db23bb21f9ced71dd90fc676c8eea87df3b5c77543ed9d5a3b121f5ceaf1d850fa67438e9c87cf3a2474e43e59d123a7a1f1c1d11ce105b66f3816c87c337a40b643df9b7e374a1eecdbd1ba50f6e6df8dd487b336446d343d19b2636a2005c00b1b01074e0058d7e838f33740dd4145838e051465a41c79962332a0d0cfaf034106e67d78fb4829f053c6b4418b829e359a005c14f001635aa0a8c18b1a9d053e1e881b903a6071c0a8814f1a2d0f460c58d52879f062c6a841a19f660682100cfa50401080e7c98202861f3e3c187424b9ed6092a165cf6904950afe7b282be83b73c1c0ed41d99e0a0762119cf0304660b2c787423384663c6a177ce7905a305bc73141d19c6607420e7ce31039d070e71781c2859f38ac0df416f83aa0b3c1688e2902de38e2168c2d11c8d0b3e1678e5482db37e40b641b39bee06ca0c8cdf503210b4e6f8818c83ab0f240ea82d31bde0bbc6ff42d385a638321e4cdd9078b37141e1cdaf078336641dfcd8705ab35c4163cd5d039b06bc6a441bb99de05820d7c2c9058e07340dd8d0f19da06ba163c2c71a75) (ReplayFast.packedGroup 6 0xe7a016c31f005a0c5a1f5ce691d0a164c1f28eab07d63afc1f78ed30a923b9c200853d0922150a2c9ce850a4116464b4843e8b1f0a6c76344bf9b9e0bb417a84be8b1b145457c83a28b170cec133800304e902be05788d511a203721ddc23d0776045a2c4c4bd178212ea2c3c7f90942044c34287948b0b35b43938d6e8b0737346ca82d08aff3cb479944b1877612c22becf3f07fa3d021cecf511ea6279c1ce44e39d163a3405b84e287270e4c5da83388ae70d8c08dc11b165d01ce039807906f912c611e84b0808f011c1af43df8af60f7a137ce8b04de3a322b7c56f068515c6344834283fb07f459e456f826e1a143448b2d167a12141cf4469890a2cda0fec48503f909961328469167628ec595456d958a1e7c3c744839bda084c6f5414f8906053c2b58d62829f053c6bd456b9ada35bc6ad8b7f1ab10e767a8839d1ea512362468b368ad32cec335883d06462fe413545678ff22cca2b2c6350c7604721c8c5cb0a05091e1238224862b2cac3ee831483fb2cf427681fc867f2cec1c88beb067d158e3a08b2e835317bc2f88112834b06a40d28b48836b16b40da434b967a052c242825517420d2a2b0cebf1eb23b4c7a48ee70a7a0c0a2afc3830a55156e6a381bf165635dc6bc84c91ab206322aac36f166914ae138852a8a832cb40a382628a7f08cc29ccee31dca0a6c76383c28a570d941ad43df965a201c0b143db87be0f6c6e08dc31b722e0c6d5443399b214ac09e427b9d163a3417b88b1166905c62288b3b033209ec5e68ab7068205c4420811d08660c221ffc54107fd076e0ed83fe8387076c29f41918322070a0c5c18b1af5120e0a78d7c87ff14e41ff41d18a723ce20e7c1cf090607447394553839e39ba2a7c1cf1cd9152e1228b3904ce1c6438b82ea891b121c59e8a57091a2cb2243c487166d084e2a58b2f0fe2084c594454b96561fb459744798502152a1fbc93f0a9d05ae59987ff02d50d661c1827106b1095e12b8b3285cb1cf42d7840c852b2cf427682e483c7078c59d406d90d60a52033c06d00cd0e7621b83f686f30de459c427788f22cd2129c39d04a609da0dfc3cf037d154641e8a39065d153e2db854d907a2adc475453d9dea14f22a5c113028e1a1439a843f8cc60d0a14ac57b087d0a1e06a811c83f30e9c1d4810e827f2cbc143832680d70a5459d406780d6019c39a81f8816b02d409f8b288a93150429f453b839a075412c84c91ab1016e02d857d165914d677182338a763bcc119429d84520a72293c9ed1ea50a961528e8a89431d243a38112803b007400d84a50a5a2ca21e4c4a10a79075e1e481d688371e445e7878e881f103c59742958cd628ec135428797ba0a5207bc287166d03c620d80f101ee09d2270cdab05ea36d46e544918a721242176cdd105da36ac6da442b9b8214d46e1411b823619b459543f7884210d459e811713ca0fda181c5391e6d08f621589db167908e659c82390605061611e818516690c0e59c830916ca0c0a26cc7fb0f1505363ef85b70709022e045814c8963143400181168913000c19a811687f704bc1cf43f780060472000c84b00010ef651c8500877327a41c6411b82360ef459d427986d211ea06ec36b013e0372072cb35107a28e41b5846501bb037408e402f81ca00bc07341bd9ada35bc0de81c5022d05d63138278808705cc021817482bb04dc345815c80bb017408b4315965619ac51d83368107024c041405b80b62cda0eeccd90279013e59d8833009d06ee095811c82b706ec0ad84e083772cec0ad8f4b080e149c244416b8bca064a0a8c16b16520c546ac81511ac62cb426c8cc51aee35e46b68d6f031a0ebc0dd41d982b60ee40ee8e8507ca08d41f783f707f612c479b8f2903b23bd47738ed31d7e3aac2888e9a89cb056c1dc81dd1d363aac74a84e48a8f05ac6ad8b2d1656351c26481511ac635da249c15b07720774249454582b612c22a1c15b091115061dc83f683af07741dc81d684670ee411943cf82d60f3a167c483059d070e24181c2839f120c0e743e389060f8a0c5c16b03150b560b58150829f05ac0a7405182d6014416a42c982d60144164416f80a205ac241816f1d4906be028816b035d07560b5805103a907360b58051039904f60b5805102790b1e0b58051058e36da1ecc00b07b10f4600583d08597056c165420382b6080a15fc15b057d0ffe0ee83fe8a7f07741fd453d877207620edc3b91df6076a29dc1dd1e4d14e60ee8f28842b17a42f58112830b061410a8b38887f178c363843e8a6f28c451b8b4a8a6b1ebc3d5811c8a67095418b437986f22fa41ba408b81162cba298c36906ad14be568868b0f2514b6675862f19d114ae6568caf062a179c594452996723acc12281608a4f3d647ad82691e823d12292cf510a1a3d4a291c05102d6073412c81d50622356a290ce77166e3a6474d851d85ee39fc72f8e68895f3a5474b82f71cbe0efa256c78d17ba1e2a0a2c7fb0e92051224fc35b08f609fc227442d8a2a2cfc57c8b328777276c2168b3c86a70db41a941d387060c5a005c16b03a60eec6ac82fb0a3a002a1ddc18b00150bee2648d4483bb3c841da8f2282d7342c0ee8d0b1a1a0bec0b58b2e85f7046c59541dd96760ef4686415b85f62cda028c05102b60eec0ee4051965601440ad84d9165215940ee4051966a))) (q (q (ReplayFast.packedGroup 6 0x1454174465d83a23d22080cf511ea6278c0808b4a86df2ccc59787df0e6617945ed87fb0325026e2db87df070609c42af84e905c60d6c05a836f01350bc60fc85d4859f0b3c1f3862f05e110fe39a843e8cb73d642a146599a8e2cac5968d5b0992191a32bc0f709d22cda32ac2810c81194e18383e3063d03d607a80f0875f096429d83af1ad91946132864082b73b9c75d853d1d9e076c29a815a86a3378c2ca420d841a0d421ddcf5107763d4a327cb3500960a62234c469165919366bb85f48497092c6b7464b9d2a17e21a9c27106a519260be81988c8f063412c464581ee13a2321c04d00960cba320ca2917b518e651c895d17b628a231bc53d0a7118d612c8da08c5f0964168409183ee0242316c383166d18ae6cf831e84f73a2c746827b115a2d2a0ddcedb1dba0cec49881ba8c530b442dc46279d2a17e475d42db9d160b6c746461f895e17e2300c83d0b410f9e6b68d6f037a049c30043359a8e0b540a785f70b56156c2fa8da505da378c2ca854f1d060f441ed830707c60fa411a8ec7165605b4272833b066a39fc0de8e69058e120a18fcec71b7212fc6f185950a9e36d46e583e71d06377c74c81910be639a41f68e7f09c90c6e767853481230c7c18d8249012118666ef819085430c7c016805c853f0a7c59a424f849e089214fc2a116c20a7a29cc4010606123e2478542817b3d4405e8f52861f3af47678539061e3b8a21fc689087d110e41e8a390885185630a8b3a8c2f197433e8342882b072420a4615956e117a309c40f0631111608d8b29088a13bc59b430d857a0892057c36d14722adc18682fd0b5e169405746098226173e2e382e48acf20f451c8ab704d5116e17b8e5e888719a44cd4439877e0f021c0c83100010dde487837885332cd41b68298848320ec4cd411b8236179459941e781420e0208dc11b02b1075e75881d682b32ccc57c413f84460ba208dc159165609040ac8b2b027e1abc08d856302d504fe596847f166d046e21c8447088a046c1bb893f0b9e2cda08dc44508860c640ac8b2b165e16dc08d8b3d081e04fc304868b0d5e12340f38b3709de116c368856707291826596847f166d079e23f8b3682372cbc2db8b3f02b22cac2218439088a18240f3813f02360d741fc83a48c2320f414b41b58e9206d2307cac3169518265978ab70cd604fa28dcd590a362cb22c8c6bf0d0a16420dac5c90369146e0d7851a88bb16dc22e45ad927e20f4197440d8b5a171c206460796662be219acedb066a3b7228dc2590a3614ea257ce77166e39ac73f84ae89133b6c76e833b0912099a302cb3b107616ea301c1370a81180638a871b023917fe5df86248143025405083aa8bdb049c08e45dd83da23aa2e7c5cf06b5175e59e85ed022516a62ab838482b30564599457f8f3a1e6c1be44dd8b8a08620f3c40f03ce0fe41af44cb967e132c26e83a2861f0914758422b861e08aa2a2c40f156e0d8a0eec5a903b90fae75085dd07d513362ee84cc82b717740e8815b0a8a15fa29dc5d70b5214ea0b6cea10bba05b22fec5dd02b5139675085dd09c9076675085dd03b1148e2eb85a90a45124e2ee84928bf717742a245438bba150a1e0cea107810fb675083ec846b3a8411a40518b52175c02842c98b52175c16441af8b5206ba0eac5a90bae07520e6c5a9039904f62d4813c84b3175c12c42c78bae16a416343d98bae0f62005c5d7001636446d442018bba0802115c5dd045517e67508ea88bef175c6c745f58bae36322f9cea11d55117649f845c8bdb096c344838889bf2cfc26584df0745056659b8445088610e42238159165a1b0c59787df0e6605aa2f3c35f07f20e8a2b9cb3f07462e0418c4541965a1ffc2bd85408137036404d447d8f3611f2088c11502210e661cc8153081e15ca0d9c1b304c505be2eb8ea10b5239dc0b740bd8776049c28640bb817602f413545e3965a15e438d84d08bc315d423745df85de06421c5c13704c505ce595804b16560454231817280130e2c00445dd8bba2cf47cf8adf1f4117767cf84f91f410f462eb8d8f07a10bb66dd82ec8bb704dc27c89c30689176659f8af8855b032415640b981ee02d41a88383166d026e3b481f5070a026c05c4415822a10522ebcd830ac636122eacb3f09a60c622e9cb3f09e2167a16bce8b05ae3a322cfcb3f0b3e0e922e8c37b1669009601281168b9f0ac415045bd86063d2211bca41046d16ee59d89d7066116e617882ce87872cec11d84d306bd075e1e181d6863b0c745b4831e8b6707dc18545b185d22ca22d5c1dd0b5332b405a8cae8b0736846da85828ac7158c59944c389e2130a2d3c54f1d051696434886b0225168e087809381260c5a2d0cb3b14720cc22cfcba30515167639d873d0225166e07d861e8b33295c4ae8a2887f72cf4209825507f5165e43b887907090d0e3658342843f087c5f7838688a7201c22941bb866a24ac0dd44838322372c6ef41b3805a09d40ae4031860200c41844191890606420b6c48307b636ec0b68dcf07c6378c1f481b3046a153c1f78e830a923a642008eab0ac2150a167c483059d165624181b287c3120c1f04307890605b20b7c48302dd06ee0dd811684cb0c1c1328b3489a31b0c3ff83aa899b3cfc59e81d11e92056c2038f330a863cbc1348f588923133426881a480832cf412a82e70082) (ReplayFast.packedGroup 6 0x1174138851509d1117622e8b2e891f253c483445d96522ccc2f28b2916661fec1f544339bae18620bccadb0ff205e21e4ced5079106960f68199034a04721fbc4011d32150c2f98560829b053459443eb8e6619d21e9cb3b147220f413543d1967a2b6c341821f01921e3a1e5c68905c90eb677386368733172c59e8adb09fa18842818199043e0e3c341884902e902a60ba85ff01510d7e1f78ed30a923b9c29e8f3f167a2cec79682690a710bbe200848e85cb16941c0811284db07e42b9420b87823a2c74680b703bb22cc15d41d984b20a320e0c4070cb50696424883b0719064656d85cb100e05e634584ac81372ccc04d8b3f15f1026e5998b2f01361cca080c9b7136612b204dc1010136121459b417796560f2c1e9815182f22d740bb41438a8e17d204dc1430a2a026c0808b330416054457c84eb074a072c0e48131166d05465998af91a8e0b540a783d10bee36546d183db16562cbc0808b330136050c136851505ca0e642db81510bea367c17683e109c237942ca81cf1ab207740c68bbd166e2cec27582211d62082c1d28f8d05ea36ac59687ff0276195c1028f2f1d8e12347b082550706141c0d28317005a3b74014835f0382397c12c854f05a20bbc0c88e691dde04c41f581d9022a15f433c865106b90e66105848d15f20e6427583a5039607240988b36873313ac57c8b2d0ffe2cec59783a30442103c1bc81a5166d06ce2ad85f4834b2cb412a83830a0e0c5c0d2892b0b9a12f408e80030af206ca172c10116661b0c5968485166d0b3e74b85f884db0404599809b028609b457c820b09d60e6428a83a307aa123451c864112ce18e459784eb05ca0a041938b3684db040404d8b3315f2050c10584eb04da14541d281c9039604c459b426d891a28e459782e504da145432b864112d2259c0d487fb059e064a1ccc6570a290dbe51c876d0646143459b8327891a12143018344859f07745978d951a8e0b540a783d10bee368c1ed8dab1b720bd46e783e10ab617d46cf84e11bca16540e78f2d15f23e3451c820b09d612347b082e504da14541d186570c7219047a082810f7a17847778dd71bbe064416785531cbe39a42c98e850be60f941f68ab709d6351c5958b371cee12142838e7f165a3564179818d034a149414342cf875e2cda136ca390d961b342d28654841712341da839b167628e432086570a29050e5998671165e0404599809b02862cec1b78b29127e1f7c2db84eb059e158c39f873b04160eb4207826d1062167410a85a8859f04045998b2f16521f7c2f286730ffe2cb42428b3682872ca45978af9059e2cfc2758507166d026e59a842d01360ebc59b409b96662be459f810109d62cbc0a18b3b06de1634207842d16562cd42318733165216dc3ef8399064e026c59b4143966a10b40a18b37075f09c42744143965e2adc599842d166a2ca42db87df0e66050c193809b166d0dbe1cd867086670bd46e5432d86da0a8a17fcb2d1ab613240b741c19ada35bc0de81c1065a0ccc17f435f9676118c1b6804b04e209840ef82a285b715e431242cf88ba2e6c1fb42878a4217cc59b8ec7050e13942fc82d705b60b3c257434d84b20ebc6b742879d8e1454249421196760d7c5b8834c82032ccc33881010cee10b42468b3d06de2ccc32b863916762be42e981c9039604c459b41a58b6a24c41bc4131896e13a2080c10107062cda080cb2f16661fec3998b3d08520dbc21686770cae2f6c172810104b625c44b981a90bc2090c6ca8af9166e0ba47778f8d05ea36ac2468b3d0cae18e47978f3f1ec209c41538e5f1d1639dc6a382d5029e0f442fb8da307b636e46e783e107c610cc6eb855b0bea18aa080cb33085a19dc32b848d0c8213ec5978b33167a36541b78677085a08447778af915ee2bcc6d58f3f05d2069413287fb1f1a351c16a814f0bee368c17a87331656123432b8639167604ec7978f61016a2dac05880b30866375c33981f90ab6084c3ec84df0bea367c59b8d4705aa053c1e883db1b72373c1f08de30b2a073c1748eef1656122c13882a7093e397c7458e7702aa045418f8179026204020d2c53105c63ac472f8b371a8e0b540a783d10bee368c1ed8dab1b720bd46e783e107c62cf47c6848d0cae18e47b082a71d1639dc6eb81610bea07742ad416187d208d46d58db905ea373c7978b3b1e7e2cf47638d9f09c237942ca854f1d063a642f98ebf1da60fd42a4831f1bbe3d447a9819113ce10dc73484891cfe3b9c74a853d02c104c609881a484232f6c2468b3d0cae18e459d862d05d22cf459687f9095212340b1868b0c5a1ccc17284290cf215ec59b8287056e2b7c33683170052173425b8795024a11f42858112827711842678371042204ea33dc3a903f212dc01a467992e22cb434582e50a82096a2d9ceb11ea23d4c121836909a610dc21a80030b66022408b42e58b8a0b92143cb3d08920a1a33bcb330cee17945944677965e2ccc3998b2f16521fec33ac7df0ce72f6c0c94671967e2be2337c42908920472106c0f7041919b656f8ad10b3d199e09584e2875f351c1d78b2a85773d447a98243086e10d415d46619472166232fc0050ac914b66618b291a8e2cac66c852d0a7510560aa841482832cfc2e98427039605020b0c4cd0bf20584119436f96662be459b8b3506de2ca459f838304e2)) (q (ReplayFast.packedGroup 6 0x3cbc6a381779ab22cb40c885cb02ee3a3405b82d704de0aa423e812708e21e5413a85da82ef36ac16a814f00160bd41ee8f8d1ac6375c2d58201031a0fa41e882351b4a36e46e783510a9e3a0c74c840d07e215242fd83030a7a3b9c76a8ebb0c96365473f8d9f0a7102762e1858680732ccc04e8515007203dc2748b36813b2cac3278b3504e22cda01cc515007213a459b4039966e00e425b80b1024609c45cb8445006a2cb404d800516760e6c597836f0d86123428a849f070a25040bb8b2d0ff20aa42bc8291075602741b38831035210f20bbcb2f06be07ba01cc44501362cac0028b3b006a0e6c2468515022a0d741fe8b3704e22cec1cd8b2b022a0d8c2698b2d165e0dbc2a2832704de397c1ae8261083a129414d8f611e5e00e477784d31d6239dc59782f51b56351c16a814f1b2a368c6dc8dcf00160f741f183e9046a35646b18b2b127e33142d5818d07a2367c27083eb0a9e3a0c74c840d07e215247778cd90c0e146c6eb8f8d05a218642dc85fb03420dda01cc1ef16760e6c595811506ba0d8c1cd85e302ee00e42618af886ef0c0c75d83c886df1fe4399803286bf103c55385e6864f16d41bb40dd89720374126430d8aa63a0a139c66704dd00ce33f879b006509ae070861a82c72cb43fc86c10af6058a0f4cbc10f2906e6596868b094e0e5427f811c834339dc59b8e6b08de39fc72f82f70c9505ee206835e829b044c217866304d50016222800481f30a3419940f38426022a000c8350001038e399847d0efd024e0dc81a081172ccc39987f9032501b62788092800b001459b40338f2a2f0423640058a2a026c01a84d114722ccc57b8bdb15f22bcc281848d0c820ed44b38969029a18e42428b2d0ff22cbc55b87330b96173c0d4806d05b6044c0c983e10af6084c3ec867f061a10f40ca861b0c4a07b4026894f05fa130c0198485165a12341f0867f04261ccc55b87f9107a022c2da876501c604740f480f901e60014193827306dd00ce2a6849f00720724019817b0e3a0acc2518ac70f2114e6734851189c21862285cceb0aca33a2036c1b500da044a0a6cb29036a0854089814d165d140e59984d1006a026c59785cf08d113fe388871316950b6e59680a105b50536594893f0aae0532234c86b10d211e423444fd974a0c62268c4d10a2a2cd459b827109d105ae3ef816a89f304f40c644e59d321032268cb37165200d42428b2d166617943ff8b2906862cba0adce831d320fb41f7815a81f733ac07d8ce8898713ac1d2415b9cfe10343258ed302b512c65978d9505ea18a2257ce5f08dd12561e2853e89273b54773448f8a22192a237c2d3059e39dc1df41b58bd206d2125c24b1ad911767a884b11ea510fe6ca816e87f7003c00683fa87c301a40328540839f0f840e74307860e073a1f1c3e107c5080618383e2837308040dc43ed8be60fb220ac5f31d8110362f98ebe8317062c2fb414f829e17da1f5cde50b290f466bc85f4879713e459e8ade85e30bc459f434387d62cca187c4c3167d01ce03d8072861b134459642e98752105209dc50902750b964b1843e857b19cc59941898e6a16420bac05b031105261878528806b00d459985f102921234599845d02ea2be42168b37095e0ac6274828508190526597809b167a2ccc22e80350e660522112c25b05c9052656d85ef043e096c1e5411f8ff2125201acb2f1666117459e803512de05d42168a1315ee2f6c5798b37076a026c2e7825b023e05243998adb0bc2172c3fd821f04321e44337899f136a07b40fdc837071a229c45284a2833f1d242e487f9033d0526274827f084d00d65978b33006a1cca062c689043d00d62468b3d1666117424983d1165610b40ba84e5091e2f6c57c8b37018a00d40e585d2818b05d4599845d091a026c59e849302920e142478225165a1ffc59e848d023e0b94062868703f60d0c2bc81ed0ce61db43b78378844b0ac40e581c903f212dc11242b1967a174c24742a78aee11ba149c2a705620ba201acb630cf6105425b8035044b043c18682e88293123459e8b3308ba123c04d849302ea2cac05980b103f2089409281c9082a169417282f1165a19042bd85e10ffe052414981ed0c26224c447824c844b02c45b5844f096e089415e849e891f2cec31c8ab70b4a198c1e943d189ca2ccc22e8af717b62bcc246809b167a2b6c2e587fb043e0f443c886890b4a0b9432085e1146619bc0f684a31092123a27dc639087e1692272cb2f1666173c04d44d999d633a432f84a4895f2cdc59e8b3b0c8a18e2249cb3f15f1103613f8140870b0da423d41f58ff619ca0bacb3302ea17945944175967a05d4599845d165224fc04d81b504b6155c0a68b2e82eb2ccc0ba8733165d05d622e848d166605d43208a3315ee2bcc04d8385018a07d4597438588ba2ccc0ba8b3d01360e045978b29127e05342ab840d022507d6594893f0b6e05340fa855d111e07b44758aaf09fd087e2e584d882eb2ccc22e817510d221ac2ce8b2e82eb026c599845d092605d459740c5967a19f410f80c5068505d6435886902262bdc5798b29127e2cf43ef85b7029a07d430b85970aba21d40f68385155e13fc0ba884913ba0e32249c40d16510e16594893f070a165c2ae85dc83bb3a2c74680b703ba3d6222ec45d166619c20abc15702aa043a22ecb35166e) (ReplayFast.packedGroup 6 0x6fc3268d9f09c20fac2a78e771d0602a41498e8b1d322cbc17a8dab1a8e0b540a78d951b4636e46e78b2b099204f40df864d1b3e13841f5854f00160f741f18e8307ca0fb4777848b090a03ec6eb835d0c323314734853b038a046a054cb2f0ff60d0c5944081967a2b6c4ae87fb073223cc2eb8389071e0204054420b95b621ac2d284a10189058659e8adb0bd608543e487c50bae1a2447c878a81772ccc05d8b2f165217943fd8342817707fc2468b33000a2cac0b08b37090a2cf405d8b350c8a18e20eec5e5068505860028161090a2cda0b0cb2f1656084459981c103fe082c5448f8d16562cf479f80050992351c66c813d037e19346d582d5029e36946dc84bf00160f6c3fd8f2f1ec20bd4399842902c20a6c45a88b90b962b6c229815f043212b432c826f0d12160c0f085a503520fac59b85e1039e02ec1218e771cbe0fa42a78e831d320fb40ee41619b2a2cf47778b330ff61ccc21482f5038207fc1058a891f1a2cac79f80050992351c66c813d037e19346d582d5029e36946dc84bf00160f6c7978b3b1ec2367c27083eb039e2cdc1d782931cee397c7458dd702c20c7a108cb350c9e09c459b41dd9dde36ac6ca82d10bbe39a473f864b082a0fc42a484010a863d647a483030a7a3b9c76a8ebd03ba0f020b0c5b302c1082e0028115090a2cda0eec1dd077d07fe002847f166d07766eb81c483832ccc2ec41a1802e005400c84c682c73a641f640a98d06275c054415b8b720bd4597411b9e7e2cf423783bf082a3b4c1fa840b0a9214f4266830304663d240a48407078207742a14115888a00d2053cb2f00a20bd42dc40a58b6a0e5a002c00516661ccc597409d87be2cb2002cb2d013a2cf452f8b330ff21b0c08a8b3f0a2a029c7978b3b000a0274599811b165a2cf43fc86c30d16058c052878b02b62cdc1d78b2902d62cba0adcb3d165a1b0c52f8f610ff2045459f8f8d1ab2056c59b416396662cb43618163166e0ebc594816b165d058e596809d167a2ccc52f80a71e5e2cec08d8b370342058c12d41a1965a1b0c59e8a5f1ec21fe408a8f8d167e3564076815b967a375c56d8e5f1dde351c16a8d631b56053c0058b2b165e365417a85ab1b460f740c68db904020f4425f8d9f06a213842a786191cd2164c74283e507da056a053c005013a2ccc08d8b2d167a297c3fc80a716662cb43fc862d05c62cdc1d781a0814f2cd40e08639014e195c5948343165d070659686c3167a257459a84fb165d068659480b506862cba08dc62d0235045659e896f022903b65968b3d0d16129c3c580ed0f2505de13f824e82b7397c7348ec7165e0bd46ca8b351e7e2cf46d58e771cfe0a1c7a88f5313ce279421b843509120f9c1f782590a9207141df81a1082a3b4c205853d099a08cc1058148822b2cf45688b2d0d1607fc29784a701db02ac193409d85521454599809d0e662cba04ecb33166e02740768b2e820309c4149836d053d03b659686c3075e05ac59440bb84e2012c149832c813b0aa45998487165a2cd41558b3708ee1b0c04e874909d602ea070c64301d902765998b2d166e11dc3618f610556397c59a82a90ff2121c0028d4716562cbc04e829b0b123bbc73b80e116763cbc108839b1d6205da04ecd951a8e0b546ac8d6319b204f40c683d11b3e397c6d5814f00162cbc17a83dd1b4636e46e783e316662cb459b84770d863d842408473171e0aac7c6800505521fe42438b2b09d6027459d8f2f040a0e6c28b84cb0b3e0e8c75884cf1dde0e0c18b85cd0052375c0b58b29198a0a4c32b813101f639dc7458335022a3d041328101145103862e588b9116a2fcc36187f9107a062423c8469035215ec57b8af3054e189430d80e111e623d42388791023a128c45383b8813b13ac5978b2d08ee1b0c5c78b350ff2121c0c48a3907060c5c2e684bd013a0ed41108a29014e195c1a18b28813b2e3c2758477090e2cd43618383062e00b42838eef165e3b1c72f82f51b5636e46e78d9507a2367c27083eb0a9e3d847c684c3074600a41798dd702d63ac430c8b291cee39a4149865702623a0c7458639006e0f9404e815b068a162c796409d9e8236ac6dc8dcf06a2153c1f48ec707a207046cf8489013a0c7a1aec21506850d3601483168237046c22385b08557001454482a996662cfc57c426189c6049c13740bb8ac6167c14583a51676103c1da883d147202ec11041e786da0d6204ec017077501ce30c80399b3e1382002c34d16660d740028733165d00165968b330ff21b0c15484870b122cbc59982a9036a2cac01c82ab167e001459d8463166a24fc59686c30ff2145410884870fbe09842db834300e6079c2f5857f08ae0df4418809c86bb2ccc59582ab167e001428a821116520984597434d888a00d2155cb3315f100e659682ab167e00e45978b2916661fe42f2834283cf15740f342ab96662be2110c5a50555084659d839b09a608841fc8210864f0e1c06a846b02390aa6222809a838b36ac25841159676081479782f51b5604541ae857d063e36546cf41c19d063a642068ed3046a3d041f7854902b639a430c85831dce096429e8d6d1ade130418181c51e9202f40e0429199b20d32130caf9000a2cec222809b006a2cac01c8463166a2cdc7588eef1cbe0a6c7b085151cee2cec246839b165a1b0c3fc873306de)))) (q (q (q (ReplayFast.packedGroup 6 0x16ac0df43cd8b560f3a09ec13d037d02be1b480ae872729241c941b383662cfa166c2cd16650cce39d8332842b06a410a432986522ce2123c24716790026245800887932be4599419d90d20672000c8b500010e4e3358199107a2adc4cd433996561f7419c417f966e09c40bf423187b608c2183c351060d08c61188306871304f41e742c99b560bd41c441978ff6065a0adc2c902b50b7e675863f19d106b61c98b2a81d32ca416f85d101d1045659681ad026e04521e2ca5502d10efe3f9829e864b144c277422984522ce211cc11706ad08a6192823881a303441144329956e1842144cec70a51091e2758288847b3acc59c83c5065102f639987fb0851010e7a88f5313ea08f46b68d6f048e010c05e8b2b0e36132459642cf859e39dc1df4251890a05fa0fecb3d04a207f21e0cf2d1e6600d42fe43bd8af21c12182cb2b00d20194524855906090eee76d89271db90ee673b8b3700220fa422d854e82ff2cdc1c1817e876f154459a4291965a35641888330846308fc1a841f3822e11ea0d9c42503e503d607a82d082f73acc73b855300223a0c11a85211e5a2ce4759824502f5063659d86050b762ce441c823080c32cfc1d883b680230f9473b8e82801b2cbc66c813d0366018432c8b330a5a351c59583b9198a0a440c68d59166e0abc59b8cd9027a06cc0068039002212dc66c813d036601842968b370a2a13a21dcc7ff032d0eae6ca823e874306d40f0439987960b12009c5ab03190036006801300710b363fc8189059905461e683d702a10e5e59d883913ae039a01cc433084a00e2198cd630c99059e6eb835081cf0cc459d406180c2375c30c402f806a059a004c50f00110096073802f00490e3e59987fb0579026e59e848501350e266dc8dce86830a0c1a040438b0a010a1c3c05b01ee09541c1848505810e061e5866e81a3042431880d0845b08b459f41e583ca2cfa1bfc5e108bd0df657c8b3e86ef2cfc27683a486bf155c2d68b34868303dc138835e86630cc45e6834086e719ac37442e58d960b921b3cb4b155a1142048c383012108c62af8b3482ef08c40bb436387060d6a1afc63916690d761de8b3a86b32ce426980fc85572ce404482aa867319ac182433785ea16e2116c4eb045902ae3c980ab0f150cd657c8b32857316d41bf419d92e20ae2061cb2d033a2d8c061404389aa17b40214039965e365401c43338d0a1fe423e81e8821f2adc3cf892913de04e2041c083021d0cb679f89a71e810a1e75d8ed507ea152420082870a850ca61228ee2864f2cfc27e828a863f04dc099878a860b2cac21d8336860313dc2d140f58b5603d2179c5230a762caa171c07900ee142a10ac1130af610f20c5c18b1ada053c16a8d471a8a2df46b74187965a2cac0d5872a809b2ca4026818681bb0db406e40af815e2ce20eac1d50429031e0638b2a8147028c59542cd86ba2cca0fac0b503e9032655b844281830304064416b82d62cca163c4c3167d0ae645a8380856f123453041e983d21e4a157c285093906d645c81b4849322e42e7424780320054021401f803e006c0214053967a06dc14a403b965a0ae415b82490822066a011c053004600ea0eec3cb055d03d628d824681e30e8422a40ef81e203d40778274810f2ce41b480870601065e0ee8b32822b04545bd8196855b01f413b42ab86520c12154c03516650a7e251873304b90a1e7ac8f49060614f4132c2451dcd09662078aa50ae5091e6ac8b2d165635141888646844f089c1234215842a1862127c7fb0959084605682ad023905a610888a502d108fe6cf8dbb097d08964a0855484330e0c016c2550059085e3008b3a842b16ac1e78d630c9a36841638333165d06f615f81bc840706ec1d640dd92820da406e415182a22caa0dec203045600d404941b7876a0e6c1e9411786e6147a021cd6d1ade06f45958311165a06dc08b40258882010c012416582ca2cea108c4a3114e05a20f0c1e10449011e0238362822b06b408a405980b2043a105c36d089e0d620ffc23507dd032606481e908d507ee3ee866b0671002610b80088147028c59a41c58ab209da000c96100010706675863d19d106c611f8b3482cb2adc0b2418f929e08a2063cb2f0cca0ce4063815282cb2cec524856882c3188c5e3861c822f06c408b414d822e077c02b82cc82530784304411b8e661fec0c94115826e1bc40b2410185f61932020cb3d09d6010207cc5271ea103464e989d50c9100262738008818b2adc0a640bb8ff6063a04dcb3d09d60fea040cb3d0252107c1a240619b2a367c07c8b2e806b145457c8b3e800b00d40028514806b2ccc2ec4005891a2ccc59580050176018401a809b116a22e459b848501022cf445c88b50415020659a846302022cec5948161010102a656d80c4813704542428b36806b2cac05d848d03fe09945998641000a2cdc2428b3d12ba2cec2318b3500c200d445c897102be2bcc57b897303c22fcc597873315b61fec2e584290352087c2f0825d089204744cf89b503f501865998061165e1fec32b820d165202d41a14061800a2cdc2428b3d038207fc04d80bb04ca01847b0848d16662cac544864112ba2cec23184611cbe36ac6a382d5029e2cbc17a8d951b4636e46e78b35076a121459e895d1676137c797897301a23e347638b2b099233643fd81a9027a) (ReplayFast.packedGroup 6 0x4c04a862f061a099c13783e10b72058c30f843907de0f9417b8ed304663b9c29e81db03a213342fe851703ae3cd204ccb391d1a02dc1398099040e05c2028c61f0c96014400e8272818f3e3459c82890466074406384cc80a301446eb85b881af2ca459b827109d1031e28b83c0810f0664064402380062ca459e8b37055e021c0e58022810f000c59b8b29010e2ce41c2802b007d021e0018b371652021c015803e810f016c001808d16522cdc04381f308f6172c59a8a3915e62bdc59a883d156e016c0468b3d166e12142b184eb04a20e0c04d8255070e12dc1b5802902d20c8408a891111fa0bf204bc281044102561e983ab02cd023659b8b3d09d609441c1809b04aa0d3425b4087967a2cdc242805b02fd020e5798af702d101867a88f5301f214944f984f2809b13e40d78d4719d61f74306838e807f026c0984023882607f421240039652000c59a8b3704e213a2003c44f0105000e0308b3d166e2ca4274834114aa0a1413f8271070619140018a39000e008c032806900fa0ce413b83b715e62be41bd859f0282127c1e581550752044439987fb02d2136a011c061167a000c5948b3709d219140038341149e295437d8a39107a09c410881750b020b7401182b10669008e4ae8a39017a1ccc3fd866d072619bc026810f01ae07cc15987d90075001e59b8341149e295437d848d147220f41388211156e257459481650c2a085c03b80db16562754043807d076e2bcc57c81f3056613cc0f280b10fb21e943fb8023007e001a043ca39107a08440ba858105ba071c0268187076e24f415984f30fb21e943fb800680bb15d40f0400985e202c41c2400380c2076459b8a3916522ce40048003012e02341458b2b070a0abc1b480b1009e134c0fc817701fa04c40ab81210221013e037807104de2cf46eb8cc5079a025c51c808d0516351c0df83d3012a33ac66c81cd00ba0bb41a88e771ade15e46ad81d5061a0bcc1ed81cf0772058c79f8f2d1d6601bc038826f1cee33640ea830d09ca3bbc7b0826915f23e34143861f1b2a056a004cb3900c22cf459b895d14722ca40278b2916722cdc1c280b1055e00241788af8809f2cac35b83850166056404380db061e103c027403b8e6607d2004caf900c22cf459c8b3716520abc1c280b10546257451c805b09d20e0c09884f100120c3c1a08155025a031c24686fb08a2066c0938491082200ec16c82c28547257451c80db05e22be2043cb390baa134c17883c7010d076659484ef166d01d672f85a71b2a3acc59c801303b21054734841d1cfe01d4143815b0c960b5c28540db817a1ccc3fd82a2809f2cac18a80db0cd6013c03e859c85171f7435b83728423026419540db96561f74524866b067a0cfc06d821081d71434218406180c20e6c57c82c681c716bc075890b01c508b615983b681d716bc45c837880c32ca457c8a3909d60d94163822d0516031c1da844d0c821bec0308327042e11640758af7091a016c59b817f056e07cc0d883b714c601f416e804c80c32be41638b39076601845948469166d0e0613e81f30a0e06c428c835c864f0b1c2cf822d064e0ed459d840f0c72269c10b425184a22cda1b2c387166d0d0e32083c506d502ae055811c8613076420a42cf82aa0e14058813085472cec22883970702031a141cf3f167a09bc1ce83f684bf0b3c75d423b9ac610320efcadb0891041679f8b3d04be090c1d6403f80b61bac0d5803e80ef01c403b845081e31fec2f2834280bb0f3c17d863480930a0c28980f0808f0414307403196762ce4269846304760d94184803104e2011c0ef805d00920a8a235c64b07d5031659d883d018911a6227838484db2cfc269826c806308ec269803088c30c34222441d9cd210a20f8c41d03e10e9e31a81d8867b025c046833c83c309240f04177874e05da22fc4b709d1116e57c8b3e88af13ac1cd83a284832adc4ae866b14761dfc3ce824088530f8c214428796723acc1434455879e1442223c27b0c4d0c2659c823b09a60c22101c2bb04051116272851d07d904e609c8b4a88870a6c7638ece80eb397c169846f07da0a1a02bc1a700ae01d2220caf9167e13ac2c6443d9cd20f7a21dc11302be15c221ace6b05a50cae046832a87231fec1c8441b85a218bc00e824a822b1e4420d81150f1d10ce7a889f31ea50bde7638148805b13ac016426f84de2cd417b8b36885f138c59b439987a20f9a18cc57306320e8c2b18398852306fc1488d4687b335641ec442987da0f4673b8e7e837f06fc32683d10ad6004a1a7c34f036510761388b36882b2cbc24182f4818f103c552828a815b031c0568241823a0664120440d8c9a0bec09e44078c5e0bec1684091834e068c04843fd949212aa1fdc4eb0a650ce65958a49067107ee0fd8b2a87f30d441dc41398272247448c811c8787004c31743398ab20ce202ec3c3008e017209ec13d0c9a0f442b584f887b30e246b183d10522351c27c406b96762cac18a806b0ab20a02118c3d904610c1e17983d307b60b24183437f90d60dfa1aec35d16690fb674d840c87d73a6c20a43e79d360fb21f2ce99082900462a9801087c7154c74243e18a9e00421efc54f1d09062e0c58da287af062c6d2400b8316002a0a7c14f1b450f4e0a78da485e7053c005428d85e60a32168c2f305a10f3e1798da0837f)) (q (ReplayFast.packedGroup 6 0xe0c18b809b166a28e441e804515f22cfc28a4045807e127c32280b100520da41d283b50701006e59c819716520da424f851480332be459f8017167a13ac59b8255090a1fec399839b00ba0d2c0408409026e0e0c28380ad062e0a842e687950f42006459581a70832143c0cb8b2901de011402b805f1692083c0d08183043900661638029032e00fc5944017817a351c16a82f305ea36ac1ee8b2b09922cdc57c8f8d167e3d847638dd7032e2ca40df83d3060e0b241a8851517b63bbc27480f704e22cd472f80871a8e0b546eb8197198a06fc18383d305920d4459b8b2915f22cfc28a84e904e2397c1f080f71dde2f6c66c80bd1656132476381151cd20f8c1cc801700f615241ff8f2f0a7a006c0444017966e065c5948af9167e145427482711cbe2cac2648dd7198a336408a8e691a8e0b540df83d305920d441f1827f01ee3bbc5ed80bd05ea3e347b08ec7002e12bc2dc801900363cbc02a8b37032e2ca46628cd915f22cfc28a8dd705ea13a41388e5f165613243fd81151cd2005c25785b90032351c16a81bf060e0f4c164835107c20f8c1cc813b17b62bcc57b80bd1b563d8476380c71ab6295c34580d3167e1454274827f15e62bdc26984690752137c18c858d1b2a139c16882df01f604d425140d39d6210a476980d3167e13a41388e5f166a09fc07b8b2b07063bbc7c6815502ae11a4758811101ad034e77781a101a6012c1de81ba81a73b9c29e83031a8e036c00e81cd1b2a101a063c2f50b7236ac0098d950c5d015659c8eb3048a134c1b484690a2e08a4155815500aa131a043cb3b1e5a09a41a086610202356c73b8f3f002618d42888653010e05ea044c40b021e3b4a03dcec707e60fbc76982451d62107202ac12b0505006e59a86611ab601ea00ccdab1a8e084c01d8d9508f60b440698ce8802f2cdc0cb8b2915f22cfc28a84e904e2397c59584c91bae04547348d4705aa06fc1e982c906a20f8c59a80f71dde2f6c05e8f8d1ec23b1c0878ed3081614f406380171e5e0d0433081011ab639dc2668233010e3b1c0a480fd0871005e59b819716522be459f851509d209c472f827f07063bbc6eb8d4705aa06fc1e982c906a22cac7c68f611d8e0f7c0878ed3002e05540ab84691d62044402a40179d8e3bbc7b08af9167e3e346eb8d4705aa065c66281bf07a60b241a88b371652145427482711cbe0f7c0878ed3081614f418180791e6608cc0a48bdb19b202f43fd82f51b562cac26481211ab6295c345801b002e006400a84a5039a365431785b91cee10e200dceef1d8e102c29e8303167e0e0c5958f8d01b6006c0168f3f00aa0bbc7588f510486134c1b481f7011215e4185870503560542090cb3f09d209c472f8eef1f1a3b1c03c8f33046605240908b2b0992351c00b8019094a10fa090cec71dde2cfc7c680791e6608cc0a484e904e2397c59584c91a8e036c00e8d9502dd021e4ae805b010e09ba08acd47037e14446ca8d9e82230954275839b069a0b1a087c3d107d5036e59f83831f1a0e741778f3f090a0954275839b058e09d418b8417005204bc098407b9b5612bc03d80da82030e0c12a84eb138226f418b85cd049d03f60098dd705ea36ac2dc8d950c5d036e139848e81af3d843308f2f1cee02da025c28f0776012a05bcf3f1d8e39a42228e7f1da60fcc2a480550c96005402d8202815b2cfc28484cf08ad0106020814c814f2cd40b28b38813303e42198b4a811b06a41c740798a2a17f202acf3f1d8e3aec2058ecf0a7a0c0c26682ef04663d447a98ee313ce10dc244404b89fe152a012cb291656012c1b6846300f201540ab802480f700740534007855e05dc1748425000d01e60258463045e0a6202cc255090a0b04036805880df0a7c135862480bb2cf41cd82e6804b2cac594836d0096118c0b9844f0049016e037807104dd014603c807b04dd005600a8017085d013e59f8af8809b2cac3358ab7092e158c056402b820206fa011ce5f095e0b4c1f54003966e000c5948023039607240984023966e2ca40118b2b0d6e0c5403e8a3b0fba19ac24b800300b600ec1c28b39156e013441e802b167a023424281b704920a0403583fd08420b9a026cb2916561f7401d8353166900ae4ae80bd0725008e0018b29166e008c0e581c90261008e59b8b2909de3bbc3fd8023017a035c72f8b35198a0f341798dab05ea0f7459b84c90006158c5948f611cee017459c8eb3070a375c01d8cd904021f746a3800d037e39a404a83e31cfe10a41f083e70056114c0ef8d5b04de01340288d950c5e3aec2dc8ed504ca10e41fa853d047a076c11981d115f23e342668517078100ae0018b29166e017459c838500761f7400683cd05ea351c0df809501ae397c73483e305e636ac1ee8dd704020f8459a80231cee39fc1f38eb3085200ac1b48f611dde02f451c895d00b63b1c27482cf048a02640988ed306820fc432580371dce123437d819b0a7a068c0d3842303b6031c1ac81710966141c027405d8ff6008c05e80d7166a0b940018563016e2bdc02e824915b6172c0f081df034a1694337810f04ba01f44538799045902de0118af91f1a035c59a883d1cee3d8459b8b291dde02f451c8e5f079a0bcc6d582f507ba257426480031d8e13a432283411bae084437d82010726066430a8d5b028636546a3800d0192) (ReplayFast.packedGroup 6 0x5843d2818e80832cdc017805900a6010459a8639000e0164027804d004a375c66284c9005e39dc59c8eef055e3d842168af315f2000c1c28f8d016209b47598e5f079a0bcc52b8d5b1ac619341e983db0402336457b8b351472257402a81af0c6a0bb41a883e1046a3cb405a82690e662b6c3fd85cb007602ec3ee894f1a8e128c3cb868313823cfc03a4041966e2ce4216855e804b00bc4ae80070e662b6c1728045156e092457b87fb0b9609743cf8799008203dc2d28b35166e079c05880b50076084c3ee87e10ec600940f1866f0722253c29b829c80831ccc00385cb005e1fec12e805915ee0b94027800100a62cdc0d48515000601040ca805f06da09c41aa405f80a6257459a8a39107a2bcc59a879f0f320acc1a140459672017c59b80f70ff6013c28a8007009e000c022405f809e2ce428a8059005e014c00385cb0ff62bdc027800300820e1459b405392ba28c45278640808302d401d87e100dd00be027851515f2001c027805f167a2cdc2428053166a01040268249005e0abc030842509da167c03d804d009e2cf40208b37055e0184212844d06ed00be43585a50502198c017407b800e014c59a805f009e013459b8041070a015c1578061084a20f451c8b3d090a2adc03d811708ca01ac1da829505c2112c06e407b88f62cda035c27d0a0101060278515008213a459b4041966e013c28a8041016200fa020c00700a6017c59b8b3d00f62cd407b883d1472045c1b4834906d6015c04184650b961fec3998b35107a28e455b804f03d21e4403580410a0204740f6896712d2037c14b876d011901ee59b842d08f501ae1cd85db07aa1412029cb3704e210b4274402f907a28e455b8b3d0ace00bc0294067846a0fc2030cb3d076207f202fcb37009e2ce41b4842d08f602c401f405d9a8e06fa026c04f0a2a017c02e8b37000e2bdc0268b3504e213a2004c009070901364ae8b2b14761adc3ee866b092e013457c8ab703f605940ce830507260ff42ce890f0b6a040c4ea877f019e0acc1948279001302cc004405f809e145459b8b3906d211ec59587dd00750176027851500be017459b8b3d090a001c59587dd147619ac35b8497156e1ccc0fa8b3d009e11ec1b68b35036e0c1441e80e3050201ac4cd842105cd017e59c804f0a2a017659b8b2b0fba1ccc0fa838480b32cdc192804e80af243c2da81f3065101161b4849906b602d40ca40418cd20304191400381e2000a017c421133500ae00583db1b2a062a003c0070791006e07c843302fa018200bc20b025e052a003cb37002e001c2778b3f0a26001a00ccd950611005e0cb8b28800f006c00c8af9166e001c00b801b14ae2cfc35b87dd0e66019c045803b0a2a079c05c8b35046e25c4046401b9652065a00bc01700322ca40cb4019800e1f7459b8af9167e1ccc1c1803b03ce2cd400c8b3b0cd60e3c28a85ef0be214c414085671671006659f8b3d04aa13ac1c183170a2a00fc014859e802f001c59b8af9002e00643ee8b3f0e660e3c28a80b507060ebc1588531014d00665948196802f001c3ee8b3715f22cfc3998383002e00ec0f38b351482006459c801b1e5e19ac4ae8ab7107a266c4ec8515005e191423282410b6a0e4a00dc007002e2be459f8b370fba00ec0f38b350706290400c8b3902ca3ac46eb8d5b001636ac17a83dd1cbe080477783cd1ac6019c3998f8d1ec2006c003801715f22cfc59b87dd0076079c59a83831482006459c80670e662bcc28a802f0c8a02344b88831065e0d0c36c8152803735145798515005e19140cb8cc500560f4c164835107c208d43fd808d071e25c441886410686040473b825d0b4e182c05b8cd919d6115200cc5310a29005e0cb8b28800f006c59c801716562cdc57c8b3f008200643618383055e001c59d804501ee09c413f8b350cc22cf404d8056808b0da41ad851480332cdc00b804115f22cfc2788b2b008a2cf4189809b04aa0ec400c405784aa0c02022cb3700822be459f801b16722cac022815507060da424f851480ab070402a4045808a2cec73b82691e5a351c16a82f302860f4c1ed8d5b166e005c6eb8af9167e006c59c82451d6613c459584c91f1a3d8476380130c6a0bb41a881cf077208d41f78eef0122152402b8f3f080206f47ac8f49060614f47738ed308c23654184405784aa04cc0e981eb0185015659d8ceb19d20b8c16f863b06cd01160208017166e2be459f801b1672001c59540419652065a00dcaf9167e005c59b838300822be459f8b3700362cd4138804509d21452022cb29032d010659e8313013609541d8806d096e016200dcbdb15f22cfc28a8dd7166e0e0c77780171a8e0b541798b2b09923e347b08ec700360ac427483af0c8a2cec79683411cbe19844ae8269156e28e441e8d5b0286085c13e818d1cee0f4c1968041016a08e41c281b106ba004c758851904ce10ac31a816d054a0c72020cb3715f22cfc28a801b075e005c1588b3b0c8a20f451c8ab712ba09f42748341042e26944d089d50ace293c57b87330ff60e3c3ec876305661e5c0d885bf06b9006e594819680330e0c15785a2802f2cdc57c8b3f002e026c1c1801b15f22cfc00b8b3d09d62cdc10c838304aa121404d8197165200640f3820b04e21134113804080332be459b8017167a00640cb8b2916762adc59f825509d6))) (q (q (ReplayFast.packedGroup 6 0xfe303803e8093181c02440db8c0e09b206bc6070365034e30385168183181c16340b78c0e0bc2057c6070561028e303859e8143181c213409f8c0e0e8a04dc93f01d10006000808681272be459940099a8e0024595400180022cca029c07116660004029408d8146147404f4089965a15e40508466803b023400e407980ce124c2a4853d080216f401f80a7007601de04982a8803b135c763801c80e32cd459b82a9075d016e0b482b4808301040354057876a25941634053965a062405740159e5e00440ff801480832ce42da890f052d007602880710081006e00d80770a490026241801d090603040448008802b152400a40419d8e3ac459c8361008201e40dd40159e5e2cec003801480a33ac420e84d71d622ce41b0804100a6099a00fcb3700b60144130826f08fa015a001c09b0006007c25a84d881130b8c12540599ab213e407a82e30111010e20e83610a7a16f4202803f012600ec05380590086131429a862f016d033e76382450635032619b804c808f124c2218046816f16e405b40c7965a3b6c76e828f07760bac498892b14a606e2005c18b001503161eb800a818701541eb40a981520f5a060c3a7082901d65968a5700e9013e29e865d009d027617c8eb2809b10d412f4045813a163c022401589ae0d8429e80490b7a14d40268ecf007e189c049801500760aec053404996763cbc02440bf8e6e137205ec413058d0126024804d007e024c01d80a700b2081479f84c4817709c41b140b7886a097c76740ab8c4e02dc04080aa809f076c02740b9848a027205bc24500cd02b66ca823e8157152420080aa809f101402740ab807e14f404985bd014e00ea02ac3cd00aa017a054c3d9071208ea02ccf5b00b1029e7ac8058807f3d8401f404587ce0112051c16307dd027e1f383ee813b0f9c1f8400380060bb204dc63505d9022620d808880431284010401780d2005a048c94f013102265968d5b01110236763824506c1022626483c2810f2ccc5948b2f0fbe1ccc0438b330bca2ca2043c7fb17b6064a041cb3d165a295c076406b813e01aa040c2450925007600e800880f7044c250868503d101e676780150c4d01de2e0821a80eb051c04e40619ab20184596404b965a099c025818080df12ec05540619656351418883c280bf0f34148404f9ec2013a02ac055037d01667b082be80af07a4238841f0bb5015617d833080a73b3c02d8626809f00fc7ac8093057e00ea026c405009a081479f40499e660122026c303080501261818f4a808f3b5477440459da60fca020ced31dd1002e00583da807f3e34165403b9f1a08aa01ac117085a0d5a017c0571671009608383be804703ac59d402184b610ea00cc021069d005e03283388013000c146400788c22cda001c1bf079d00060008b3f15f1000628a8af90006000459d82b1166d000e00180011e5e2cec0038dab05ea1ccc00484c9002e06446ad8b37009200bc05a81f51bae0f343ee8d951a8e050c009814f047e367c118862f00320d442dc80111cd60f8c1cc85151ec22cdc05e87fb0e66077c1378adb043e2be47c680a915ee172c124829b1dde13a41d780f7166a397c2578023033a07841f8815f0bc2152433781ed1cee212441b8439006a1ccc12e89af004a0e3201acebd1daa0412017c0070006005c59b87330b961fec12e81df15b602a412481e7166a06740f085a502be06a42f085150cde07b41c281f3106e0af43b28767052d00965798168802f005c0588b37007e00d200bc515167a13ac00b8b3500022cec1cd80070b961fec39980030492083459b825502960e140f98137063e07a447e88ef12022b640ee879b03de0dd412687650ed220c40af808d0ade2bcc4fd8169093609da00bc00116762cf41cd84eb04a6005c59b4009800e172c3fd87330006000459d8b2b0fba1adc28a803b15f2009459a8a4100122cf41cd802f166e0e142428645048e115c0f9831f081e028c47e81ee805f2cac332879b035a02fc3ca4009966a29042e587fb0e66092457b80a904ba07842d28af30011009659587dd007614541a98b36801305a40e24003966e0094264800315f23e342168b391d663bbc0008f2f1676001c157804900120e147b085630162375c01d8cd904da07e43ee87df0f72064405e83891b5600c46a3805d001a33140ef8d5b05ea172c72f84f9060e02540088e6904ba107411a87a11b2a18bc2dc84af1d763b5413283f50a7a070c18180791e6608cc11e82ff19d633a426c863b02320412012c42d16722cac3ee803b070a2cda001c001085a2cec59e8af90a2e2ce2000c003000200bc00382e5036a009400087df0e6607d40f38b36804b2cd451c85a506be0e82001cb39085a0da459b847b00021f7c01d4001966e000407b842d09d1000659b842d00022cd413884e880030134017800700b2013c216800315ee2bcc5ed8b3700822be40298025000202d41588044800300bc02c8af715e62f6c216800700a6015c000842d03e100060f9883d1472000455b895d08ca0dac0cc80c9133604740728663114a0a5c0d487610eda1da40c987f7008e04e2026c02f000e0164027842d00062bdc5798bdb009a2cdc157804115f2014c0128385016202d41368045166a14ac11180ba808b09240008ab712ba28e441e85a100ee03144ea85e106fe07b42e084f30572) (ReplayFast.packedGroup 6 0xaa201ec36f04de00f475880d3055100f6000805f00223d0459e8eef166e021c1548021075e030413f82851cbe00e4003400d801a01c2010c087055213a2006c37d166e00f4154800300222cf41c1802d1dde09544b4896703520ed46eb84eb1e820cec09380870cae015c04f84e9075e2cbc6ca80dd04fe0a1472f8001049204a40508b2d042a057c502807d0ab20a9c16487ff06de098c02e800d0a4a0d441378e77026e057403b824707aa001479682f9004100f60088b3d000620f451c808705522bdc57986570c82123459b8383005a13a41d7827f050a00ec232836b01fe00c422f844f08d202140478563084a00945978911156e016c3fd85cb049a23f43c84031967a003c1d980308077021c274828507062cf4001822503e6127c05880df006302f401b8246804b13ac12a83830641004e59d8f2f002500867588006802300445968001165d001e26b8627000e01e200ac0af166d0046008845b16650046597804316661fe43618dd70ac600ec72f8b35006239dc59b868b14ae000c0438001003600fc57984a904023bbc59d8f2f05522bdc026825b002202d41c28eb1015e0e0c0258645046e351c006805d1b2a037416a809500ee10740338549004206747638049002a009479f85cd07f500960858109021a0092010c031009a096c52b803b166a021c59b82a90c8a08dc6a382d50086017404a800d00220e0c072800116662bdc3fc86c30952000c579804b007e2cec05780b5070a3ac47778dd71cbe006c10085631cee1a2c0898021024a04c4014805102f207a419988ff0ed21dac06c40118076397c73b804316661fe42b182571a8e0b5402e80950b4e375c00d82010772295c3458001007a1b0c04580cd001a00c4026825b15ee0aa401f8f2f16763bbc2548003166a2bcc59b808709d202bc1c1804b04fe00440ce8ec7011a15240248eb109a611a406983a901060f2c0744011966e0aa404384e904fe00040218b3315ee1fe452b86c30952000c01d8af300960e0c01f8b3b015e158c12b8d4705aa017404a800d011601347778dd71cbe006c10080311cee044c01081250ec612dc234801100523ac402840499d8e135c777841d002a007479f853d07f601242e685350ada111c76740519d8e0fec79f8014809b00040324043965e00fc59d8b330d8600043fc84a900d2000c01d8af30e6600c459b868b14ae021c1548af70cda02bc051864500de0b1427580d501c6096c4fd82ac807f00ec59a803114ae25740c48b330d86088201ec6c30ff20e5201dcb37010e09c415484e8806300c47638e77166e1a2c52b8b330d861fe459987491bae3bbc0918003010e17142f782a915ee2bcc1c784e9075e0d041428b351cbe2cec79781f9015e05143ca8b2f01ba002c1e58ac50cda032c00082c9007e02fc100809f04f60034063816707d2134c26b85a71d620144313808d0a7a070c7678535009100c659b8a57010e00c45998341055213a2018cb3b166e021c599819f0a2a02ba015c09b01c1006e0008d590055004e102803a801333640008d591a8e004c6eb8b2d05ea0022001c0031656021c59c82a9166e0e1459980b50d6e00fc59740118ff201ea001c003165a0004597400380c201c40188a3901562ccc04386c305522cbc00080750ac6020405880b3016a1ffc57b8af3166e010c0018f3f1e82104c4ae8a570412114c11080890682096421285c7027e03ac27a8621030a18cc06880e68007021c05582a9165e01d40408b39166602d42b186c30ffe064c0218d95166e095c0068dd71a8e05ac6628cd900023564054801300060d441ec80c5039e00443ec8af315ee02c477780611e5a01c40188a3906d23acc05d81310cae397c0e4803d006e166421e841d1b56091c17a85cb00b2123416d85b9009a024400d4043966e02ac03a8b391666020405a8b2f0ac6021c3ff8257001a375c6a386c302d6331466c80011ab202a4009800306a20f6406281cf002202c477782a900c23cb4038803114720da47598ec7048a02ec098865703fe397c0e485990a9236ac6ca8f4105ea010a040c2a91672021c1b4847b166d01d61548b39010e0da403a80ab0552021c05880b30102021c59982a90d8601c401886610c8a2cda040c0bd167901d623d8b3680c30aa459c806101a62cf2030c03100e22ccc59b808700c22cb4361866105521912030c001165d00c601882a8809b3acc59c804d086a020405c853d00e900c65978e77166e02ac59c8b3b09a63cbc6eb8b33010e0da47598001165a3564777847b0d8602c405980b503f202dc06d8cd9013e00c42b187fb007e0e241ec80a90796397c236800d0756059c18384750022001c18684d704de02e43138549010214f402480cf03222cf47a0820500c102ae1be8b3280eb070c01d4069965a1b0c08f406580d2019403a406187da181c055401f803e01c2001c13d000500be017807080b301640304023804601c2075c45100e102360468b368033037c303801881d316341be40e5816a08e2071c16900e1005e00b807081bf113404340a787160e7a03bc23f04620fe201fcb330fba046a01dc5bd080200fc053803b00ed002e6ca8b2f0002356400540dd9b2a2cbc0008d59031501c603880868077181c01d409381262cfa03cc60700f1010e3038042802b181c00a40bd8c0e02f2027c607009d)) (q (ReplayFast.packedGroup 4 0x2bdc003803b03e624fc49b80e519b20a4c0fa80df198a095c1ec8e8b0fb2027c0048d47000a026426b8059007e11ac02280c90b72011c21c8495009d001e59b802d16660084142827f010e2cd4154864515ee375c72f800b04022cbc06e82c906a20f8439980011ab2000c55b8af31cee004459e84eb070620f451c8f411dde00341db846506d6038c011848d08e6120414986411d160ed402b809f00aa00e4003802d00022cb40438b370c8a28e4599864112ce0b340088b3d09d60ed404f805703121fe43618383000620f40078123016200a4013849f012e0fec0128371002e01fc03e803d00c603cc01588f70b35001e0988037068a0f542258f2d04ce001c5978ab71ea611744c080a4800f001c758803f0a6200143ee81f4804700b40018087166a2cdc154864508ca0edc5998021050a09fc0008b2d03121fe43618ab700222cf42758255107a28e4018845f089e11a40918043140a008c1cd806b005e14642834023805a000c55b8b3d09d62cdc1c182550182027c1a3802907aa008c01783fa8087088404b83b500fa029a01fc09d1d6100f61b78052805b144c04384ef166d0036597837d00222cf459b8383005a003459d839b040a00045968dd71ab2006c797833b024e017c06180ad06a2073c73b83b9007a003459d8087002a) (q (ReplayFast.packedGroup 3 0x4003805f000a2cec6eb8d9500e6000c75884d3005a2ccc0088b3d000a2cec1cd8440800739dc72f84d71bae2cbc00380011ab200b406182c906a2169c00d820107c22cb459987330ff6004459e800516760e6c7978f411dde000c20e80450a92004c29e801d008e00cc00f8626800f001459d8b37010e02bc1544005966e0e0c0168b3500222cf412a8003107a28e40438b2f156e001415480210c8a005413f82850032035c2098035070a0ed4020806c800b39dc72f8dd7165e037416483510b4e002c10083e11666000459687f90e660bd46d5802d00062cd45798d9500222cf42758b3707063d0477780870552) (ReplayFast.packedGroup 0 0x498b37000209c40104001965e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080004004000008000008000000000000000088400000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080004004000008000008000000000000000088400000410000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080004004000008000008000000000000000088400000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 82, 87, 91, 159, 183, 206, 218, 235, 251] 0x800080004004000008000008000000000000000088400000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
