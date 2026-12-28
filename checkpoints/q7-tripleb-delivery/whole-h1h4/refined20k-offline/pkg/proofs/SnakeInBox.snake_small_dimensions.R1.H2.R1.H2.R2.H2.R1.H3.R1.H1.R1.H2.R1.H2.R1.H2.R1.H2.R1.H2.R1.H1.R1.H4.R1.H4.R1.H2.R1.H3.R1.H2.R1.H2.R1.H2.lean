import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c48851)) (.fork (leaf 0xee1d439853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1722dc5a8b3)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x19623c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x15222414809)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11f88e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023f478881)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c63867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb5563234)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a22c448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2b45588d) (leaf 0x141852))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd4da2246)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c457891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722c454889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcd593242)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x20220430841) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a473869)) (.fork (leaf 0x16629c51883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11d80a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2c45788f) (leaf 0x143856))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xdbdb035e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c4578ad) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15a2744688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x120890)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744c821) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb956b236)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a625c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd85a9248)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1d42a835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d454839) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a859)) (.fork (leaf 0x15224444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a472869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11e88c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da394568a5)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144858))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xdedb624c)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b22644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x109145) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc758730c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x102a03) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e460881)) (.fork (leaf 0x1762dc59833) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11b806)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23746a89d)) (.fork (leaf 0x16625449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c45688d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd65a5348)) (leaf 0x1de33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d439835) (leaf 0x129822))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1622b454831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1d239c728e3)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c6589b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63d479873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xcf597242)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2944a835) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc05792f0)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb2362)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 8 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822c4578a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1a233c668cb)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19a2744888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1d22a453889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcb58f240)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3785f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x4f01e)) (.fork (leaf 0x1722d459895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844e821) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbc5712e0)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2644a893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12581a)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762d459893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xd2d9e33a)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1922a444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x14620c11803)) (.fork (leaf 0x16e2cc53837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc3d802fe)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce39471863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2fc5788f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb836e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc31853) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235464859)) (.fork (leaf 0x19626c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x102145) (leaf 0xba1340e80d)) (.fork (leaf 0x16e29c4b837) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc6d8623e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e478881)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb6565234)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12e25449883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba15426845)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b45288d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xd5da4246)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2844e89b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee3cc6b8d3)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e2444788b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d22e454889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xce595242)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14622c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7506a)) (.fork (leaf 0x17a2d452895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c62cc51883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbf57723a)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x134838))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xdc5b1360)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1de39c678c7)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2b44688b) (leaf 0x130830))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de39c678af)) (.fork (leaf 0x1622a453889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844e891) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xba56d236)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a626c49883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc4d83b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235462855)) (.fork (leaf 0xf21dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2f44e895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x720dc1a833)) (.fork (leaf 0x1722d44c839) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c336)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23646b899)) (.fork (leaf 0x15226444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc59837) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a472869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc357f23c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2dc578a7)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdf5b736c)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xee1cc31853) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba354668c5)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0d40e815)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc8589310)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f43a86d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb8569236)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13625c49883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124898)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ea1d439835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e22c456891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c71867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2b45588b) (leaf 0x140850))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x122894)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc59897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc157b2f4)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2744a815) (leaf 0x110619430))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f636c5d89b)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x146685286))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xdd5b3364)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc54831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x104147) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722a452889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x121812)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2022043f861) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x17a2d459835) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239c72869)) (.fork (leaf 0x16629451883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbd5732e4)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc5388f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdb5af24a)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc70881)) (.fork (leaf 0x1762d459833) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x139842))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4561234)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16228448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2ec5983b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e638c59873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x123896)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0x13623445883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12222408809)) (.fork (leaf 0x17e2dc53897) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc4d82302)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2ec568ab)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x10416f) (leaf 0xe05b9370)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23646a899)) (.fork (leaf 0x15626c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x19222424809)) (.fork (leaf 0x17e2dc4b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc658523e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43b859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023f470881)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb5d64234)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5989b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd55a3246)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc48831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1422744d895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be36c6b8d3)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22c454889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x12622c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x72064)) (.fork (leaf 0x1ea2d459835) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1662ac51883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11d88a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xdc5b124a)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1622bc56891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15229c52889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc9d8c240)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x85)) (.fork (leaf 0x1e62ec59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e891) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb9d6c236)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16626c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5583b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd8daa248)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16e2d459893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2544681d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb1d5c2b6)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45a899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1762b45588b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xd1d9c244)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3945a8a5)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xdf5b724c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13a2444688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10c145) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc7d8830e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x104a07) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c470881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb7d68236)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746689d)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2b44682d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124818)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc2a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822c456891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2744d81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc728e3)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x131832))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc4c839) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x122814)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x610a212422843084)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc0d7a2f2)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x110619268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17a2ec4e89b)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xdd5b324a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1be36c678cb)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x101147) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722dc5a899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622a452889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcbd9031e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5b036)) (.fork (leaf 0x1722d459835) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844e821) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbcd722e2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2644a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12589a)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11a804)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2b4558a5) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x123816)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x11e23445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x18620c21803)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc4581300)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x110197) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1622bc568ab)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe05b924c)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da394718c5)) (.fork (leaf 0x1722644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a899)) (.fork (leaf 0x1962ac45883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x103145) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc758723e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e470881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb6d66234)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13625449883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xd5da4346)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x110a1f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc6d8d3)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc54839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d479873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xced96242)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x79072)) (.fork (leaf 0x17a2d44a835) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a473869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbfd782ee)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdcdb224a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc56831) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63746d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722a453889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xcad8e240)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x87)) (.fork (leaf 0x10f1b3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227448821) (leaf 0x126645274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbbd702de)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd9dac248)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762d4598a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224446889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xd259d338)) (leaf 0x1be344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23646b859)) (.fork (leaf 0x19226444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12620c09803)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc357f2fc)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xdfdb824c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc568a9) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394668c5)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2444688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a2540e815)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x120810)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f43683d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc59833) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e899) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb8d6a236)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x16625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde1ac33863)) (.fork (leaf 0x1762cc5589b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142854))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd7da8248)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea35469895)) (.fork (leaf 0xf21d42a835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb0d5a2b2)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x105603262))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xd0d9a244)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0x13224444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2e45b897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11e80c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x202384688a1)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2d4568a5)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x146685508))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12681c)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 9 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c457891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba36c6a8d3)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a839) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d22a452889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x121892)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x20220438861) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x6604c)) (.fork (leaf 0x16a2cc52835) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c629451883) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbdd742e6)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1da3345688d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdbdb024a)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee39c71867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x104159) (leaf 0xb4d62234)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1722d41c835)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e634c59873)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xd45a1246)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b859)) (.fork (leaf 0x19623445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11f80e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e639471863)) (.fork (leaf 0x1422644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec578ab)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ca25dc6ff0e0a29ca25cc7df162a1f8a25bca6713922c9c4e244b59202240c15c44b38fde1fa416244b193fe299a257ca5f09361fbc3d744a1872e122e21e8418890f236c4708a72890b10fc5068a5a890321ac2404483861e0c44159448190de0b1223fc58b1206159a23ec60b15ee181223dc0df01c20aea23ccabf0cd511de404880d057111d652d81ed154e07a2239c8ff14c511c61fb846f860e0c0c159446d861a0c2c159446b85ce0bb415d44699dae3b9a1cac3951a91119e1ca8d4688cb0e546a24463872a350a230c3951a8104a60948c6088bf04a462f445d8252317222cc12918b5115e0948c5886d70dac629445586d63142229c36b189d113e1b58c4c889b0dac625436d86da30d2224c36d186511161b68c3088870db4617441786da30b220ac00b184910461cf8bd488170e7c5e94407873e2f42202c39f179d100e1c58bb287230e445d1440187222e821c9c39317290e961c98b9286df2e141d2836f16ed0ffe1d28b728503294414043fd93fe1d8c4a343fb93fe27021fbc361069d0fce3058ae10c110f8e2c28608878f183c2b985d487771d1c4ac877c87670b64271881509ad0ea606b8a58872b34f40008d3e871f296c12c858f0d15012652f82c900920b421c6c5d515b6174a1bccbab175a01e21b6cc2905b630aa1b5cc470b2231221afcc37154630e21aacc630b5e3192094cc5505e2315a058c51d01622972065cc17182a2a7c5f7400b80163014609400b8752032c1cf8bd7073a2f241ca8bb907222ea4094835f06d60db41bc835500163b947718b388017002c5a3435586aa2d521bcc38d16bd0db61bc8b6c86d70db45be435f86be2e32094c38f1735032e1cf839d07160e441c98beb17da2f645ed8bd5178a2f1c5dd8bb517462e54065836f06d62dd45bb8b7116ca04a45b140cb970a2dfc0658a5887530e7c1ce838b17fe30045f783a717ce2f545e38bb317562a3c5d643a797de2f6454c8bda874b0e945b082d716c50e961b58b64873f2f2c1718bcc873b0e2c1ca8bb687170e741cf838b06de0dac5c38b8917022dd45bb8b7116ca049c5b1439f87262e5a1cec39117490e561ca8393071e2e621cac391174d0e4e5c7800317210e465ce82d9173d0e3e1af838b17150d7e1b6835f16f50db61bc836d16d50de61c6837916b90e361c6838f1dc63b8459b438f80162d121c6c35516a50e2e1af836f16f10d7e1b6835f16d10db61bc836d16b50de61bc838b1dc23b7c59a438b80162d0a1bcc35516a10dbe1af836b16cd0d7e1b6835f16b10db61b6836f1dbe3b74599436f80162d021b6c355169d0dae1af8b5706d60db476d8ed9165d0db60058b3c86d70d545a5435f86be0dac76e8edb16610dae0058b3e86bf2d341aaca551691002e5288b3a8013002456c800a868f002456b800a8683002456a800a85ff0024569800a85f70024566800a800f0024561800a800b0014541800685e30014540800685c7001453f80068007001453e80068003000453d800285b7000453c800285b3000453b800285af000453a8002858b295c5298a6e857729545288a6c8573294c52b8a6a8567294452a8a688563002c5278008855b002c52580088557002c52380088553002c5218008854f002c51f8008854b28d400542a39452002a150ca1500150a7e509800a853b283c005429b9342002a14cc99d00150a5e477800a852323b4005428b91d6002a144c77b000d0a163bc800685071ddc003427f8eea001a138c773000d09be3b8800684db1dbc003426b8eda001a133c76b000d09963b4800684c71cc4001424b8e5e000a123c72b000508fe394800284671c9c00142118e46002a103c7210015081638e800a8407169400341fd8b46001a0fdc5a1000d07862cf800683bf167400341d58b36001a0e8c599000d07062cb8006837f165400341b98b26001a0dbc561000506d62af80028367143c00341b18a1a001a0d6c50b000d06a62848006834f141c00341a58a0a001a0c1c503000d05f6280800682f713fc003417989a6000a0b7c4d1000505b6267800282d7133400141698996000a0b3c4c900050596262800282b713040034157897e001a0aac4bd000d054e25d800682a312e40034143896e001a09fc4b5000d04e62598006826312c4003412b895e001a094c47d0005049e23d8002824b001c23c80048247001c23b80048243001c23a80048237001c23980048223001c2388004821f001c2378004821b000c2368000820f000c2358000820b000c23480008203000c233800081ff000c232800081fb000c231800081f7115c00440f988aa002207bc445001103be221800881d30e4c00440e7871e002205ec38d001102ee153800481730a9400240b785460012048c2a10009023e14f8004811b09bc000408b84da0002044c26b0001021e1338008810b04a4002407d824a001203bc12100090196048800480c3023c002405f811a001202ec08b0009016e044800480b3021c002404f810a0012026c05f0009012602e8004805b016c002402b80b20012014c02d0001009e0158000804b00a40004023804e0002010c0250001007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x144c28685110a521be42d58a5f0b8a144c28685d10c2a184432a85111196235c2ac86870abe0c24287818310ca1d7415c856f14c514a62838a628a1f157c16284b30eae1f94432877f10f217f45398a210dcd0a760c185288467398c732896912d60b120dac76313fe14d20d3ca5904b603720b3c6f90b29020e0418033004a008c0188037036a00d452f800305ae059c01181b5004a00d452f8033006200dc04186c91306298a0b3c50d14b61c9c52f85630c52195c10d871b0aca1e040b38a5f0ac615943c087ad0fd6170452d865704361c6c52e872704661c0438487070432065414e85830966069c38f868e84671c9c52d865704361c6c52f85630c5214442b287810f5a143c2cb86b90b0606a425984d9057220a4119859c82cf299c2ca85110a1e059c2c4858303521bfc26c82b9048e08cc2ce416794b61a4c0b3850714c51c7e4f989fd0af9143e0d3850e8af715ec52d40d794b22a4c06b471d938a2c2c4e546c98cae086c5498a588caf297c2b186f90b56195432b856586a22b241a64083806a297c2868a59004a00b4011802105ae000c0da871d07521c8c52d871b01061b242ca8a670ac91b260118031006e00d452f8033036a158c16b871f0e4a1b222bdc58f0af51c9e0418a588d8b372c6ee45658d8a1592392c5110a8214542838a628e472a4c52c47219c560bec716471f94ce008c0108037005a00d452f8033036a0ea452c8a9305ae020c52d8563001a144438f85010a0e298a361ceb30d851c7e1a8834d15911c760118031006e00d40da8a5f0a3a0d341a88ac88dff297c25987ad0f021b22377c39708311b5e565841e8da31a4c52d46c9860a0d32362c8df069a0d4456445658aca2074413834c8b7b16f475e46c38b7a3aea35fc95712aa29ca265c5a90b16132a35ec4211572106235dc5dd0bd6174235cc56f14c5086e52e821b156e140a35bc74d14c519562e881d50b9d06a60d486548d5b07ec0ef85cc8cab1ab416245a394b6168c32584cc8b9727fc32a41fd8b96296a0f0c1fd03c21732359c5750589156646c88c1069d14d62cc885a836b00cc01a8037004a008c00182d714b2020c06781b50a6a299c52f855b02d229740c9850282d3297c2c986f90b5614442e881d511ce18a42ac81690a0e298a357c42b03161072356ca5f0ab20a0c3d446578a361e042a187ad034a12ca0b4c4d902d20b143ab88628b9318dc2b3454b8856107229ac1b514b2033c01b8035004600c452f8a670066156c012859305ae14d437c85410a22144c2838a628a6b29740c9850289db28242e441b580660094011803714b2020c067803505ae06d452f80030a1a14d42a58a5d0a062adc10d41b594b2020c0678025004606d435688e7006600d452f8031006e008c00182d7001a1be428e84ed0b560e1428685110ba2195c2838a628d5b140c55b821a836b00c401b803514be00cc52e851d07061be400684ed11ce008c16b85ab0a1a14442e886ad0c2a07543088a5d0b561be400180191196236446b855b069e157c0da830910c2288431385c68d5b141c531454b94be239c286862900061be42d585110ba207542ac854b0eae0b1426c850714c515660d485588a6b239c52f8535070a1a1c52e8503156e086a343c8c10b56195c2e8467b8b561c3433cc6110c1119d6308861514e5199e4cd83c88ccb1f9457087e28caf185430888cb11b2235c1a7855f0612171c430887d14e6288438a8999146d19563b1885a8c53297c3d58b190f51189e43e8a728b7b3adc1a08eb88acb296c501856510c2133c2de46238b1e251a2d1ca5b0b32280c2d141b9837206fc2e6461d8b1216622fec6530ca20ae22e5ca010b93163c3444599904a16622e3c6150c1e157c26782c48b8b1b8c58586e88b83297c3f6897d0f5916fe52d881d099a280c267868f03820b1214eca5b0b2e1a2414e89fd14e516f62d284cd0d1e07042ddc1b305891696326864b0571168e344885b0c9a192c3ae82b88b4314542a0459f8b120ae22cec8df10c5166e52e819f0a05156e460855a8b33208c15c450f94be1eb428785108b2f296c3498b090d15165652e8709032608622c9c98314c516063008afb0c0515f63f587ed14e515ee52d8a01132a1a24326864b096a0ae43af89468acb1d7442d456391b223041a8456194ba1c2411045118b9e2bec2e644f989f2296a14fca5f036212cc16282710f5106d653388cb11ae157c2b0875d0eae0ae41628651036a1b8437389c91382149438a884d14e60a7c288456190b6208c15c86510dce178c2f085268abf27c44fd8a728abb1d743ed455b91b20c141a7455984e20b122a5c863164a2172298c73f0e6914a614482c48a4f1f7458c87da8a3b1be4269450f83be12ca286c98314c5142e10d8a5c8a132bc4283ca5f0ade0ae43bf873f0f55141625a83fc8a07085c52e45019056193428a84d689ff296c3238a010d1113f641482b889f7191c53344478682111a27bc57b14c5020e04184f714b513e632384cc89db2094289865309ad13561fe8a6689a7230428d854089a3126c30985d6899f216c1358860899b296c501868889970b6c31f856d0acd132652e822d03260872110c1850441131e4318b1710c113164ff880b10b512f625e872488ff16a423f44c18012287c4c889f9146d12fe53389d113de12da25ec6af0d5a) (ReplayFast.packedGroup 6 0x205605680a90565204e52c825b00a2034a402cc950c2e325a401c00908b5036606c8a5889130b5c3c184ab09110f8e30783e2837f11f40df861305891e8e3d18b82880f101c60647998f323ab23fcc7991d550de61bc8bae8ef31de45df47ad8f5a297a3f8c0b303221dd2177cdad05de36ba3bac2d9060e1dd234fcce50d3e339a3ebcdf110e237ca3e7c9830f6502de52f82c9016e0b2a3e5cd2304b234823e2ccf319ea33946738cd9158233423e0cdad0fe236ba344c68914b51ede1a68a9706ad0b361668a5e8f4b1bcc370476994ca0e6c38bc3ef07911af625987690589148e05782228917275c4e88a72882b21b44348a728817122c533437d86b60df41ab440394ba04ec115821e874f0fd409a83d4873f12543d542598e2e297412c8a58873b1af4533438b8b1e18021b6c13b0bd10dae27b859286bf297c0a181570f5104a616b84888187205440882b880170d7c3d2812906d60e44622836d0816100c005838b073a0e7c6128c27074e030c5ed8c170a462eb2061cbb3178e10545ec8c151776030c52c441597aa2f0c5e98be917f63014607440388062f8c20a80cb17ed102e20a80cb08162fec608800b184d1e961aa8c6e86bf320463f87a506be31c23d2c3911882115422f844986aa31b21c8c4490f4a101c608839108162ff23d2cc23080e3014606440787222fe45fb83a707270dbc5ef439186de100c5f2436f880e1e943db839107261e8c1b747b786f22ec23d2c77917811e8e5bf84ad17011e7e69780071a611e766b480051ad50e1e52c8e1f070e38823cdca631cfa261c73f479994c63aa42168ea68f2f3b1c1a38ec888233b3c0048ed08817100c5f484110ef20e745e2440388161e5c1bc84028f2f1de45e147919ab61d946ae41e383c6296a3bdca5b0b1e1c44348477997761c9c5de4777982a305c2ab855105891dd603680628ee712442a0477194be127446086288edf0b1417182ba8edb125c2eb476b8b0a181a3b4c7450f651d9e39789a708411d3e3f987f905891d362c887270d0a078a1dfce63077e399239cc605037e056c162473394c6248c5888924837f18040df86048e630c0417b82ba83db07b452d472f885a298a20ec41d14cd10b64ee842d14cd1cb60c3818905651cae4ec88f313951ca605783508e4b0f5c1ed8a708e471d8c432471f94ca0f7c09b83ca8e372a440e546ff83e2042c0e6404188f60aec02080c0842f29740cd814b049e085a364ca5f07ae0bd416846b98312018a356c09b14b1028604e80a105651a4e1d183a10565199e1ec83dd14e1195e23582ca8c9f247c531429d90ca0a7442d462d83c607a403e862b83e60aea2e1c9950c01154e2a9855514e5168e4ad895712aa2564162854d0a9e29ca148ce6312ba3992108c211052229ca2c9c1c7151a072a2b4c3cb14c9102620485028a7f13842a045298c5a18ac53944fd905613f20dcca5d0b62194437041698c8a190c0b3c7850571037637c86e08107220443d82c480631aa453940238b322702010c02d0042008c04180310065036e25987ac806f326c658403599ca07dc673403381b62962018c083006600d452f8031005a00dc00180250042008c16b80dd14ce164c0b3851102d215d4531416982d2297c53381670ab6297c2c981b914b5141e52e85ab0dd105a652f8a670b26156c0b3851108e62974294816902ca141c53145298a82144c2838a6289f329941cb83ed0b290a7e3b189950a4d097e532839703c30fbc2ca41df90ca2ba443141b99412297c47386290ec606e442e84f3058a1d1c53141b983520a7c29f40dd85ae097c52d8023004a00dc019803514be14a401680210106296406e871b09f213d4286856905721d7412f8a5b0a52160c5018023004a00dc019803514be00b4010808314b2037438d84f90a1a0784307801b037219b42d3857514c506e616b825f14b614a42c18a030046009401b8033006a297c01680210106296406e871b09f213d428688e70c1e00440dc86910e021c1c0ef86a50ba616a415c85990efe168c4c7899914e615f446587ac8b470e0c52f877f0a1a1f942d186290e7e298a2b4c60f0b5215a42e945a38f2e1cd447d8a6284331d8c4ca895283c3296c0f082030df21c243488a5d0c9e086227cca5b1406160c344868b09f2193c0ef8a5d04321c2428685108a5300d452f850d04be296c019802d0046008401b808305ae000c01a8a5f0a52296406e871b001e239c2d184f309ea0b142598757070619943bf85a5057216a42c4865707e6170c2b388fd14c5195e52d871b14be239c2d184f309660b143ab83830cca1dfc27a82b90a2215bc531461d89b214022f4c21914b9168e52d86670c3a168a294ca5b14b2037438d865714ba1be42d585110ba217142f485df0bce144c27c838709e614a2343c94b162a253a333ca5b1406133c430885b058a1d740d985a50d1d195e52c825301b906e652d81b90d5a1a422cec5b10b2f15bc2b345958792299229ace9105fe3a4a12fc023004200b4041825f08e62972298cabb043114a616284b30eae1f9c3bf8a630a1f15bc15c447394b2093c06e425f806e00d452f80330b561be4012802d00460084041800305ae004452c80dd07060e1c1c2825f049e1714289850d14ca1444287866708e6298c2b7859905721dfc3ae85308a1f16ac37c85c514be))) (q (q (ReplayFast.packedGroup 6 0x5d60b98175057510b62168a6292c723cc53149618076051c44648ef91f623f415c48e38afa1a8425948db91f623563ae88b891870dd44618a5e91a729742d586f30dcd234652e85b70a42101a231ce3b1c2e118a466cdf51c0923266e98de6918f374c6f147cb9b623712200c4011b391e966c48d9c8f3f36246d1479d8f3e1e723cdcceb1a011e666758d0686ab0d5466a4797997e33523c8ccbf19b506760ce8c8c8edf31d46464705833a321a30ecc75190d118622788e31b65113e20087cb1b3d100630e8401089e11846a9461d8f22362a200c5c70802236c68c45c788ae23546814457889a234c676444d86aa234466b435586aa232466044178c22184c2e3435586aa231c65943558602115c64e4301833a1134644419d882e0d5463b409d828a29740a487a4805f0b5c029802e80c70b6404e806b033a018a17bc3010fee200417b876e8b9316d447b82db0b1615c42e4459d85b213bc30e444b85b623f4328859c868f1c141a388cd131227ac517433f88960cfa1b7c36f11dd0e961b78c09074a1e6c60e441786de105c3cb8c0a8a6b14d43cc48eb8a6a23aa3d1c7a311d5257e7308e6e928b397c737493d9c82394a49cce411ca124de7078466926b37b470049299bde37fa493cded1bfd24966e58dde924736a46de49219b5636f248fcdab1b7d247622e8d94872b34341ca490d9a1e0e52483cce319ed24166708cf691ff338c67c48f99972332a005c00b195123c60058ca691df302420b436f91de0dbc5f048ef97ba2fd2208cec10821117e75f841088ab3b0476244499d7e3b121c8c39119210ffe1c88c8e80170e440058c9287270ffc63c439191de112422f845507260e4462148ef87fe31f2476c3ff18f5104676184108b7b3ad42de47999d4a1e62475cea30f311fe675087f891d33a7c3fc45359cf614d23d1ce790a691de673b87a28e4339d43bc44679c3a119a232ce1b08c90e1e70c8721070e3892390c7211c61238e6cd87cb8f22361a22ecd5908b911666ab845888a73554229479d9aa2113a3c8c4610f961e746a787911abd1e763ce8d6c8f9735dc6bc43959a3e0e52221cd1d0885101668d84048f3f345c200446191b611843cf8d150f9634923cfc79f1a65236e67f88d599d2234e66988d1997a232665788c79932115e642844d86aa31ca20bcc1b07490d563cd835508ae113461d8c19082d0d561aa8c668f37301c3cbcbdd17e10de65b8837888d32dbc1bc441188d210443cb8ecc8823104476a446988d21e6c3cb8eca8f37104476945358a6a3a3c3cd8e848a6b14d474c47a38f463a343cd8e828f4714d474b47798ef23a2c3cd8e808ef314d474a446788ce0e1c71444678e4238d2232c465070e389a232c7211c65118e23183871c45118e3908e2e88bb117423187911acd118e3ce8d7488bb35dc6c0445988b211743c88d6488bb1e746b944599aee35fa229c45308b21e446b144598f3a35c2229cd771af9113e22784530f223582229c79d1add113e6bb8d7a872b0e5422787cb1a59113e3cf8d3a8887119c22187cb1a55110e3cf8d38880b119420287cb1a5110163cf8d368803118c20087cb1a4d10063cf8d3487ff0ffc22e8393187e114a1ffc35518d50e961d28459089e110c61e43a586aa31a21bcc4050ef20de420083a507fe1e8a39ac8f914c51bb674389971d1112f647e85710c7e159a003c0070dda12f221fc43f0e4518b63168a5a8d730b6404086b882070b6c0a081190205137600087890ebe1cd226bc2d909ba135a3b5c60f0ed51db616c806900c51cae309876c812b0b6404a808100c5170e02884ad0b851c6e0f8810b0e361bfa0cdc0af0336093c0a582228b2f0b6c2cb45a38e56299a2a9c95512ae154c2d1453f8a2614fa2b0c6f90ac1140616c8500871f093c1c743bb800a0eea45fca6713b623ec4e1447f85b611fa250c4a114cd0f261e48a648767147c31c83b288a3150c5728548843b29742f48aad04390d9e1b3834707b6114220fc41f14cd035e06b80328997240c26545c58b8a2972049c2e3012522f620f8a668833106453344218842299a348c69114b51a363468a5a8d1f1a3c52d468b8d16296a45cc0010e690bfe17f89a49167248453143418682285a3bec0050ef922861a384508dcb1b9452e46e18dc22972260c8e3098109ce00082728987000c26142fb85f623c23d9c7b314bd1ec63d88a5e91370b6c08145a785e2169a44cc2d900c50b261648a5e911b0b5c017412d85e204b21e8c3d114c90f2e1e58a64879f0f3c53243cd879a29922b3c2db0acd079e0f38a5a83d307a452d41e583ca296a134c00704d107ae0f58a5a85a30b4452f42cf859e297a165c2cb14bd0f4e1e98a649113248c5314887924a298a3d4c7a914bd22164938a628f571eac52f4883868e28ba3d7c7af14bd21ee4e28a66909b27245334009801228da423c9c114cd1b9e3738a5c908b247453148439396299a374c9c714cd1b8e4e18a6681ab035452c40d381a6296220dc41b14cd1b7e10e8a5c843f087c52e44a385b2135a22dc6e914b911163718a5c880f1b7c52e43c18012116a1dec3bd078229c2023c0470946297a1c9c445080e307c0658c2114b230146048bf307262f640588bda880f30142034841830a20fe1278222907b37c40418df2906729743708aff0dc920c652e86f90371) (ReplayFast.packedGroup 6 0x13d44dd4b538eb6217a28ec49d0a39234638888d096a323cc5a7c9ff13992d3638888d296970cac197806d04f20aca1d4c073065501661d4805901a52d266cc8db51b6e1f046c287a4968f0d94184834e968b1ecc507828305892d0e5008846968329740528a84810b071404281c8967f297c13d82d0967b038c0728a709677298c2bc89870b9d2ce64c383cc92cf299c59c83a312ce1a4a59cca67085622f4210819708d9259e2368966966f11bc51d4b3588560c9a55dc2f1058929b605780b108b528d64778998926f232c46b8a72923b297428d8a2510651bb63768a3491db2aec49b446394da2aec23147218dda1c821c3cabb070d11a623488ec8f3b292c3ce44539496114a22cca4b08b10ffe525891c872711a41ff437988d20e4a0cec37908d206721c8c4690721113e2348a4b06f2113a200c37908d2292c200435588d20de41aa444d88d20de4226446186f211a452584611b891c161bc84690e09171e23483790b8d115e1bc846908ae3402180c46906f20c02065c46906f2032a47cc00b11f11e8e37687a28a6b1bb429a48eb8dda23aa3bcc6ed0ef124f6536893c927329b449c446595761192233cabb1c22119a599ca6d1c792cc65368e3e965f144c28b82b88883235c441425d88820fac1c2825d07812c9e08e889a9643052c0a682b2962b00d467946b58e56125c3098b148d631ad435882c4963f265c2ca48198ebe1cf240bc81710320ae253fc9d914fd2c662eb8b1595e21742588cdad05ee36ba586ca6507ea051c2ca4b0984b21c4452d818b08e92c0e53386471406211a580c4f310bd087652e822d04392bee52d8a010b1e1a4257cc8f31302221a577c2c50ea60a72573ca5d028a093410f4ae58e920b12571c49115c31c0c2e74adf94ba093c04c86de95b30de42348301100a00da567c3df02760bae1e58acf07990ba617482eb14e12b5e3c58ad591be22c2569ca6507be04d41e74acd85de3684565cd831b191a2e3458b010d112b2634387630d7e26444a34ac38efe1e0c15c4ab9814a08b410e48f191ce237c2b2400b88d223c45618c83157e2ae40054ac387fe002a55fc17718e129b671b87351c7111a661b84f718710de61bc849f08d1292e5258a6d14bd2aee70a83751c252ae61c9839090c7029451d427184ce0a0c431426584e2099443147378e6e1d563aa88b884db09b44a74aaf80a22962556c36506b128ae5158a5a9553014c54f4aa584e209944324a0d940628342104aa38506099c4324a9f8072223254cc07909d60cb254bc76312a52a3e52e8145151b094c10d4985930a298a46cc9830af21442137c7ad04de1eaa149c29304e50dd646c837514bd2a2e01e888c84db09b44a34a8594ba08c409d850a9473297c2598a3905892a0e307858307e52a0652f84b3058a1d1c3d94a7f91e621ea52bca570f6529f621e842280c7020403143c78c1e15cc1e38adf0bad291e30782c4874b216c523886503060b121b7cce50d4e339a065c36f01960e9253dcd8d1b4105de64a8177192d29ae5358a5a85f70bec5394a618716163c5304a799976330a304ca5b0b0618240fd86d094ef296c2c1869103f61822355cce50d56339a0e0c68f03821a2239ec73d117129d6122850a94df063c0c882b28fbf1f7c58987e094db352c35b8d4c94d713cc43081b30d1d29a6432818310b5298609c860894a71a5c5294a5795be1ec24e8ca5b0d32274252ac5670571294e34e8a7294a337a46fd460b82b604fc3054a4f89ea0ae2526c38314b1292e6a5827d1a9929261f683d2852b0a541394a478eae219414187e4948b28f424088609487093c2cd4a4189660b1451fc7570fc928f657484f3145128ee1b2834e94731d1c3d741518b9e05442ea4a379cb639aa3dbc3830f6d0cde19b82ba946b1e8c3bc85bd11d21124361845e94671a6c162425584aa29c2518c5a90b5a0ae2517ccc319b125ae4b58a6493ef29941f789f6945b060c279843f14b528ae34d84f30d1d28a624082c50eae2192513ca5f09321eb43ff815715c6151a50bc4df09452856052836506a5284e52e850315521b7a247c48f0251284652d85830d321a42101c20303a21a42507c7ab02a61eca503ca67032627f6215841a93e727cc53249f994be12744c187aa93ef29940a2859493e705141fa859493931be44e447ff82ae054c2a147fb8ffe1fec539499d94c626044ce49ef94c615e44c3888693d71bcc28349e5813e028c15949e1932e0f324eec99707ea1f6a3a1c74309b9275e52f83df008a0b224eac1e7154a07a24e8c5870d21272e37989c98b561baa471c9970799078609a81e08d4b12cc35288e2938f2764533872f031610724e2c40715fa1b924e1c995071527062498128937716dc2da82b8937316e41e549b3826e0aca4d7c5531302125c22847518e761d4445c49a9931e185430249a7849a088a4d2c7db0fbe099c39c49a38b6616c415c412f821204bc44d4049930e01224d0c5b10b2d267e16284b30eb21f924ceca63110a221c3a385770589266e47a88f70571266639f88b88d7b1af452f498d828a1bcc2d7845a92e723d44b94989845a02940c28222930325644ad82c492fb05142d780dc885b10ac21686e292ef028c4b049738e8213724b5c3cb155e0f4a4b4c27904e5259e533842b03321072357c6af14cd06860d181a10565)) (q (ReplayFast.packedGroup 6 0x1cca623ca6507be04ec1e5460994b618245748a76934b1e2c4d24c459b5a20046d74c43885222824c2c78b09561f6a1f0c3e1130a297a5a6c947165225224f5c62f14ba1c445a68aed13d5310625488010fb930fe4ec8b50987b29945248aab09f130ee12c8b7e9873162c28247bb8952184c30247398f761ce261bc6110c2a121a61ac06f018101f652d824f03d201f40f14c3389022fdc27984c69863072c0e3870900f215022b4c5af0ad130be51285fd16a130b607f81050b5215bc2c48c1c985723f42cb4b9180fe2e42614c1f503de29c208bca5b03e2045c0f34c278c7e190415c4c258ae61a6430785a68993096438884c8984716342b34c2194ce209c4234a4b9a261c24688439194960e445598c8a87230e446514ab3992a325c5598c82983f145c4e04c1d91de295260dc3051475306653185790e96193e4228b290c9d017e388805f14b9304e11580af02762102608c72f13b20caa607c9970b292c9e05285648ddf061c1cd8b26838b01d411c81c5156a070a196c99707da253a048ca5d0e2216e4203408f811e0244196428f851e09ca31ec62f0c7618f452d8a67087a0c14377448f8f0e123a606ca6708da27f2524c39714912aa609e8aa89817298c4598b0f110d138627084a2963b216c58e885c9813239c46f8356980f22ac1a74c0391ce0d3402fc0af14b1017615d862b00e6013e02e805f009e024a600c14504452ffe52e80a5046214c25fec24f14b114c652e85310a152fee1c185649487290c52e48758fae37da313c8750c4d2fe630785750ba92fde24082c50eb621925fac58712952fce52e822d014a17a25b2c36106ad151e03c854693f3297c39f89f895f3125c2a14ae594c627644c08af916ca15d45724b3187320e6c5d54a9194ba02bc547432f865a2a441974ac188622282483ca5d0bd22a6c10f48ff920e23fc6728ce719ba33445608cce834b150c0d28540927b08b449cc1930445119e233893c88a7119c49c4405880a114a1c9c3931945292e1c88ca4927b2cc449e445d9662393a1c3c3871bea382222cc459149611746cb4bf188b2364a599c4591b210e1e1c38b3288cb38342324bab81662eaa5f6c0b114b12fae0588a5897d302c452c4ba582222e9251ac10714692d0e533819516852f9e52e822d14de1b7a57ccaf914c5269e11680a5028a269a5ddc3a117752cee1ef8b3a9553025c55448198efe2062567cacf14c929fe53f8a668e8723d43a141e183c22992562c9eb14b9236e41188da8f9f1f3c52f405b80a2016a55dc7f70e62200455d43c3892a2b121dfce631cca0efc1e14a95952a29724e2c9c514b925ce31b856d0b62159a408c81112e51b4e0ca85af0da6140a3b7c4690edd2f96270850189ea14025f1c24f03d12e865d08a5a97c30964127868b8d16296a5efc5910b1e07b41278a5a97bb27fc4214bd791ce237c52c80af06a52f564ef86e897a7280c3744bd187320e6c1594bcf8e2226ec3754bcd94ce1a4c20d4bcb89321ec25e4c69304e52f1e4ec8a66978b23bc43d4bc38a362f06388864713912efe3a58a5e977b299c40589ff14fd2eee5338735177327fc25b4bb7892e0b125dac39905252ece7058464976311dc15c824b10c92e965d28a62975f08bc1128a70934b12ac4d24bad9016280c4304bab816a0aca5d4c80b14cd2e9e05280c0974b26042bb88b2974715c42b346078c26181a5d0c24f08e929f60cf8a7c973f08b40e44b9d87060d625cdc0b311312e6605380ab05652a263a589f881b3296406c8a89006523b64768938972f36146c6405b812e04cc54f404f809e016c0e44b958f121e2c5c7428184fa0a025c9cdf713ab2ccc703838692e31be45c6406592e23992030c9d514b5017e02f80650391017602e806103912e4600f801914b6093c3164adb8a8a2b6c2a34a478c26291a5c7c6450c860ae219dcdf1067637ca075cc17182a03ac52c4b8d888a2c1c3704ac78f82297a466cdad158e36ba231c8cd08c52e2e52e85ab0e221b9a0b3c78702cd28fe46f8a3e95d729742038aeb0dcd1a363478af50d192e2631984f5142d2dee28a84df0c662dea5c3c49d0e12173a5c2ca5b199e1a7c5c1ccd919dd2b8624e8ae08c5707c43154aff860a10ac21146038b0a26543018aff0c0d2e06533843d0316107a276c4ed14b52dfe52d84f50c9a13325bec81b103e0ae25bdc81f16f313d42514b77829a003401d80a096eb00ec16447c599ea1f146678cd88c17182c1624a95843e2a5428145a393fe168a5b9c0ab1119028615980a111192d3e25585ad0d571244094436f86de1aac16243c3878629c2562c5ad0911230e46188c1059d1ac667286b119cd0b3652f82cd158a0b2a2ddc1c10d1e16ec42f4181896a2d3a0bfc17f030229c25b8cdfb1cd6382c72d846511072cc472646f78dee25fc4414b6f958a0caa5b6c5210a3e0ae25b5caa30cc92da6393885a96cf29742908b628d6f237c42d427d84fa1adc52f40dd94ba268c06e4b63820203f45b18a5c95e32bc45314af792a22bdc4a54b6594c627644798af091a3234452e4b638de6268c3704af191662bc444246578cae297a5b0c761117127364ed89cc9527237c14f41e794b607ac54981e696bf042411c81c496bb1e144cc4b5b94ba18ec379883296b326541fe472391be1c8a5a6cb4d14b92d5e12c869096ab) (ReplayFast.packedGroup 6 0x1ae2033c07b00cd329e62e895114161d3222bc4570f3904ce0998ca68de31bf437886be940b121468847f994b6282438887f88dd71c4431786ea801328140044ad995b21d223ccccef0f310bce179862a9a7f37846f24749890226043a482c49a7b17f461f4d3b860a0fda69cc98112a1017638d842b00b934de28a8519057134d652e822b0326087a5a9ca09146612045a9492b9cca08cc4958b0099ab249c6f488ed1bf62ecc51bce5514c6390c1488a36806f00dc3c8479b91be26121aac355006a1e6a3beca5d033e284a3a4c75b0e921df23fcc58f0d151c866db8cd48d871c4457540f1982e03c460a45358a6a1c842de87f908aa1b0c2084d3384a6088a07acc1501e703cc07a44e189c20ae25d1cba30f3934c64ac875912a10b4616a82d0988b096c0694227844e088a5d1cd290f3518c63188ba2969336b46d78c4515b1050e0a18540919b33544668b489a5f36842774221849e0882696c24514de088a684cd0908851b9631786f50dc9327e64f8cb4956b0b9c59f44ef9b6a335226bc4ef09ad0bce1798c289543065c0cc82b283cb2ad40f246ed9b72249c66988ed1bb225146f486ec838f071c55081c89a5700dc6624d29806e1e5a35eca770d791f2e3d28abb0f9534166c78da096e336d466a8dd4929b26044a6436f841600141b746ed96e21bb2202cd050809310e01b8cc519b1019e033889881eb03d453842d185a2297a543c23b18850b461688a87059d171e2e3879c946f25144418a370dd92a3652e80af1519349e24c87ac8e8b1d143be4d258e222a0a691c60f0aea174a5d1c58d17452586028809712c10dee11e837b1885129604c822d1081123e252848e9a430bbc6c14d1f886a22f621388bc9a3b1e943e546338c6218cc15c4d1b94be0da416440098e2a002268cc56f165d345e0c68502971729743238b8a80ff01fc15d4b43832606145a18a5a9a2b093c0578502991b323452345678b12159a689cbaf044534463938b1c9a1f2394686c8dd0ce91fde3ac87f70fb9341e52e8c6918ad15ce30785730bad2c064378b0099eb191467a4d0393ea29ca680c0af14850c8630984970ba10c5e18b8321197d33fe28d8a4314b1338e6418ce28287050c2a24cf9831a191c2f4822b14b90d761bf835d06a133de1ba88bb069d33d627a84e099c71c146714a9d8a362a72676c37511760d4246ac74111a933ae05a8a6e95cf29740c28ae699d3065c44d4c3f901630fa671c805006d31fe531874918fd33863a0875f1171336e08486ee99af1d0446d420b99ca082c6734ccd93021a1a44dc109113527f6533830513f9012e010804a880310043e54cb98a32124c2a04c939bae3792648c4990589300e46f8c02962b1d941394ad98fee0b1253aca610589294e52e822714e919ce34d869914a61fd416246718ce619c44a348e991d21b0a058cb1501622b62376cc930dd91f2e64887ca924b324449246c599221b120cec0b1033910060588b1508010d560588b1506a911360588b1508991c1605887048b8f02c458a85c688af02c458a8456860302c418040cb8162032a01bcb15006d23e658a88f880172c540058cb9199916f664985bc8d87324c3614cd59922371a65bcb15196d32d658a8cb499a732446e44ccb965e2e22660c76312a1012e025888c997f299c2108abd083532f65058b1c953b29641c1834c86af0d3c54e835699670e0c057834c996316144ad8c5c995f32a42414cad831a067c4194cab807a0b22519c699146532a601e80ad005d329e01e8c50994b20541a6446194be0da44eb444f962a3244058844f0f9632642304ca3806a333a64ecc6915891e663cc840499371ba45958c20993323346cc4c939d5e282c7584c919b820c246e14a4d8a8a2b742a4420f97d229342b2420b841e082c15d4b1599560634656464994ca0f7c4b5419594b6334466e8b14831b065452e8649031a296a2b4c7350ad1323e0528369069d010e02182ca8caf010c32b4c8d8bb6178c1364c8998ce1ea2643c8831cb532163c4878b05713206091811b1302298a5bac37316e931fe5318959110926ce09e89b2839b1c6c0e64c7d8f361e7263dc021059931e628c878b169d073631582bb00e60732142c7590fc1099e133828515ed0806672820119cd284e52e824f015e284a63bc24f027608c404c8222851309ac1448af698eb0e0c04d83509647217c591885c98e70f841e64c658a363192637c2b916fa22e2633c8c106ea0d5a5edc62b03d92f6663380b197b22f6c0588a5898db2ccc6d24c6b8e2a264c0044c698c6e18e415c4c67980a032a632c6f90889318e09d8c6187be0f3262fc2f70cc91e3e01e849f16311e363c6878f0a8131764a68b17129d316e0a081470905316609e813709050db652e822b14ba064c1b649c1895614644e04c5794ba1bd44194c5594ba18ec41947319b5a1cc46d74c53880a33bc6824abb9b5a2aec6d746a18d42169a110ca5d04560882525c03d0565101652584048f3b292c3ce44439496110a486ca4b12190e565258394889f292c227440194961002230ca4b08c114a629485cc98a302b4028888c989f02bc52c44bd8b1212f20b4c78702d1277e53389df101621ea53cca67144a207442347c599e61f1434f8a7896af142c2988b568c0f12a43034c4d890a10f44a44c4b941213d458e4c4987c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c1ce848501b101be52c806f05260e841d1841319490a4e03789ad136a288450d8a59070602241fa85950282316c65287b706ae0d34149829517d21be41ba8a63063a25445b287d3062d01be52c838307ea01bc1d083a314c62054652835118b6120c59c8c51093e33b41af82c307990d7e5318a5f0e9618a2037c06f061e0c446d7431794be233c5448a5e85472824580406f87ea31fc52c83830f6e0d5c1a68be901521d8c03785951b5e04d400082a307ea165409a86f906ea31fc6d8880d14c6266c41b8491034a19543a487bd0f8d0a8e53186f907ea31fc6d888371866296c18b406f94c6306452c87b707060d3405680a917d20d5c1ba806f14b21edc1ab837507060d345f482a30df21cbc4178cbf0a82296c248879d08ed0a8e37c83f51b620d7c24e8a5f16c901be6cd86f907ea36c40448a091b86282437c82a31ad201bc550871300020a5418e8b1d1296124433e882d0a81370e2ca8daf026a0a544d78b010d65366e52d831698671be45048b1d1602124432a87490f8630ca3e3c7c7025131fe1f083d2906f0fd44d781350b2920b641b885e86bf11442a081a5105a1acc4d783a706bd306652c8383069a02a404482931b5d07764f681dc8d67298c4c0888718fe1aca0eeca6313063062027c62b009e0aea0ebc1d703ba072a5eac8cf093a18a2370c6f90dc12f4e533864717a51e1e0a283d481131e1c044839f14c51b8659786e08f0f02245338b0b177a298a2d1ca670c762f521cfca671016168a174ca5f0f0e0e7a11bca71185208dc0e441f983f20ba26acc1451b3626325a2c9e506d20d6252bc34114e522f60a38d588633295c52f4209841a082415d408981120c62157c39711790236739877881132964044808d07460aba58ec79d185a0ae24d7c49708a2055458c431d935e154c2738ada855f35c418e408994b202241fa8a631b6609f452f88cf093a18a2044c05707ea0e0c2ca83d302820abc15b82e5011235c2032c0651cc505a60cc876c81b3201c52f8a590136219458e886f0e4e034c06c825904b611ec52d82f102d222ac5a24dc195460b126dfca630aea256c444406f80de16bc2ca406f831a064c22d404f80de013a0b4c9c502d222c26dec98115e1318609a8c609b6f1bcc63486e09707330c5c18404874f0f7c1d3437b87b60dea6dac4b516c124f604c893c9b67261c1e94db18b5e16526d7c3f5161a35642ca46b994b2051c0a082b3102a1ae2652c383194935660a082b292ef01544bb493d828a094c49e4b2d8dd22cb43714cef8a361b8260eccef088515fe5998d588ad715fc2b58c1c977f2f645df4dad8932150a600ca6f180136ae6dc89249b5331f434f8b809b471f046c24bbf8ede327a3d5cbbf0f551ed63a587b49b3f229c452840684db296c2c78a610d1209b43484a8581322a126ceca5f0f021efc3d94afb9b321f0468e47f394b628042c781fd15f62984136c17d04d919ce3f986729b372bb43734d9786d20d5a6a8c46f1aa1188624086210829365612c821a9b27191c43d4d91965e315a136c94f04da080c162445594ba08ac537890688231154208426990c22c4c42f40ed81da09a26bbc4b31aed284652d87110c5e28426c5c18b15fd03d607a8c169b1312ac60f4d8793660f2a6c0cdf708c935fe04d8b9c97ff297409d8bfe9afb161424041cf83ae073a6bdcbf11b4935e60c583a30d26120c6a24095834602526bbc4a90fc1284652d85830d322842574c4b3148212a43ef4a558b920ae2214c9bb14a9109e21484268da32ba43684d75826e226a5aec99b16ba0ae26b9c9ff090a152a6b8c815173934d62c186909093139c437884899b704dc66d4cd58d8a32d466a4a9b94ba04ec1b68a9b1a6935be4dd8d6f0571200625488010fbd35be2558d6d8e220e2a3a0c74116c135ae3178a330cd535a639789d90835330605980b50d26311a22fc9ff19811126224845e9acf163c67a4d6594ba18ec37a891c9ac72974317871108b534ce3ad8b4c970b2e6441f4159973234ca02ec15900b928463688ae91421186e5c284048c33186430d8a729ac32c4c5804ad193fa2b442a54d5f87620eac20c4d5d95a2106a6adc0cb0c3935666d28d579b7232d26aacde1118d354e1828d5186c20d5a6a7c0811131152e182854a9a9b256c14e4d0b93022a5a59ec42b00ea0722213c427167922f621988bc9947360c6514cd38b92334a67aca090ec62d32669c81116d9328e3cf87c109dd14d67338534970332ec2268c7d1946115a17cc42b17010bce61482f905e530b62898cf48aef15dc2d34293861e0a4a5bbca5d03262fca486c10d0c9630b22dec011001e2dda22cc90d08b10e561ca845887ff0e541ff44558b7a1152224c5bd089124966698924996f334c6ed4cb599a637621c9c393196d0e461c88cb68887342c2214ca1994232d2617c81d185d2a765f48a9c8dcb1b9452e4ce191ea338246ac80911a9347e68f8a6699ff2fac67f420f8a36083a5bacb7514bd31de0cf8c769937326c53349c18f0e2702631cc6314c929265248a64974b04845d24a35820228d24d3c185134d18c647b863093d727ac52e4d4b818a29623cec64311ee16344d0435586aa1e726a4c8b715a9351e52d864509ea1c442764d4580d202526a1c81517f535066fd8de11bd1344614682728d730204069407b80da) (ReplayFast.packedGroup 6 0x213459286e28d1b1a3452d471d8e3a299a035c30d00d51b4652d86d10d211f1e12c87c6971b2e3452e418983123512406c80d18590cde19b8df097bb2f7453340238202043453389ff0045328e4158a1695571cbc4ed807516bd20b64c082c50eb62bda168c27905a225a226cc4d9105926ae532859515560f4a4cec18d0e5e26ac20d476794c623cc4ed899c890b12143b342c39946297a117c22f058511962328df71bf21f5c6e888c69bf71be46c94df591e62f726f7c6f9028526c60c68485136210626f6caa50589379e178883c9bc715d41c64ddf96421652596cb2d14cd37764ff88649bb71e043248a5e9bb329746dbc9a31b6d02165338aa113f9013e215818b00ea0c9c19580850172013a6e9c7090df21b7a4a7c58b163a244c4a74ac187ba2b026e7c8e70d5a0d4a0b9c27d064d04b60f881730259373621e8d8a866f37cc19d83369b971c9c42e4dc98c76276c4264dc792262a5a05dc27b167e02ec19740c7818e030256ec279064d15ae41288230ad61662147c277051d1ebe56e87ae875310bc19c83a8980308b46004dc587be0b326e1c42b060a0c9a6d8c6f50a86151424c84e513012c0e5818a669b3b0634323863b0dfe296a6cdc6f90b561ad26c9c5ab17f12f6e5ed8a5a97a7299c512881d16072f4c5958b029ad723bc5334d6794ca1da41cc82b29a9318ec677c9db10f52f26532814107460f2204acbc9056501ae035809499db237c4ff8763103a29a2141ca671402364a024c983009109ae13582830fb9337e03981c688ff15bc23f4cbd8e5e10ac4264987930e298a63dca6507c20f2a43fc5af079521de43b887f14e531162428a03083130ce39f8b609843132c15c4c1994ce18d450084b680ef296c03b801d009d01de52d862b0576164c03b81e697ef26545a64bf58902219213ac275051d2f2e46f81de96df237c2e5455d91be15724e6cdf913a9035631d89cc805b0694523402b805a00ac06a42fd98f60aca17ac76b09010bce0f881f305e60bd417e82ba8caf297c1ef80190036195a5b2c4b5057213f426e457193b62d42214c63b057223bc2b8842896a320745a84b398e1a1c5420a41cb846a072a569c3ef15a52c762c5842886532dbc19447c59986065466f87c4961b16442c781e2960f26546b344eb89d622ec2a24b0193021d8c4a84afb97da0d3256fc0ff0ad51b0e4dd86c295b716ac1e345d9893a260c2ec4ad786ca35fa544c639094516e62dc859494f3233c4244207840e29ca52bca65026a0fa41ecc3d9079928161f483cc93e72b0c46a499994ca0e640f0497d8fde2f2a22bccd108ad252e52c8081188920de62882b28d471a8c352482f9b062bea416c4f10945200e3af89988fa70034236806d11311f1e39380d2823b296c159872d023a07aa3e1ca5b0316103c0f447bd94ce27fc53c47b78ec632f23d5c305184106ae0dd81ab120d1d062458a568e272974116818515bd1ae659084a48d67126c58c41dd83ba298a306c7811a9113a61ba835688a312d46114381870210ec40143a78df233ba1b3c51b12f90d7e04b888c80ab0544359402f94c600bc02a839e858710c41b342938d8a249a138c8df190a22c2017c60d14b613a437c835f14c60fd41618a5900ae096c149873507420e8c3898383102a1ae40698ced01ae2ce4393808104aa1a4c017849f08a206942ab82c50e921f0c138429394c6183452d818b052623cc4fe429389d20d7c37c860d14b6298c1618a5907ea36c41d389af1b66062c2098b0d090635a435982931aa51c4e189880719490b0e1fa8be90a36296454e838318b60c441a885950d2600bc16183cc8c1b0d7c53180550e26183445d880711be2b5c4588789163918361fa874107420e8c52c8383194a205462d848306a2183401747418e2601541fa8741160e25f42ca474187ea36c438986f900aa27cc222471387ea2fa428d8a59153a0e0c62d831106a21654349802f0c1b0b0c1e6450f876e39520faca5b031610d40fa44e994b20d7c4b0841309d107d60fa81e88827004c00b841289cf0da427344e986d2139e2418d7e88270e8c6d7435f94c6297c4c1874b119e1274314434b95520aca18bc9e5069d0a4e43788bb100e139c56d817b11be131a146c6f30af2175212aca630aea256c39942438486095206cc4e91ad50226523860c80ab01545338b0b177a298a037c4cf148d01561fa806f143a288c57688ab112e229404487350746298c06c8c5b0696120c59c82d700aa22343a0849f0f5625dc37c831d0a7e143c39940d98112298c1cb83a10e6a01bc4528897113e22ac5768a23143a0fd406c808907460e844f28a5907062ab206cc6f9062e0c74630828d1672298c37c831d0e82296402b83830ec60a4c06c8a0917e90a3653187350e6615d41fa8a63062e31841d183a10e6a1d0452c8057070620546b8876301b2296c12d86b901a60f3404082c3005e1a4a06cc6f9185a282415189a3135e2fda044c06f144a2bb445283f518fe03646d886f90b2a298c41b808918b62c34550842b083502261fa8db10b2a04d45318c5b0112000414a8c3314b632fc21540d980de2894576889f112e0fd463f89f30b2a296406c8daf18b635fc1b4809b14c6297c3a58d9d05190a4e52d825b0d710a361ce8a0502d1036662d8d7f06d20e0c02b8a63011209cc146829514be)) (q (ReplayFast.packedGroup 6 0xaca73eca67104a2c0a5b4c0a916d2226273dc9ff1a911f8e52f89831471174e3f185d29143298c2b78af10e7e0ae2218c4b309722654254899e847710c411d8363114139e63fd857d05991476272851c91370e8c44d497194ba146c4b84e7784721bfa73ac4b514cd39c650185a5108d2bd63dd8af50c0d39be08080fd130612547004e6d8e121bcc36f4e69814e01ea55dca0b13fe1b5a353c383015e0c141ac40eb982e30540758551157507de35381f714b5168e533880b0b4528de7398a6514ce062c74e84a1146d399e1d183a110293986533818b025e0e5c5324e5f872e04ba72dc3a119490f661f383d89caf0dcc71040e180ea00fe070803f018121464288a5c9803094c6004c3581be30d205bca5f008a0f7c1b480b69ca7320c4028e389ca31f146844e4f930618a2016c02d0ba13936410842b0839391e1ba834e987330e45b24e41848a089a1f5c3e507d629c26f3c59114162d32671cce30f2d31ce6398a649b4b1d8463743379bce0cda699c491163124863b18995130921de43b8df08d6f1d8c35b40d591e6035248fc365062d1a9648f89211932369230eca091a6638a2153cbd90c3900c63f687eb054e00c43524a819502297a372c51b0dc938fe28d8c569a4f29941ef83ce950312cc6938a808ddb2ccc4918da50d8a1bb2708ca630e8e256444247cf9c221f3a4bec97d0fde12647084e3d9aa6297a71dc1930316358c52d4db18aa636c271ccc8b193d22164428a629c6f1cd41cb8af69c57209c40e8cb28f7b23cc3de4251827602bc67c8c1314b50906120825114e1193e3278a629a03340452e4cf391be1d7442d47538ea61cec6374cdd99ba33ca1b7c0f106dd21865168860984b160c6124d2f9b321f0469740898b560222598cb311c55335652f8d831666335237ec8c114be25a2220c6fd1436110271ac98112a533567218d990f8236944918cd4864f1cbc03a832687571cd44cb83ab12a138ce0578a5885131d6c144826707752c165828a669c3b1bd470e4e3194be1c6c1ef8657156a0aea0ebc89b0212075a717c81d1042281a5c8cb9114b529d64cb83f512921d6c4dd8a74827f04fc3f24e2d91e634c2715ca6507da1652714c2c5146613cc34a4e279656117a712c49d0b992b762378adc825f299c21e86d6823304640974d1184ee3442246c2b902ce12322ffc5750bb10fe62ff85f718b90f061fc83c09c4732c41624e2180ea10ac56e4af387322e62444ca670ca21ef2442c88515e6222270fc7350f7937ce03c8dc299ab36e466a487790ee37ca70ec4e514992b864d189830af22b8227bc4f70719386e25a8b049c3312742e74e17932e26aa70ac6f311b107ee64288df0fb507560ea81fb0cd5384e15c8ac318c126fe2d7859486cf05141b38a5c936f29641c1882715f632cc52e89b7137e1be44194e11961e1eb257eca310acd2b062bc8e008fc72bf42e642998fb60a643f1437786ee2b022aec7890ab9383e348817d0d110ee61dc8e5497ab2f5452f4e0d94de2fca705c49d11b1381e23783611c0d308e3ad887310c90e0612883f107012ae625680531525219e279886f10cd29f65048763129121460c98ab88f570ae43ae8c6e8db329941d1896a8dab20f400183368a170964388850a8337066c59b46cb945612ca246cb7d1a890fee52d84ed09e628242c7860914c20b144c0875b12a507f625a87bc8303308c53e86d90a36123436585170dba1b542898be914b20fec52f8c2310a223c44ca85651b6a12a44ff87ab030216642c58a971826296c0fe84f31302298a53eca67072e0c14503418193fe1d8c4ca8181108e1cbc1cb8a7d14b61824648c58f053a2a5a1fdcd5307ee299c184896307f5308e246899514b2144c28b86d50d961b644288c1304db296c504826c9687243415c49398e8e18a23d8cb0f0f610d4e1bf835b06a521464cd8a62891b2fa4246813b14b2094c49c456b8746120a27fc58f01111236531822b14b2299c4798be90dba04ec12982231686299c24686d517d21b2c41383f714be145c0c28a5b09fe1d643f483bb0b32214470544ff8a2e299c4138a5f11e61b545f486cb0db21b7452d8a01109a15642cc856b0b1a308c27f8919123613cc6484e0b8b1a1332648cc910c51123636a851f14ce148425a87bc8253123425381288e7b2b0c39e4e0989561e2c28c85ad092204a2703c0af173907960f281e2960b27fc5ee8b05108d37e612c8253138535566aa8df8952b063454a4d6189560a7a5d6c4f310de280c4058d61175935765338d5d08393816467849d13061ed2700c9a30b9d24e611589389bff1c442834dcf94ca0e6c2ca4dcd98b6097a64bc30515ad1ebe52f87af0f65325627e8a6696df06cc4c04ab18e4e2dba4a7c0ff129d0e4e1c98c9507220de46388ab1192d30060528c00963b03fc58e4d2d844a34b26dac38311ce1d8c2934daf872e373205dc0bb14bd114607f8450906f22f441b46c38d862972370c6e114b935de0888d769b2336bc53247b9820e36d239cc7b90e7136266c88a5c8d47237c6e742a7854e1a8a569cad314c91f4e0cc87d2900723d44014d4591ea30ca4bec97d14bd104e2098a64874f0e9c52e460d900e1832157c2af14cd31862db8d8895a33184532454b8a96299a4c9cad114cd00264c9800885f30be453346d794ce1b5c20c4c2d94ce) (ReplayFast.packedGroup 6 0x1cc45634b6f9b5625c44924ac1813e2cda559c1f319bd270e6ab8cb512e332646d04943827608ac11149418af2298a49fc9831c3112f62da84bc8dc3041408386530dc1087e52e821f19d6086a3b7c76f193e328455982a686a3239c1a8493b94ba02bc12985029133282c3b68b6f10b905f60be876c8ee7237c1d2476d941610f44a846fd904e2f72341cc7d100a34a2310c03718a61014204c0351ca10ede4ea86d51bed0ed664f8abf01950ade60280ca855f1be428341e392e2297205ec86d0c321882042c9831581017e4798a67060a24fc02f88f314ce1cd427a8a5b087a0e7202fc05f14ca250449d899b010a0fb43cd408580be23cc39a899b017a36cc16b839d010a078c1db86fc83c70b5c1ce8085076e09cc4b4827d05d102f64798a670609017e4798a6700be296c21e8735073a23cc533830480bf24fc0f1805f14ba23dc47a80fd14b202f474741e389ea266a05ec2d700be297453288f314ce24fc39388f711ea1cd46e6825f12d60d5c0a083e106ea0e741db80bd04e6025440a8aa10eda226403c814f965e1be43b940bd84fa0adc52f84950c51017e4798a65127e078c52d84f513360b5c533873513ee23dc49d88f51d1e12ac1da814f0296270c52c848304b2017c1ab834d017a0e146da8a5f03260abc6af86df0d060f4a1dac73511e6299c2ca83b103c6296c4fb819311e6299c49f894311ee24ec47a87350832107c27a8c4f13363a3c20484ab07691a0e1eb8bae876b09642c041e391e6299c39a89f7127e1c9c4a1893b087a067c20c830f0622377c1da8d87133612ac2c082590d06078a43eccc503290d061a0887d10f20b12738c43d03161e9249fca591ce229944798a670e6a24fc7528a5d135626fc1e983e11aa60c1452f835706ea1be424e8e19121218a2422cd6910893a964798e710e6a29945338595029a052c2418a069d431c0c705493f9d42297449f87351c5e1ada750c8f314ce24fc75086b7104210ac6ae4ea3854e34a24b8c9a312e12b0624a8ac08ce719cc51946fb8df600c23d9c0310f653a864798a67127e250c0c6818b0d113a4640f86b69ce323cc738873507621b5a738c943127e06347388a5d0d1223cc0c58a669ce323cc0c98a6695d3237c5744e51999e34a2350c6a114c91a2652d87110d11361e39384f514b2296c127819f03c51a861ef8d868c4b256c31286a09c9b297c24e88c10f59386e52e81d10c8e101a6ddca5b19a200d466c8c1c93e727cc15c40cb8196327c6508ab31ab536e62d88e52977f31c44028bbe9b4f23e47284d598f22331447f81951d2129d61f68a74929f04344a7419d8b62067265acdbb196932de6dd8cb6924b36ec4924bf19b7232da352cbf10d4933c65f88da696672ccc3524cc79666369a221ccf108851016678840487270e4c6634cc987263322005c39300150e461c88cc6998b0e4466447918722002a058c0b10f211e5e058879697b302c4662476f97b21dba234cbd908d1032e065876e833702640cd44ff8b5613fa3a9c75305710b461688a5e829305246ac4b538d322d4a51acc85146935be7388a6695fb386c53346338c662bf2450ce4d14cd19164508c0a83fb07f453346438c8a190c6b747ab990a1eaa39ec10d0e79327664e8a5c963b043458e4adf8c962b7a5e1ca25178536a64818da887b30f64532489b826e226a6facdf514cd33ce40d8cf28f9f1f3c52f46e58dca29723dec7bd14cd37266e48a66864f27641934ab5956a297a37bc9e90ded0dde40e8b46847b08f41bb4e9f84a629626a4cd4914cd2a165428a5c9aef043c6bb4cc19982299203dc0a900f51ee608087b8809702ac0a6804a8233061c08c4e99815a012a401c77f100531863c18c609d2f1d8c1d24d458f0a206c6a24ad58f022b52189c31316fa365a560c6f3158130664798c189d2b185c2e84e5191fe3942749c30316413a4668483949ca339441ca4cdd960e298a2d8c0cb08d115b652d8cd1006a337206fca5b199e1a7c66e407181be01c406044518c5e04142d8856d08a138f63b18ddc88af10ec614444d889a115a417c82f14bd01ee183807a80af29641c18056946b2b0c71e4607932a181a0e8c51b17d20c141fb8a5f0ec6144c28b81d1146a16342258a62946b166415c8ac3146a298a0e8c5170a2627fc25a820f14ca2fa4478851b060a0fdc52f8a5b1b5e074415c858b096a2d623e9c0130fa507463b188230efe26540e883a49b53162c5ac498b8afa29cc4c587e496bf162c225494b86d20d420e8c95103a20ff2464c585074b04fc1d243c1932a1eec1f182c4871301d421588c884c309841c483c09193065c5af44579b52115a02bca5900ae252a43ac8c910e913fe4ca871109fd3a3e4ca8d6e82fb05f44c04d1b808e346a746ca6708da281a745c27d0e96118272fca6507de2b426aaca671016280c38e47b9821a16643dc4ba58236043c388858f0111173e02380450b9d2c3e72f8a668dcf1b9c576845a91ab265c1f687e4903337444648d548ecf298c4ed88f30ece0b145878ba484c723d446a8263103104fe09f87da95d31e045744e89893a0692466c8cd09dd3a1e4138a669d0b2fac28d85029d07004c006846f07ed2bf615c856d15f9377e6ef8a649d03163c5fb47a58856108e1cb84228e4313bc3908c990f4935fe1b48d7e9cff395c55040218042))) (q (q (ReplayFast.packedGroup 6 0x2d22398c01900361cc2371ca6514ce276c31d8a25013a1b8c45f88fd16d9245653388f31cf5243e6ab8da30cfd200e4778d5485ff0bfc4b7896c8fa3299c5008cea8f3f360c161879f196d13c60cb846d1cfd136e27884db151119be337866a87570eac4b547af87de04d40b843d587de0e5c1ea46ed847e293c0da46cf941213d474843d5826a0f52253c081094e18f453244a781021bd4367851b14b2298c5328d5314be129c12f46cf810217ec53283ef072e26342ca469794ca07764c68716810302040ee8d2a8b1b299c47985991cf5129e2d781351b91116e4608e46834f1c846ea40818102298c0d380811a8e29640408a630a2617ec31c8d2b14ca26343b184df05b21bd42c684a70d26265422d458d9a561bd4705445b8bee17c45a6845b033e2aea253c05b18a202b424f855b0a810fe65ee84131cb50ed664583b4834f299c4ed89ff104a23cc38e408194c6020453388f313fe276c38e882314a905de48789150f5d0206531808111ea2952040c17714c634ac37a80810d9e179c6d6408194b2200c531830502ee069c6958637158618bc52d876314ca0fe425383a107462654040811b02461fa41dd8d3110a62902253ca63060a05dc3b189b1132a17dc5a643f9882630cc65241a792b60fe20bbca6302ee23d452a41779a56298c4c18ea71006298c69585fb1c2229646a984a71006298c6958a651d4e384452c8d531b061ddc7548d991c860c143e0858d17d2331c6028697030233ec0bb85b11ce60a447018de11ba2395460d8bef033a327c2548b07034d1a5e5f48ae10efe15644fc458d9a56384452c8a650b1a0e841d180808b1b0c142c68a65047e29522c6c42b197d129e52d8a0914560b1424c84a70b1a1f44376458d94b6282451584b315021ebc6ef88d70e7e0ae42c686d10d2e2b22376c92f1585069e41e86ec8103205418286f5095a247c2ad8d87058a37140d281a7093e020441b4ea9860a29942098c33194a2962753ca6312b60fe24e8ca5b14122742619c00107422f7457048039a56298c52a881b10051e163c2881b18653a960cf8ea49a9304cc34943a799a20e9c52d46ed90fa356468486ec9a573a9c6958a5914ce27fc52f896306c20d5c1848d4914c50eae1d583cc9d4f34ac52f8d5314b129562558a549a5734ac5838a629a573a9c5338a6314b61d8c18285f7132a34aa753ce6514c53a961268e330445399631d8a250ae134ae5a68a0b0d5d340e6958dba854b0a94681405794b2205402b82b29cc737446ab4e1b802e354270cc4ef196d377e46587eb0f5934e628d8a25117105ce442872f02e513a654e84e89a4b0d846b849c3912a151230dcd7b0c3519fe6c689c289d313a42a043a79a560e9a1b3ca2506cd00de69580368cfb19f433f885a925f163467a4899925e0a720beca691a7104e60be8898826304c4692412b827204ac2e649c399e2270a569ca6517a22b4a340c6810cfa2d3238bca65072e1c5a6e4c579127d37162a88e1c9b5b15e42ec4cd59d3a06546848cd49b0f04c46d64d5f93063932692c12b0a9133ae53388f31b91337e47b89a08ecf044409081250ecd331e74e81d11d3501f60cf807c958f1dfc5634ba39b8a297a45cc81d1171053e07f8101029d25361cb894d14c52e0e182836117392b36240872293ab296c6688035174520a60ca87c513d632ea30dcd57159a32d226ec0351705029e4028d2b100a33ec05389eb0c3633441d3ccd9068700d462940a79976188202cc0a713a900a621c843314e1009e0a68a5d0b5e299c51283a7029a29745338a250b5e331c5c58029004e009416b818d0bfa194c328882914c623ec1a18cdf09ba1d7c6758a5f11f60162675c9ff0f8f33ac38e40598f1220a452c8a5d144a146c632838304b21f1c02c8cf311be1eac50588b104fa045c23588c299d7244457b4cdf8f0a2b1a1a1c14d14ba299c16b8a630bfa1e24563814d14ba299c2d782d70ca6298c2fe86510052009c012878914ce23ec4148a5d144a146c63287150e1a33ac4738343116223143ae87ab0cca09f416787fb13e2337a675c25910522ac406946b393062fe452386b30589337e4e7871c998f053437c8a5c99431d7c09f4b3580ea2cd25eeca6507ea26aa5accd8d198d2c765338aa113252c3608280ff13362c7256dcc5905d523262d58d2483431bcc56d4103854e34a463e8d991a3a03ac227400f801e068408140db94be3a2406d48b991822b5243acd8f0f3d1cde6df8082847f21d446488b914be08fc52e88751402163c32387111b5e24044ca875f12a61dfc6bb8101021a383c10182c50b321cda464cdaf14b522e652c823f14ba16ac6a98a25117221d46d748b994b61c4470d424786d20c5a11fca5911722d644ff88c914b6093c0cf8875087a22e4123823f132a24043af8d5315622c344a98a6312b61dca5acca5f0e7e298a464c8b91202280446488b90e7e298a464ca5f0b1e26543af8953048e08fc531895b1aa62f2c35b8855074922e6083810d0f7228d243ac101021a296445c887514b122e62cc8107021a1d7c48088b9146921d6123823f0ebe2404531880314be354c4ca89ff16b2237c46446239402188a40cca011d01029e43a881880cf029c0c88066958f1cfc46d407f94b601fc5ed496d92da0b12157c2af14b925d673189751cc90f561ef83d48e63) (ReplayFast.packedGroup 6 0x375452884ef0e620cda52ac585152d291625485808b3b167415c4a3f940626543b1858f096a254a515ca5d030a12746d48a59049e086c6e9816b8296053452c807b08de2c842ac8c030002358415c81b502ca05ac2a04a05895223c414f49e994b6163c4ca8d470a090dbe65d8c7d06de11324efcde111b237944718930932311a4729497d98f218ca4b8ca671406277a0caccc9032924a63f38448919b1d94433ca0311991e1e53283d7140914d66438e6b0ef224a45c988ed1c92117472c853483ff282443341f983fe07e2339c673147d1c5e0a2871687d30fa43c345cd8b9a1f82433c76311be219a497cbf112e224ba4bbcdab16de25c63e08b968b9b054c2e6433386660cd453846839ba227344638683105d25b613e8b1480ab015453144118f4610424afc0831b9504460888b7081b3032c55f80d891ff1e8c47f494f8fce11224a6ce4911d124d66cc89231b462cca47cca5f1b062952208c4111cd623e2498c8ed176624164a28c870f4639ac47fc44911f31de43f343879bee0e1a22ec45d12bd23ae22e8e5c9107220c4af48e991063972471cdeb1bf923666f489348f231e4448248a191f2241244dc79111fd002e00588fe913323e447f47a39d361e8a407ce9b11d51f9e74d88e88fa33a743d147859d3a23a239eca2514cd1c2e008800d117a2abc44646fd820a253a0b9c73302e51b9e39a894c8dc7369415c41d7830e075a370c931113102f643480bc8d97004c56046ab8dfa299a34ec7890fcd1a5e6ff8a5c8cfb377c52f466f92fa297a03ec07d14b5193e3818dac81fb1454651408581fa0212312cc6514b9186e68a8a5c8ba71b8452e45cf903a22822d9cdcd14c9168e083873c8b0f043456f45298a2e16ca253c30312d10d463738a5c83cb079452d43478aea1892175c2eb14c902c60ce80b084770f7411d4313832e226a14cc5af11c5098e30d890e833b1dbc5ec4063860e018a0adcb2f12d905264178c9280ab015453240d9833a327a04eca5f1b0625c202aca5900aa026c04e808101b2016c0ad814914ce24547328b4682b7297c0ad8a5f08c209e403586930d41056e5338915104e39946cb40d981361bcc2bc80d91cde056c31d863918d2299c4cd87851835056e1b2809b02b6036404e808106ca0c1456b86a3053d056e53389150f7a209c1a7414986ca0c1456b86a3053d036604e80810136297c06c863b0c6e18e45338b831aa61d8c46f8a35132a1f6a06cc0d912c2015403583050d26354c732842b197d036653389150f7a209c6cb409d80aa027402d80d900f62f4206cc1e1013b027406c8149060e056c52f86f3093a23620adc3ef12c2359c1e4414987de18f404e80d90292297c379849d11b105266cb8e1f079103661b2809b028e0504237834f14ce2074371409d80aa0c147384055813a00bc52d8149013a036402a8a5881b3299c50185a280ab296c02a8b07026a097a02ac763013a27b40a48a5b0c5e1bcc2bc879d00aa098c4c183471cde0ae423b84f509c619ac34e8b531896126c47288dd0a51015652d8149013a297c0ad85790de627b402f83ef072e16ac6d9815101b201520adc15b127a19ba04eca5b013a29641b28c75192e2f4a04eca5906ca052452d87d1060a129c14c8a5b0f3a0d940a487d1060a1a8c3b18a091b2e0d4404e88a716da1d0c59a409d94b618bc0a4809d0fa2129c1828d9712c20d94351876313ba165434982d9127a0c4a14cca5f053212e63c0835685331d8c35185271322260c2bc8a5b0c5e12e43f582a50e160a6459a827d0c9d0d4645188cd19090c4e0a48a5b0fa21e741b283050c5e2d8c51583130e862cd20a4ca590291056e3b1862f177a129c04d8a0906d225846cb8351101e0c44187856b18b6265467a87dd0b0e31ec52286a102b6054c2bc85d2854b296c50489d10d950a664f189e9131505260a4809b0532299c48a882714750a660a4809b1835036609180d88293296c5e981490532296464b429994b62f4c2538a92829322ac50e88a51446296c5e9889f115e297c0a489770826139c52c414994be2f4c3b18a5902920f54568808113b905265048a5f17a6026c4b086b70e4e05242b581690d2505265048bd30d6e13d43b18a690e461e74379862f0292297c4b583e10af21bcc1b4862f00be0fbc34b85ab0e1617ec0a884b91302173a0a4c08109720a643ed828b163e0524385867d0d560a923f3c8df0eba1f9a52acd8d1a5e3752515cb671b6d26364608a80879f261c1e74975808e0b22466c4f510b505ce0b988868ff7044419b45cf8af2297c6d985cf110e22144f189e904fa1fec16742a5854a2b222e6c15b0b991fa66d48e128403366460282010205098621d82608fc31f7458d87e08d57146c4cd8c850b6716cc35545c789de171c46647598eb21fa41dd400f8746003a2bfcd8314be36643e0857e8cdf15e43178b670de627b4408879d16da37644e284e30cde0eca4b8cd8d1a5d25be1ba836113f21dfc52f428595860a12044c5850111001e003857c81d703ac1aa496d8572268c35546258b0e1892100cd1d03ee080458841f983f211aa497cbf112e232da2abcc170aae3052032c06512ea29ca142c4b3050a0b122e3cc050b8d243e6cc8d7b121d247e24f82cc8b8f03ac2e348bf9b1e368446644019b4610020fbcce703ee3392088c10f0222)) (q (ReplayFast.packedGroup 6 0x21cc0c0431593aa22fc6ea8de511c62ecc2338b931ce6390c103417780de16ac5318a5b0e22191c0bb42a19c9623aa108cdf1062a0122103ce4911d605ac19d88fe830319d41f941658b561be46cd8a5f02ca3184563849d130624fc5f685fd1632348c2b785c50c2218542cc82b90e2a136425982c50eae1d1c314893710f20eea025c06f14c638cc0258193060a36bc1cb8d3b0f4a10e42198a59036a04ec11d81808097012c52c41819c820d4c08ec66707d60f42025c04b030a01bc2268a62809701bc7198a630096304c4a1818104a22b3c12c8a5f158e318452d8a030b5623244868bc1130612742cc85bb0572288450d84b309ea128c34682690542047425486131352130c2aa8206823b0b140d484cf11ce158a025c06f1c66298c6cd86f9089a01ec127825d02ca0fdc1178827060623c41ae8b2110820bac11283e107ae1c946c98c29085e10dc0258a03132a23cc3b18c90809704745c8811700960aec19a83bd088d05962d586f91b36297c6308ac71306127449f85fd1b262c642b786110c2a166415c8b2f09b20b1425987570e8e1ea447888d71196156420b855f193605944328a21149a21e4108444d8b56296c388864702ed06d652d890d1406191c38885ab0df2297c6308ac70b76166415c86b309ea23c4267406f94ca296453181b500de2c1c52d840394ba299c0c989fd1a0201ec1d08b20836b01bc52e8a670326264a037c1b500de298c52c844d14b62974127818508062992226ca5d159e2c1a208c0f10aae0cda0abc1570a910cee1488e6a820720146388c8317de0cec08187771b0a15d430789831c4906d652c806f14ba298c0da8a6506c202bc208844d030a093c30d807b042e374c2d7814d16421ad423782790b4e0cba226c1b500de29745318a65103a237c63c8a5b160e2434501844d029a052c23785a505b201b42b3875d03222da2226ca5d14c606d452d8a030822207463c844d031a064c42388ab0b0d11360378a5d14c606d45328a5b160e0bac057821b048a0f5c208822f18f211341828454889b265452d8a03160e207446f836106b20dfc22685ad0d9e1d8c51f88ab089d16b640e8d6f0f12280c4218d6f020e236c4888a3e8b4f207446f899519da27fc71e898114aa020a2d2c14d16422f4400084a7119a0ae22c3c9950b0d115652d899518f21154455858688ab280c40e88df1936210c6b787890eba33cc46d875114d20e9433b866d1236244422a45879406207446f86cf0ec6113c51f4455948e169a227c95b0749113601487a4882323cc5314049907a0cdc0248bf88803117420841b580de06d452c8a6514ba02bc1b0813b0e520fdc10d830301a22a2c22a41b594ca01bc0da83610642296219dcd990802113a190ca5d030a186c03d8e9306ad06d652c8a5b00de29741178dd117de11a465d839113221f1467e8d091986320c63882a7100a188448783611b4e24d43628a631b32354c39480af0f960d5c4738b07070a3a0c1818b210436096412280c9077e301460a844d117e37540da8d8506c239cc721833a836b2b1c52d81b502ee35842d2406f80de29920b5c291110501be52c8a5d02d6304c0b58a5d030a01bc5318c7914be12744c18a5d049e1e0446080af0c361b7c6e985af170e2fe4190456798f22d0a297cc7914be12744c18781118214442ba83218a12145406d416b94b2296c5318a0300de207446f8a5f158e05ac54d8a5d027608ac3c088c10cde02bc128850b14d616fc27a8a311406207452f8ac70f02270415c88ef0ace161c43d8919131905ae52d8a5f00de1e0453188c10cde29744c1849d18f224344fc826f0b3a0ae416285751a46160c28885af0e12296c5bf80af0a1501be52c8a5d00de061452f8a631426093c30d80af0dbe374c2d78983093a2e1c2b7816a80df29640378a5d027608ac52d8a6304a202bc285817714ba02bc2b28a5b14c6297c56388e7036b24342d68a310b3213d42e54177932a23cc1fd406f94b2298c52d890d14be12744c18a5d015e01bc0a6814b08de05dc5018b070f062b0c2ac8c030b320b6427a862910b62c845e8896c82ef298c52d8a5d00de16bc52f849d1306348c29787e302960534237890d09e6300c6b081b480df29740578a6314b6243452f821b04b21f2452e80af043609645318a5b121a297c384806f0b5a05dc561856511ce166427a85ca82ef16b452f849d14c6260c2888a5b121a05dc2dd8ac70b4905de2d6857514be12744c187e3096612a425781771212246c32287df0bda2dfa037c25914ba02bc52d890d14be127458c83210efe1e0c56185650b4a239c2dd8a030b3213d4037432194be260c190849d0a2215d412c8a5b14ba28e456384f309da23a46fc47c98bd206342b288e7158e1f242d68a310b3213d42e547c994b6280c4868a5f093a260c6918a810f062b0c2dd859909ea216c26787c913992a0652f849d1306348c52d890d0a5e28e46b085ba939b1eec16248e9895616922ddc123021e296c501859909e629ac58985ba8fdf1ddc3cb459d921a1672297c4a90a5d1f2e1bf87288a5f297c24e866f0d6a184c3f7852f09851d7e3af84b50ef32654311433b9c061d8c4ff8dd11b320d3c47888271bc229a446c8de511da238c5d988830f4611243f387791cd623a47248b93139a0cec3e588c6926323646e889df1262) (ReplayFast.packedGroup 6 0x80454d8805190631c415386211af602744978a5100de297c602804b1c8a369c49a89770ec627fc4ca8e551016297470180af03722ecc5028a5b199e188c69489b512560dbc73981490a690976479817c840301bc3b189ff132a0124405820104ba237c39189210d6e20d461c816d14fe298a12ec3610642296c4b186228403297c03781b914b62c1c53141e594b606e652e80af145501be024806f03ca354c53181b91b5e296a0f2c0490096298a037c06f0092202c3eb8de117de11a465d8391132233f46d387c51a1224d452e8d991986320c057822f06c207940248a630372012452e806f175a02bc1fb8e8306062c8410d825905d60f844ca858f148a2b920f2ca5b19a200d403d8185049e304c12e82170c360c8466c8c530dbe31c42d7814d164235ec4bb8709044a2014153846f17a225a449389d506b222fc1bf892f077e294453189d91ce609bc6c28e4308a608046eb8de51b02241428783b915620792100ccbb054e2754668820114b509be3c089830e9638145fc8a79096506e65f2890d01b7159c6428cd680df0124531804b94be1d2c4c18bd48093299452c804914ce298c025806f03162c1c52d406f94c6012c037804914ce036c6a9842b060a04463b188df1242265420e841b14161cd45fb8cb10b162df40be8a69074a366c6208ae9190a2e8c16c803d1799012e0248a6700de036c6a9851b009604440c6818b14b61c4415741118092299c06d8d5300de012c081ca67072e10ac20d812f0dae0c2452d8a0b0e22237c28d85ab18f223241578b95171e1d74679866514d219dc551860a81b701bc52f8a630206146c460878101b5040e6e8846919760e444c8804b19f6369c6f0804914ce01bc52f830518c210ac5318e030ec6040c0c58e7100f635cc5838bf7179a16140568a05107a39cc66a4103932a299c2158a5b1a8e1c44583899b13260e5c0c6842107f60ec42dc40658ec601944a3404b94b201bc0248a6714c6012c6a981931c66237c0818a670326264c583410394b62c3c12789431242366c3b1899511be299c0c989fd1ae61cd45fb806582fa162c5be404b94ce064c2158a5f060a281c20e8d5d07420e8c5058b99160e1d8c52d8bf7182623c437c849d13061aec14f404994ca01bc531804b022209bc02488f3132a34e446f881d08be0ff46588a5912421d8c4ff8361156201944ca8a5b030a2f7c14e80031b36310431583df167d01965128c6b132a33b414e83a509521e243f085fd0e9e1bc448e404994b209bc52d807b1b5e00d465d89911986334466c833519f6314c025806f1a7236146c68111144a146c46f881d06c2374423483910f8a36ec487889b08b224d43628de111b2298c40286f90b5631e40dc85d30c4a39cc15c8c8511de1c5438680010ea2236c458827d118a22d4032804907be336c52582c8809309f46028d991b42320c5f78c711b36040c02485c7118e29446ea8de51b020e1c233840111d6390c724433594b209bc025833514b6298c3c5806f0f1217f46d787bc866b09bc52d811100de012c5318daf00f61ef452d8a250a36304c63c85ab0df2366c40e88df116222d446281850ca617f447780010eba1d4446d8b2104fa0bac1f08dfb058a29a450589f113f6045c33a8c5f0ba2127c461426f80de2f0c025411180de012c69c8a5e81b7297c37c85ab093a260c74480db04de291c2ff404b80de298c65d8991198611a41c887c51136012c6e88b0714b633446dd803519b2116449a8a590d8a0c5452f8d8506c2354c088899511e629645838a5b13fe1d8c7198c1306ae23c46cd882702f9044667d8c531b3236346d08dd1121e37841488e551c06390c73989310222277a18ac99511e632c422f895914b22c1c52d87631b52318456385990bfa1fa459784d9058a12cc6cd84a909321f7460988e511ba1bc44198a1b0aa61afc103c61f098506065c9818082cb297c6308ac70bfa1be42d5849d130624fc2b78b2f1c26166426c86b30e8e18a41ba835714b1012e0378a63009605941038daf14b6191c18a8a5f158e05da103c165062a29646f0804b040e00d45318cbb066a3344025806f14be31845318ac70bfa05da19ace731ba211a41c8899119f6369c3e28d09126a1b142bf88d91c06330c66c8c53013a37546f288e31766119c0c08dd119f62fbc4c88cc319b2314c04e8dd51bca320c3418b9308223014382431587be0d8452c82eb06ae04f409b846e842306cc34a420780de297c6308a63158e17f40bb8a5a8303390c10341778e221be44868b2f0a0d05960378a630df216ac52c81651b5e354c52d87110c8e29b40da416594c601bc0258e731bc237442348cbb0722264467d8da70f8a342449a86c51986320c63882a7100a188448788d914b216ac37c8d9b1c0636640bb816506c20d5c413821114a22ecc233818111e22fb42e2871113aa22fc6ea8de51726390c10341819ba211a465d839113221f1467d8d091986320c63882a7100a18844878de114a2369c49a86c511b22ecc2338a6300de39cc6cc81810e22275445f8dd51bca2e4c721820683033744531806f190631c41538cbb1322330c67d88050c4211a41c887c51a12243c6f08da7126a1b1446c85ab0df2366c6cc85c50a2e144c18a88ef0b56191c5c58a031192243443d8a2114360ae44e7875d14d2216c0ef82c50d0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9262d78aea844f0a4453141cb8496297a076c07314be072c52c82bb14c601cc52c8383060a03b431d8e65049103b652f80731d4229640e58a65060a090407683811c661a9c09d820d06c6089a076ca650396296452f8073060a0e0c25085c9041e1bd46338c570c7203b40b38d45091a26ec2498c1f091e32e422281a50be6260432c85f90bc231742bb8735058a10643ad8c4c8577284c7508a62844f0f641134241884a10d420e42278482089c538424b8932289c3ff87b0849332cc57d8c56846b297438886e48397298c0398a5f0396298c52d8c3d160d072e3818e0a82ff137c2d0412d9a7e238a088cde111b103ce085812c80e701cc201811114ca30f41cb81e1020503b61c189fd1cce159206bc9bb1b3d01ce0768a6501ae296403989fd07460e8440a854b1416297c531876311e226545a685f70a4d03b6532811101ae04d452c807313fa0e8c1d088150a9608ec182842b0806297c531820f07ea116c5ce83d9079a0d6c0768457160e296a076c1c700da20dc24f815f1861035e52c8a6500e627f41d183a1102a152c088823b060a10ac2018a5f00920e0c107845b173a0d6c076807b086a10ec5e689b300a60f6406b888d08ae03cc24f8547038d03b652d8b0714c501ce5328111060a29642018a5f14c601cc076831507f22992076cd3914bd01ce532811104760c142158a590806297c5318049070601cc52f8d39080501ce4db834d06fa02a4056869315fe26ac70b83f107ce092c21a8c2914e2071c11a81cb049201cc38d81091a86344415d817f01d9092e4798a5b0822188c39f824b16c110466a389bb070d102e30785750b561762204c22b1c6620fa201c11114ca2a6c52c43fd932e32c20b2ca5d05462a3c024411182ca264c1fe8a6502ca0c144fe83a107460442200ca5f130618a4284873f1c0104462a58a0b13fa1cd437c8a6314be12742d58b19080216ac37c820f02220dd46b88a588803040c4ca85df0ec62d32088ca5f13061274016874702210ff60b28a6513260c145318a5907fa2c1c52d43fd8856297420d8e6907d70e841d183fc82cb0fac52f8a631a720c140b243eb94ca0c1452e8a59015e298c52f8983093a2a44024845b19660fac6d78d01049e07fc2d78dd3000223cc4ff8511051215bc69b802c87d7298c52c8a9114b6297402486a7060a32cc52f8983093a0fac27c85af1a461e0463c896f0b3a26321f5c3eb14c50cee5188c3b06750ff659083fb94ba2e6452143eb94be27fc479828911821e043378ced03ca0b121e8c7090df2241a1dfca5d17322a3a1dec46f06c20d621dcc653104a211a19cc98712d5099e3c0834c841b0dfc133420b94b60ae45c785890da1024e039820d0672024a0fbc7310ff5072e0f781ca81e332ec60280cb1986336452c8bef03ee314c2028005041603c43cb43b182f6131a0fbc0cb19862fbc66c8c53080a07dc3f7439f944a0e0c2b2438794b6191c52d87110fe50dbe0c98992867716ac2d7821a866b0a8c52c428b851629ca151c0af07061592133c35b06b107fe0c2807b1642186a097c383102a1592088c2670f5101fe0578b82803f320c19a401d94b6093c0c2801d003e2e44553807e80df36ac5b782ef1595012652c804900de04bc5318111020629740978c4f0441044658389950b1e017c088406f94c601bc53380490096354a097c10300de299452d84028223201c0ff8a091a15040e0248a630096040c088804914c6366c2d58b0700de299c5328397025e2c1c4ca876300be163c504833b152e20241518980825f2c1c533818b025d040e5318111160e01bc5338a65072e29641b78d53188e040a1b7ca63022201bc5338a65160e0e5c0cc89ab132e0f7c43f836f0d42000419d436f960e299c1cb818b0642102a19dcb070e22017c32183fa822304440378a6714b6062c5328b0e86430f7c56d411180de298c5338a5b031629941908a6708560c14088432180de299c6a98a588187030c26b406f809201bc0258a6284e33074204844284df00c469a406f80de09bc52c82711786354a138c26f14062964024806f1016191c388833b009209bc037880d06422b3c631899704e10c86024826f00de20343238711055e145c1908a6286771be42d588c914da298c6cd8bad145223c2190c9d9100509c66d4858f1d1e0404282426f94b20124037826f0ca6194419d880b137a0c840378049067609bc58586530ca2202c1388d5286430c8452f435d91ca00221a9c5ab0c490cee531804900de09bc585839e866b31c44028ea28643384c3ae85a284e3146c45d827084df09bc4798a6284df0124037826f066a298c02583211aa50cd60248bbd14c50c8628d8a25139109be52d8a65009201bc5318321031636bc405870d0e2a26544ff8c3f08be286c4aa86bf082a09bc46e843e864301245de8a62859322fc6ea426f901609641fe8b390e9a09a2110c4a90b1e181c10085af1b2908064ca858f0b0107964ca88f3196106e669982b88293052c6e740b594ba053405a821a8287088452e406f94ca2964024880b14ba01bc6d489ff0402064c11f81491aa6237c45d8723124220ec37682b90a2a297452d824f11be1d8c4ff8995015e374c531814304b9052603782011b52297c0a488df12421bb40f241499bc201243eb8d9917de11a465d839113221f1467e8d091986) (ReplayFast.packedGroup 6 0x1c182818b14b6007c38880d514c6063452f8a5918c20d5c1ba80f10206078424e86f9055e144c20040f1841e0aba016c0d5003e298c003818d14be299c0168ac702ed00b60038a5b030e299400f802d0206298c5338a5f062a035456380f114b2299409a81e11332044417540f1893a1be44c185ab0a2203c468c85c4805b001c52d8187003e298c0c68a59005a297c53389ff11e60a241c18ac70fd226543b181e50a26209426c845f09660b143e3871d025e242c24c8303191100b60168a59063e2992016ca590706001c52d8187003e298c52f8d9b093a1be44c1840b0b5604bc107830318ce13a401681a90eb103560038193003e298c0c28a5f01aa040c5338215042629640c78a6503220c544fb8399106e0bac0b081b481ab085452c8bfa803f299400f80d500910606533824b108d007e52c8007031a298c52e8193030a296c0c08a6503222adc5488a67140620745328a5d14be237c5638b0707da0d6c52f88c10f0219bc53389d3139e2cac4238a1f003e0b0c2d789c1150612742ce87e286b71ba425b8a19143e1cd41618c7f16421dc413e8164858729941f68a5f0f02297405788c118e612743e780310f7e2d5c53485831319007e52f87810e1e15f400f41818302297452c82a28303012452c8a9114c903565488a58800f001c532401f9abe297a003c0d5003e001c5338d3914bd007e00f8a6282bb02bc2b2411f93a625fc22040f3822603ca088c07b023e096c5e8883700a205743d7409d8b921632037ca6713fe23cc4ec880b0e39007e52c80d50b56297c37c800714ce007c6308ac70bfa0274388835b02ee29b4081806f04a6250c0da409d94b6007c0258dd1000e299c52f80d51ce62b1c3e08d991bc229642d588050df2102c4c1849d1c062fbc234806f19f630141618b2f089615bc2ec86130bbe20f46418991032a356468489230afe1b140888a511766119c0c08de51baa02741d38705182e1ddc29289388587296c6308a67158e17f42d586f9093a171412c836301e20b0c4ed85790c9e176c22584290b32285c26f872708f211d2161c10300f6336c09a82eb1332058441b40f19c2a2c642f2810280df035452f800714ce304c12785ab0df2127470a8b190206185c18a807b028a047c1f7817100a22f444fb401f94b203542d586f9000e299c1c1801f0e22191c5368564803f297c0038a6701aa29642d586f91c060a8c10785c5003e0c7c1b1401f81aa001c53385ab0df2171467d8cd114b6378452f840b093a360c2348c711b3638545df8b1901e220f465d887d1ab217946c680351a12007c6788b331ce631f403782c30f3e249c5288bb308ce1be452f840b1b3620f46f0804b1ba237546f2818086c7299c4ff88f30b561be46308ac70bfa36a43f489950b32136422f871d191a244c2ec431f87060fb42b289ab015202b45e841418282373a15dca5d0292140c579859484972cac374416586062ed206aca6514c6297c0b288c10f0219bc4c1800714ce0aec06a831f14c6297c125898302ca1e0472687bf093a23042e0867d11be001c533881d14ba14bc38487010e0e157c534898d1a4616bc59885e8863f01245488a58857723cc4ff8ced13021a1c2c2898c82cb035452e8a59015e0594532424b94ca2974115813b120e29620cec19d19b1072e381857908f1035652f8a631d422974532813b14b208ac483407394ce276c60c400794be298c039800704962844532834d0ece2c3a003c07304961bd40038a5f14c6072c51089b5135a286c56381d101aa29941b183051ce103563f4876309be035457b41cb93fa298c0e5836314ca297c03983050942092c18f8a590ec61cd41d183a1102a281447882bb1c3a06c40bd8d7310b90aee63085c905760b143bf8a3505121d6463484df109e2164251431f86c6299452f8a6300e60c1425081cb04962fb42898a590b92281451a883d0576048c358800704961b7467d8d8314c6297c039830509422c1c66884690f220ffc2898517133617244f98dd114b2265428d8e0315f636d46f08081132233147398cd4839727f4531807304960d8c532800714be0c1425085c91d4229641c18c67153a1bd439a83a3074232946b888151156227c4528d4503960df416282891416107418f8d4f0d2626cc16b8ab9111a0ae424f817e86fb38740d883b086c7298c52d8b07049601cc52d8a6314be0d6c4c9424b94c601cc52f8ea114b22a6c53240d58aa62932003c24b14be3184003807301aa001c039824b14be0d8c53140d59b5227fc2cc80d514c50d8e532835b060a39c452d435b958e318425e85991996384a133ca5b09e61a6c346424b94ca297c0398a631d422a6c52c40ed9412163c3888e28800f2994039824b0dea297c531830518c23a841ae85c914b2264c5838a5b0482001c3bf84b9158631a4597837506b6137c6c4878d149a150437b8e33027639043c9855304ce22141c287350cce0f2a003c0ed14c6297c039824b14ca29644c9835d0ec627f46b983a307422fdc71b881512ae156c47886f7053e19942a985f30bba001a1a6c9950ec632c42c2873515762fda15dc9950ec635dc2e48c6108620b1415d875911ea266c42a884b18d22cbc50b42bb932a1d8c6bb843113020b1457b88530eb1092609d82488497298c52f80731d42092c3be8a588497298c52d8b071325)) (q (ReplayFast.packedGroup 6 0x321409f8a33045a2d5a06fc1a900c6163c4ca85af08ee29940a5814d14ce1104265836508de299c50086350d9e116c3b186a3103a11946428a1912a62f2c3f284bf0515033667e8c5309c211c2062c3791c72037a042c0c5018101f64138a3a80c7296c14f806314ca31dc52c406380c60a7c1b286a714b1018e53284fd053e0904531808514b6298c2bc85c9033e0c1410b84bd132a16ac0528d3b155a239c52c80630ec608341c2898502a60d345be89fd0e6a0e841d1869302fa2c845c285bd0076282c11484ad019a2ae403e87250fba0bdc166408594be15e42d586f309a202140d085c9060a26540528c1b155a1e04473899f09ae147c2464241853e09041b286a714b1090614f84fd04820a7c27e80a51a763994531424194be068418284cb014a306c556878111ce090214fc4fd14ce02941bb891514c509063b189ff132a35842cc83a4842f090453341538c2612a45fe87e11cda054a050c0a50a6228ec5938401104e0c0c473829f0b9612b43938a5908e6085c05044fd94b61c4c52c44f7829605340528b3689df11bc56b43e594ca0f5c1f283d287fb31b453d8de11c320bcc15483fc89c31c4c667429b9406237c40e875709c2219c642428b85360a2a274c673146513863ab8b6a82a7054c2eb417782ee299226bc085094512de2d5862f0e22111c25b440991be265452d8a111a8e1fe42c78a7d190a3a3c2798c81081112de2c784b6899f0a4404640df9992037c3898a588937126c3da44c39ab60d0a25eca67033e2c3a25bca610c39099e52d84f304ce2f8468b44a396fa136c2464493810a1232243c71314b111de387867888eb1a641168b56882b163c50188df1c1226543b186cf0c0e12d420a438f94b2296c34d84f304ce0e3c54a44719b72320c63888051ab6310a1fecbb311da0ff2232c6cf1c1212d20d4c1a914b1040e0818a6688b7299c40e86cf1c122bf20d4ca6500aa0514546410393b6040a05fca67140606a2050c0bf014111562c2895b0c1e15da227c80b1bb90dd6532813b06e911363b084108897299c320882510f5111e4ad8c248263237c3b1813f0262137c642412b825617320bbc3ed02ed110e52e822b0276241a1fecc8711060ff2010c021106d00b653388f314b60e1c50086470b6e00b2198c279066110d61df8de514a223b45c98d81044f253411343fd811a0ff44944227844e10d2220c719098110e637a8bce886b117421a44379b0a069a21ac3f5011a253a219c51b14ca191c512823f01b9030e5c780c3057110c637c8497135e14fc4d144298e6a23cc5034159828a0562212cc79082d1086643808c882f299411f8c20880b299411f8c268017332400543e9800e29941eb83e8868700dc1a18e5108090bce528812d0fae0bca1bec37d025a3794232400991c2002220ac29d12a5055e28d84df103e2a22098c1310fba054c0ab441194d237b2205c8df124107e66d18a7a8227296c235811303f207aa18eca6311760c7439941a790ea069a204cca1058903ae0038bef059203ac5b842c99b320b2205ec61f0179100e5b88da3034d0bce6e88b70808718ac17980428563291c6f182c4855337841e74271806e09c206acb8f01a9083e15482b1041d041e08081070ebd100600686ca876b36e42d883b487fb39ac407408d9cd602321fccd8f19e10fde73987d087eb39cc3d143e79b5623621e7c92511b10efe36288d8877336ac49343818e4232da1bec4ef1bad0b0e64282c2823b047453242bb85762992076c62f01d90dd60c2840883ff07fc52e431786d20c5a1b1c3ed07f90d6e1dc8a66829305245324335860a1aaa18fc0111c3503f632080fc810b0404042400f802e003a18ac45912690b966848da712690b0e3a982b9058a13cc67942b5861a39a2152c9971355035606a82b8851312a43ee424b88ee2cbc270421594ce273c4f8884284270f3c27b415b990a056a107c487116a22c20f2ca6507be26cc17541e194ce208c47d871c81e3012452e814507de0f241cc80f0803b29740578217029a11c200cc019003906d638185790e563a840038337107a0bb45fc8573130e247a059c0b31d05036e4868be501b506a6533863519dd059613c816482c3209c40e83f681b303644c840f182c20122029c05301e22dca0bbcbd11a4d058652e8a65028a1da41df40f1856a0b9200fc703093a23040bf4007800e03c40c58a5f02c2007c630809d14c503c60b08a5f003e03c46a38ac30b92298a078c16114b6297c0788711003e2844003818d0ff21d8c4ca82a50cca35dc42a80ed0eb2298a0b0c00714ba064c52e8161030a001a0b0ca6314be03c400f8a5b14ce280c52e8a59015e001c0c68267022104be52f8781131904465018763132a23cc2c78a051c6903c6532801f0222297437a80f1000e083c2d58e3a82230444531801f1d42297a088c0f1027613e4003819f14b62c1c531410394ce23cc5dc40f194c603c4533801f13b6001c0c688f313fe12da078c0f114ce001c19a818d003e083c62b8a2111e61bd452f811f13b6245404e88270926296427483830cd2319c6d88c0a81e329741518a58805b23cc51284b703021bf427e401f800e0634531801f005a03c452d8bd30326146c38882ae81e3297c016801f000e062c69c8a6681ab16242cb402d800e00b40c58a5b14c62c1c0168a65072e) (ReplayFast.packedGroup 6 0x33144148d091ab23a846c28b33036a0a443958cd1100a0bbc0c5842b1cc2347c57f8abb083639546f0843b061a0c2c07a8d9119060a9c0538b5907720c4c6028354804b0a7c52e8a2515da0b740d5800714ca292472a8cfb17de11a4638876f198a20a468489eb1ab2296c5318ea11b0a2ccc2d581b505222504381872b19a22014177818b1bc2009409081230eee0b841d083a31c86301418080a716b20ee402b8c8306aa35cc18942e1853e27ac52d8a5d144a06ac215818b15fe2aec20d882111be28b435b402593d6296c53281ab0316001c5248a631d4229742d589410e061cac170834114162c5c4b38025059a0b9c176862b03ce16444ca86e686831c0c52e85ab0e5626043b18af686430c14692405794ca051c02b43139bc2361443a8e1905e606546f28b711ba2201c56642e194ca0f4c55d836310590b765318ea114ba16ac4a087030e5600ae39a83d3035627ac52d8a6311ea29240c5842b1576106c4108c790ec6237c17082dd069a1adc5fb8c9d14d20b3416287270b220964015800517b50bde3818a5d0b561cac1468ae3056232743ad85db12910a7e52c81ab00fe001a0d5ca6714c623cc14f8a5d03562c147158a5883570a7c0d58a5914ba0a8a0d5ca5914c601cc52d829f0206299c4ff88f313b6112c0c68a6514ba110c127865f0cb619743308a19143e207453188f313fe115417b85af14621b4c0d58e8500021d845cc86ef15ee154c2a48545092e222c14e42f794c6115431f8a19143e207447989ff0e560bdc3958a6308aa20744ed88f313fe154c4598887068225ec18981b10a9e15343a04313858a2a9439d8c3703710bde17b85490a8a1244449888b0dc6113461342f79a6e22a444e876108222d8214fca67000e18ec5318103122a0c241b0835714b10a2e52c82410136306a141c09b18350906120800b13d6296a120ca6504822962133ce3f14b9073e36b823900ea10ac0e74241992e237c03587810136002c52e840b140a26543b1824114c617242518a411302161462686e71b15090628f8a6304671724246422984c632646ab419588a60652113ce191a420e020e7cc0d0212073c189408b94ca297c350808b13ad07f652e8a670c7628945b3822903f901ae035822714ce209c0058a5d122a298a114c51f16b5089e035830483d30c845324195928a36040ca41a994ca0e8c38f41a1932a296c2c787110c5e1b442748009944600220cfca5b0b9226542c787110c5e2744204840b11be351c3b18a0900be2df415c8c85027e1d447144195990e0fdc0ca406b801629740358a5b0e2218bc52f819f06d20d3c5f48ac4833f002c03589eb14b5065604687850891054e5998d09160e065206fc5b7134903362bc89eb14ba1bcc4088cd30b9227b44ca840b0ec60ae46348c9d09c60ecc23c825903161c9c58481e91bce07b2035ca5914be35fc5328a5f00d6365c52c406b819a22ac0058a5d019a28945768a6714c601ac52f88df0ec6002c52e89950fb6298c1b985ab0de615e456285e101be002c52e8763132a2b1446f87db0be6298c09f840b0b922df413e811109b626043738c4d1b15037e230828d0bae261c4ba40cd94ca297c06f8a67019a037c531806b001629742e489950b561bcc469894110661d8c453851f16da07ec3a185e108c20a342eb89871a350446205899b0f5501ae0058a5d0b9218e4642818d14ce297c4ca837314b2026c03583590ec6239c3cd87db16fa31a425689fd0e861a4c5ba803b078a0d7a06fc0df0222002c52e863b14c623cc4ed8c2c8223033452f40df8016297431d857114c503366a98a58818b069c6908b7080fb207403e406391ce237c4a5400b94b2018c533800b192d018e52c80a500160ddc0318a6311e602fc64b400b80c6002c2238a628017018c5318b0714c6018c532800b02760294118850b159e017c52f80c514ce296463b8a63132a163c5048a970d16256427982c5140903160318a010c6a002c5678a5f14c6017c4ca858f14ca04ec05282310a162a5c4ac8e291409002e0d480630016298c46489950b561c445308a090c5e163c7148123096e017c685400b8ec6018c0d48a59132a002c0528365060a2f5c06684b91ac21f940628c1b0fda1fac4ca85af01be30944b283e302a60f1a06fc6cf0ec628244ca877310362df431988f714c503363b180631412265400580a514be34ec367840b019a16a45be8c8514c6111c3b940cd80c6029452f8d3b0d9e28240d4858f0c0e298c583805f088e18c416140c5940a28244ca858f1486099c4cf844714c5002e0d48063001616ac388858f07e6185410084ab132a19ec5308a671402114446480ed0b32028453384510b321c4431a80c5019a288424540cd95fa144c4e540c594ce18d459682830dba2e2425a40a191ba308a005c0630352320c6388379100a38e4005869f19fa03146848459126a296460280cd01be028406f819e814336646bd81a114be1f046c18a7b1c3237841e787631c06018c2c78a67140218d453280a5140a0bcc5d9846701420e3c08882331c8a0ff41138e55045225c423a892d09660b1424087448453297c3e08063014a37445b88de5172620f434c822d16ad06860318a6712c6323c41380bf14c5067e27b8a6482a71c6425d40df81be018c53384cb132a163c5008635014a1b3c3b188df0536))) (q (q (ReplayFast.packedGroup 6 0x1c0c0538a6300ae029c531800f0326007c20588df0ec629942e48e651b36067c5be8b0f069a27f46b9829d1c6d015e0c98941132a102c46f876300ae132c20b840511e6276c09884df01fa19ac0e58a590e4e04e45f14057832629944fe83a103fe2962015c01f132a102c46f876314ca28245bd8447160e266c1cb897d1c5e1e241d2400f8e06029c531801f132a237c3b18a65028a1c5c5838a5b049a003c053801f14c6299438b8b0714b609340c9834d028a265420588df0ec617246cd80811d4a00ac5be82c50fb606bc135843f00c1003e573859b0376003c02b89ff103a132c098825c80af299452c83fb01560e84746402b80ae2994531871701021c0c46f802b015a201c275886f076102b6531842b00ae043c09081931c6629940a288df000e3a7c11181af037a1d8c05687890f1601846428c691336282c4d08a690b2220840f683290e4e220459140ad94c6299400f87170102237c3b187db0a5202b44cd86e1126625cc5be40618f161e2463481eb00c216443938cdf02ae0ae2056ca65032638cc0a288df0e2e020474f8223037a25043b189dd000e0f2439a830506c231cc0b940a793d6296c0fe801f014e37440668a62814f11a4638876f198a226c414801f19f6342418a870314ca07f44a08a5d0b561cac4f58cd114b635944028d9914c6390c1488ea11b0a31b40568c83054e029c53d8263055203d4090883d180a03ac0968113032a39540c58b0e81eb298c52e870314ca07f44a085ab0e5627ac52d80091aca265446f87631302053c07a839700be2c3c0c68cad055e287438685f30bc22a5c58c828d13ea127c4c38db31cf222ac46a40f5803e102c52e8a630b922df44f58a5b1aca07f418280f50f1203b20a7c01f132a102c46f87630aba1f6c4558d06822737846f240f5930226543b18a65193a17cc62686e7073903b64ca88f50ea2388a056c01f081629742e48b7d0e0607f44a085ab0e5627ac52d8d65132a02a42ae815b015a29742d581fd003e2654205876314ca157464e85f50bca1b9c19c828c815b31a426c40a994ca0204054818d161d02a653285fb03ba0202015ca090f3a13cc679815a803f296400f800714ba01fc0d5402587d6297200fc1ab003e001c6a98a58803f007c091810f0242146c01281ab005629640768a5b06ea099c31b8a63033a03d2015c02b14b206ac03f800680572fbc2348c710ede331444d801f0a3a361467d83ff0242043c41e81230eee146c37a80250356001c53282ef060a0d84054851b003e015c01281ab082600ac2fd85ab0c4902a66418a5904ce08d44028c5510520a9c5ce863d14b6334468183a714c6301405680a91caa054c1aa8b590522390c3498875044e26c4154831280af207c26d402b8a3600940d5800700ae225452c85290055015e00f84e50a3600940d58007029e2964015cdd900020c8200fc00714ca007c1ef851b0dea00940d58c3d00ae16ac00f802b06ea296202bca5b0ff2351c2c78a090dd618bc38884390d2215a414c87610ce100ae01286f50a3606ac6568267088a298c31b863914b2001c61e8a6503520c1407a832102ce00ac1d08279052a17e42f98abb169900ae60f848c803f06ac00f8a5900fe001a00fc1ab0a361bd401285ab0dd6296c6568a6512821cac52c826718aa18dc31c8a63161e007c4c0802b14ca001c1d083a3064100ae55d805713362b8c4c3802a804b06ac5328007004a044c52e8cc106d9044e0d58113000e354c52c411382262bb437a84e502f5067637a84e5118232e4251417b912e227c4528545036205ec2634113800e06ac0898d5314b1044e01281ab14ca296454d8a630dea296401281ab022606d42db80f5118206720dac02503562bb437a80f51182123c0ce411394b2009400381ab035206d40dc8735022626aa0dcc025035630f44ca8cb0836b06ac012800714b206a40da8735022626aa0dac2c50eb606ac01280070b921bd452c81a9036a230470887a70f2a1e84269817f0ea60eec16b808308da0d8454c8279064106d601280f50355067624c817f0465044e003832105be129a07ac00714ca06a4182836106420e8416889aa804b00940d580071aa6296200fc01f0925009652c800714ca06ac0128e4309f2395414f8cfb17de11a4638876f198a20a468489eb1ab229745128a5b14c63a846c28b330b5606d42e4829112821c0c66888051446287457682ef031600d46f080f502420b8c0918777180a06746298b59077206e41f083db16760a34571849f0c2218545be862709b6266c15c831d1ba219fc52881951bca069c1aa8c8311be1d0c12d8261087e0d8408982ce8373001c53281ab07960e841d1832081eb0a7c4f58a5b14ca297451281ab0316009427c8a630b92250438185ab0e562874576898101ea0f841468ae305622df43ad81b90e6a38dc4f7888513ea198c61b82af04ca09642f18ca6837329742d581ab12821c0c39582b10eb626040c58c0f15fe2aec3b688f505ed03d60d5800714ca25043818a5d0b561cac4f58a5b14c626040c584f91d420f3416e83cb132e0d8c41683a1074631741628a0b0b2200144b381e7001a07c40f9862b08d60bf202bc82d15ee183c3b081b8804b001c53280251c8606ac4a0829f14ba16ac1f08703144a27ac52d8a631b260f141eb83db19f62fbc2348c710ede) (ReplayFast.packedGroup 6 0x306c13e8770803302bc182836906b2365c6bf8a63032608b400c8075060a298c5838d97032603d418280af06d20d645318b0706fe0e146cb837b032608b41eb80f701f22e9c06d82bd004903de5318b0706dd03d607a87131786128207aca63160e0dbc057830506d20d64531893d160e0e5c43f8193188a365c7178d7f099203dc473890d07a60a6c4cb8af5058a13cc5358cf30c9a159a00cca5b0e26062463b86b900020e8471080fb003203d413a804100e903ee6b48e2f11ce1d8c2058c2f0832282c5fb8a690b0a366c51440f981c6109c014842281ef2a0c46485af16ed03d652d843d022d03be4cb859481db21ac240885510ae1ce414440cd94ca00740078007019a0514024807f14b103360038361001e299400e81931ae60c1453180cd07420e8c5d58d3b06b2228c07680490f0e2964106893b04a605641c286b7175e1c9c0fa84f50f3a28d2076c007003a01fc52c40cd800e0074066807f14b10336532801d001e064c4fe800706c235cc1828a6300921d8c58f8bd707d2296405780cd1aa60834129835902c2088c35b83850e2e2ebc393868103e903ae07c80e701de090c68940cd832627fc531800f000e02bc06680eb1156225445688a316a2274c03f876300922c7c26082530e2e389c2a98dd315f20972075c0071aa503360038d530326003c00380cd127619443298c84819b012403f4087810e03dc07d8a708197299c4158653108d02fe6ab8cb5193207e2056c7c505c902ae53389d9102e2f1200fc01f001d02a60658c83100a130a053ce0d14b902060728371018101ce4c7897b05fd018665d85b1072236e43e28c8318e220146ad827080bb30146dc4057980a356a02ac2590e221b7a012c3651669007e005805514b900761828a6514ba00742d5801f03a21be42e2871114b639c200fca5d0df2299400e8397003e264c17c818d00431a5c52d401d8042007452e805714b2298c0018d9b0049015e02b8304804b003c0248025000e29940d483df14c623cc1b08d25074209e468884a70b56385c4d583cb05aa0e1c169818b00b9015e003805700422074003836114c623cc4ff8a630ec62654604817c80af354c52c4025800e06a4532800718b232ba010c00f003a01245318b0714b6062c532800713fa0e841d1832114b100765318a65000e297400e8a59004a00bc11f89d90042354a015c119090500965318763004a28247404025860a007452c80071aa6297446f8a631022201c45d851b14b6062c3b186af1ae627f4012843f14d21cd42188839106a36f2010ca631c1230ba00ec021000e29646a9801d060a0d8452e87631812382402b802b0865015e40e88668043296452d8025000e299452c8d53003a20745588a5d1a723824182836118121d8c53188f313fe1be4015823f0bfa30bc1b3805714b6096c0fa807b03160c14003836114ca0e841d1840f0d261f0c40a8021102607bc106862d070a1c9405d4057963e31ec22f817d122604aa012c007004a1922015ca5d000e354c512801f10620c142098d2500020ae42d585d2803b297400e801f800e2fb428d8d3a803b298c00e8a090ec63a0200ec42b060a29940038a5d14c6296c357818b197e282c39a83a1074629646a9807b04b6009440a88bd106e2f343b1856111e2127c16b801d1036207c452889116fa268c06e8543034a1e3c0db81551999007652e8a6314d20d346cd882c801f00740078a65003e29740038a6300be00ac5338a59015e0c7c0b081ff017e296a015c00f000e354c52c401d801e299400f8a5d000e298c5838a5b030a296400e861a803f296400f800f000e0d841ab8309122a298a00fc007001e354c52c400f94ca003c00f8bed0a36297452c813b1536050c52d807314c5007e0078a6500c2003c5328081001e015c5318193003e2994719802b12862964127819e81032a6c52c406194ce359409d822b00c2007c205809d14c50186030818d120e2962030c10314c5015e00f899514ba1bd452c80a914c6007c02b806114ba1bd44ca85c90262102c5be8d6514ca1d8c04084db0c72260405386e7189a062c36b4081803e297437a89950b9204c42058b7d14b235940038a65001e0f7c46f8763146a08cc08882b906c209f4000808101da29a45058cab12cd02a652d8d471ac608d42da8a1d026228d40d040a78bd617cc1a8408194ca001c58781a303c9018652e86f5003e26542e4813108162df4004800f11be1d8c5328a930fb61f842ae81fb1a0e31a426f84db143a224c0bf8545093e0a5c5d187f7058a180c30c89e303a9015e52e86f5003e26543b1805714ba1bd46b2801f132a102c00788df0ec6299453185c916fa04c405487db0aba07ec6ed8c6909b61b9c2f785f506a1015e52d8d471ac616d42f881fa8057064c0078a651c66250c1298a58804b2994003807b1a91003e0078057003e003c28d8a5d0a2a10940128a5b0056298a02bca6709960184533881d0a36297452c851517da007c0c2824f15621b7c0d78057174201cc531406194b601cc53140258a362974215819314b2299467f82b5004a05340a5846d0835015e40e89ff132a102c46f8763190a14142c283a4801f007c4ca800f14ce20744ff840b11be1d8c5318103184e196c3c484550749003e0538a630056296c53180a7003e29940078b7b160e109425e400f803e)) (q (ReplayFast.packedGroup 6 0x206c01589bb14b61c446cf409f86460302036c06d14ce20744ff86b680db027c06b813d14c603840368079160e264a036c09f01ae006403685af0e221be4222406d813e1484504806d19e62e3a036ca5901ae316404f806d0d1216246798b6c81c3035c04f8711144a191c12440d794c6027c06b8b0707be0baa06bc0e1005a296404d809f0e22006452f83050856325c55688e7160e0e5c73880ef141a33cc0e08ae914d6207c06b402980520e72070c0e1013e0634583899281c3027c00c8647144a1c4428d89c4814704f40518a9e813f296c0c58d73013e208435b409f94b2296c036c02d048200ac40386b68057026c11c802b06ca0382027c3dd150d00ae1b2804e8007298c0018a5b0056299c036889f013e03a403c88a5005a005452c8a671412007c3b1807507122da415940e9826a120c2b585b319d216542c880ea813f00b402d8a5880f30054550406d8056299c036881b103e006400181e314b501b60158a670a3601b41ea8a5f15aa0f544608a5e80db000c5838a5a805734e452c8a5f07be00b41b48045016e08e409a809b186a05d40b1810b008201d2001ca63000606340c587bc8007298c09a806904be000c00f823b005a0d9403a8a6314ae08e40378049060a2cf421586af0056115c01c80a3018203a45564003805a007c11c83650ec6298c46f8135060a35cc215804f000601b404f80a30d2600ac58f881d04b901b61b28075047200fc52c40698ec600b453387bd103a382432886530bfa2d743a18460809320445128e091a79010e5338a2501ee299a015c01f0472299c0218bcd0d2600aa021ca6700d20c4404f81690392076420e402d800e298c00e804307be299c40e8e0911e627fc38e8a25019622243d589110ec600b409a83aa808700b45488a58805b001c1ef802d00f200745338d39001e01240038a63003a010c0b28bd314b6336c3de818d14ce27fc40e88f3144a210c397836107be195c55a862b038e01b44d982b31952296203cca5d02760f32021ca63003a2f4c52d800f0f7a063453389ff103a23cc51288430e5e2acc4e9800706c2194c328851b001201241ef8043020235143b08657156a38c43e38af70c5601e2021ca63003a1ef45338e090bf9007600c801c805b043c531802d021e298c00c8a670f7a094452c402d803a299c3de802d1c1217f2016c00f00920fb44cb810f14c600b43de818d14ce20744ff88f3144a210c3978ab313a6001c1b0823b0ca6194428d800907e20f7c0808d450ec22ad471880430f8e2bdc03cc709038e31bc2a980791385043e0078049000e2974115813b14b2241c654818f1c0d040e60880b9064d03ee0c98a67031a061407d818081fb273c53340fb9406296a07cc81d14cd03de40e8df481bf10ac03687d312be0ca205ec5af0b5617a2010c18d0326062c010401581ea03dc06f8011002a03d4533869301ee29745118a1d01f202f40c581ce81bf007453340bd8022005453386931356298c05e83ed160e296a05eca67061e237c008801514ce1a4c32483df1372298c02289ab132e00041ce8a0b1cae201c05e8011002a299c34989ab132e0e7450588df100e037c008801514ce1a4c4d5899707be26e4324839d1416298c00080fb087a296c6308711171e29da06fcae910de218205ec0fd06d20b2c05e843d087e1d8c5a68c411af902f640388df14b61c4406f8b8f14ee28a425481030c0a02f413441038e2213d42cf860081fb282c533886f145a09a207dc011002a299c349801709061e0440389ab132e1d8c1ce8a0b169a16143b940f98022005407a8a670d2603dc52e89ab002e00044b38c0d14c6282c0c68abd01fa2f7407d80f881fb000407a8011002a299c34980f714ba26ac52f8a0b01fa296c4cb8a5d144628741f0897912d626e4388860906a203e457488df09e61a3453586a9035a00c410281b3111e0bea07eca5b0616265c00b8711160e26641d7809504fa03f452d871114be1e0446f8a23143a13cc535868d111e1eca07ecae914ee2d540e040fb9a8e26ea07cc99714b61c4430483ed04da13b46a3858f165213cc53a40f781ea006453340f5944a03d40038a5d14c62b3c52c8375160e296a07aca2514ba08f400580750462298c09d80170022296404c8143150a294c12b8a5b06ca11bc1ac820d007e2c1c064839905d60a3c08e8ba7085e08240af81c281d7265c67a40cd801e012200cc01914b101fe299853716310066182801914ca001c06680af19ee064c531800f1a7601fc1b08d7308521d8c403804918121c8c53481451276094c41c883510763a145788def1301033600c819314ca001c531800f015e0c1469d807f06c208bc6b98763041a01246048359028a094c1c28523044a097c3c38a71019a224442d8727160e07d2066c01914ca003c003807f009205140c982530a4608940578305041a0d841ac8385045e24ec5318d3b0f0e29c412f8e8518121d8c2148d73019a03d400c8a65001e001c03f8049028a064c49d80af1a761e1c37c82531d0a0c141b08c090ec635cc215899713c22c7c5e483a101d6127c15e8df30a8103ae0a280af06c20d64117883718a201b45b48b4b01d6173a07ac13f0df2298c3ed817d12a2207440f898112b6085c0d28a5b024e1e74161401994ca03d45318019009503d600c8a5f14c6260c18280af004a) (ReplayFast.packedGroup 6 0x299a07ac90d14cd03be5f28a6681db140453340eb96fe299a074c4cd14cd039e2cc8a6681cb131453340e39202299a070cb2514cd037e4128a6681bb193453340d78ca6299a06ac8f314cd034e4e98a66818723f453340b99436299a052ca2114cd027e5858a66812b287c53340919432299a045c90314cd02263288a6680cb264c533808900ca01ac0458a6306f60da43b18995160e296c4fe873507420e8c18b8b4514b2102c1bf83851af200ec2158d73042e01d45a682370b160f5c5be82cb188205f2045ca67060901964fe808b14ce0e5c4ca83a107462794531873506d2282c206824706b2013447383c314b236d425480648117299c1828a67083a10aa044c6ad00c5021e0378a6281070484092808880930074024828314b1012640e801914ba289400e8a6303a20124704836500ea370c3a185fd01ba16ac2e940798ca6136203bccfb180a02a2017cd4d15ed009652e86470e22101a00fca67010e00bc52d8a6310a2000c46f801f100e01dc017802514be01e44b08a5880f3299c52d8d7914b101de1ce896b0f6e10fc51683e110d616ac6cd82b0803f007c5338087005e296c0c5802514be0dec1b48e21085601d44fe854b042e0cac1d1843b168a039c11b8787028e35e452c402f805e2c1c531402f804a297c5338077005e13c44c9407792c22962017ca67100e021c1cb839d087a296c0128a5f06d210ac03a89930332065c52c8961163a0cc418d8871012a1d945e540258f02021c5338851009a237c3b18a631a8a022c012802f116e01dc0c58a5b03be21b403c40258116299c4288003010e00941b2842b00ea09f419580831c420afc16086d913ca02440cc883714b102466b986b70e4e1c2c3ba8bcc8107298c4c18d450ec6237c3c08a67095e02440c58a5b0d9e1e740ef848d1346020c24a82e90a7a195203bca630e96260c3b18077013e09544ad85750e6a211204fc9830966126c3a4409194ce27f46b987350e6e1c8a045c08714ce201c012842b00ea0d9419580b904fa21440018a631a8a207c4d188a51122260c3b188df0f02006402680910e6a0e841d18dbf13ca2ab4073808b1a8a207c4d186f91719022e52d818b0d5e085c6b9809f0876007c0c5807508560dec11b86f90f0e22f40b480df03b2022a04fc319095e0a042598083050e0b8c19f833c812309f4533842b130625ac65f82bf14b60ba43ce8b7c81170dac0a8408794ce0c1203cc7630c1a288c50e878111be1b3c504879d03be268c15c86b710d204a451e8347131501b65418414809b013453380190a362972026ca6300da296c0268179031a2fac00186470c9629741168bf3043a1b7c2d782591506280c29585190d6a23bc161407794d235ca036ca590a361c4a034c5fd14cd0136026806914b6280c53380190a362972034c51b090d013e21583051416362c5068a5a809b22bc453804d0302298a026c0190a362972016c82f06f9000e0268a6300062974016813b0032299c5ff8a5b1406029467c8b41030203d4053807500562a7a026c00314ba006440e8a66805700e411683651a962e9a014c2390216367421681c48007000c52c401594be118405b83df008a09e4166872d0566013408481cc800701b4393802d013601a45338019048208e4015806900521cbc0488015009e16ac001404f805a299c120823914b6062c027802d0482296c0c58311068a08e404d8a9f1d322ae405b808b081a01da027c4830ad6075c20f402b86ca0c141c48aad085601d43e9802b14b613d40198bcd0566063403c80010d8500ce09e8039018e2a7a001c06914ce005403684f500061c440168241068a013c18783490122298c74580290e5e026c39380330b1e12b42e1838b0ad60a92019c0a30066034c241856b1542039416d8109083e04442c983d9010d00560488a63005200b40348a670136035c0368727000605a400a8735072e0e841d1869306962a7c25689950b56030c4ca84ad13ce299c4e38a0b1962237c5168b010ec61c8c3ee87fd013e1f6a061cd6d14b5027e59c80ec802b00b40348a6700da1c9c04d816914c600a43978d69197e12144ce8a5b002a01a4533802d032e024404d800115420d2c54f84ad01de157200ac01509ea26ea00ac00314b61c440348a67005a02445318e8b0032005452d810501fe027c531401596da101c44b88ab002a01e44d58c7b0d420b5c4cb8a0f01861af2048c02914c600b4397806914ce006404d806d0e4e16bc09e8c5902d226cc3498001002a32fc4ce8a5b0122234428f809f93360352014ca6300d2299c0148015005a01b4393809b01c605a44d980d7112e22ac04f80e100f21a4c4fe40e380d2299c18240e195722a7a04fce8b00ea08e404d8a5f016e0f7c1b48045035230d4165884900820bc404f8ad9132a200204fcaa909cd00a6016806914ce08e404d80290a361832014ca5f016e0da404f80e301ca11ec070802d00d2299c1bd839703d20f9401440e1848208e45838a5b00ea062c37f409f805a297c2308045013d01a6034804914c501a6512802d00da01a400c8241060a0094015827d14b6191c27a88d101c223bc53140e194b6191c51288d10f560434361406980d2298a06bc81d01ae063453380e113263372070c821005a29641208a5b100e00aa06bc02d14b201b40b7881d14ce090400c8821100e)))) (q (q (q (ReplayFast.packedGroup 6 0x21e0048086835f002421a4029801200a2065c0090195010e004804282070024081406d801201b4533402580120092055c009015505be004816e80fb002403e41ad80120a6c53341ab8012085206dc00901b506a600481e082c300240b0411f8012047c533418180120602037c00900dd058e004816282bf00240af41a580120d6a0adc00902b5041e00481068347002451f8a6682af00240ab4155801205520a9c00902a5009e0048026834300243e3414f8012053a0a3c009028d067e004881914cd04fe004813e8273002409c4135801204d2098c009026106760048e7c8253002409441278012049a0cdc0090f79022e004808a82430024090411d8012047208bc009022d044e004811283330024581411180120442011c0090045064e0048c2c8317002438e417d801233b4533410d8012043207bc00901ed03d600480f482db00245de40ef801203ba076c00901d903ae00480ea82d700247434159801229fa0a1c0091ad504de004857b14cd04ae0048c9481d3002407440e78012039a034c00900d104660048e7481f3002407c410b801213ea06ec00901b9035e00480d681fb002407e40d580120352069c00901a5030e00480c2820300245e340f1801221ea06cc009109902e600480b8814b0024052409f8012027a04ac0090129024600480908163002439e40898012022201ec981007900de602800914ca001c01b8a59001e32ec53180d517de02c4004855714c6305c60a85511302001c0078cbb01aa12c40788cd1145e36e45df87631cbe2bda058c0b101b231c451783df19a204041e682eb0ec6265c0a1410194ca001c09e81371aa103c62ab8a63182e30542a889810b1e00f60048a6301aa12c410c4037801229640078cbb14c6042c004803d0aae298c60b8a59182a15444c0800f197600dc0018a64806f31c45df8805145e00dc6688d5b17a6320c0048a5d030a096c53281450b1e298c06a810101e21d8c0ac410b94b6333c5e98a2f1b722a4453241018012298c06a84b114ca0cb415d8686807b003c65d8a6517de02c40018c70807300e401e800681ff2ccc5ac811a805b378401640e39976296c6688035021502a67198cfa80cb1be458c404f905e0162016c2f303ee2942010cd9914be360c3e08a7b02d9007e4a6816b099e012200ec2a1011900664ca8e968013299452c801914ba007408c824100ca360c67d8cbb003e320c1c98003100a31c41bc8e39105234240718d9918da026c6d38b3314be1e043e08305155a378408d88e70ec6199460280a91ab629ec70c816d00120e5c5318e43160e114c52d89d5005a04aa004c119003a006452e800900ca297c215804d060a040402780ff031a008452d86fb0ef50466182801d06ca0d5c52c4065823201945838a6280cb296c0c580650326296208cc42b060a0064738811914b6063438885ab02fa1be41a8417d9aa629620b4c13509aa2cbc2fa82ae824b26540be411b9bc205a2038c07114b5030603a8373018102767218bb308a601ae72a8a631c860a44092400b8236298c035800b14ba318404e4197840e21da0b6ce1905e505a61dc83e70fae398a0b3c6a31ac105766e88de1077d015e6388056821f296c66884dc821728bc0b340e1830e0572038c711041500a6035823900ea297c1b98045013600fc03880410c56042c014810f0386038465e41678f322014694415d95ba1cb2082c5d51a66246c371405f8b0a1d8c4ad8bf700be2a5a072ca630ec600745de815d01ca05740b38a63003a01bc52e8a65020a05144ca85af175212c43b184ab0ed62fd2072c16902da03920b4c16714c600740378a5d14ca04140a28995019a16bc5d484b102d2059c531801d132a2ef45d484b101aa1d8c0db895312b60a720b4c2b919c21f5417a8bb082bb2964531801d00de297447388df02b9059e52c801d14c601bc52e8a65020a05142d7813b0d6a26543dd8bbd031a09640578dd2820b298c00e8bbd031a01bc0828a5914ba2a3430d80af0442296a082ca63003a01bc52e8007020a239c46f8a590e520d82082c105090200743b18168820b2994531801d01aa15d44ad8c4913c20bac0824125928a1084024402980ea00a4533412385560ab410740f1801e03c206fc22d033501e606f851300f2299a08dc28b001d0126024816707e9025e091811b024a239c5144033812e00ca081c0750206299a0cac35314b9064e64b801c832308b45d3406580ca0072065c73d0195038e64b801c8117022c444402381c6008a0c4c00b173d05fe0c88b9a818b0314164417d89522e92024c049089105ee181872c82f329745908bf28017002c007406b80d6003a0bac00f197611a41c841738522298a024c7e700921e12032c04900c9007e024801e804b0094533416f9406299a03ec07d14cd05a62278a6682cf01241fb40db81b6299a0b0c16114cd058e19d8a6682bf0e7c533415b8b76299a083c10714cd05663bc8a6682af1674533415593d2299a0a9c86714cd054645c8a66829f2b1c53341478ba6299a0a1c62314cd04fe5af8a66827338f453341359b52299a098c7b914cd04ae0248a36825330e453341279c56299a090c32714cd04767168a66823301246ae4117975a299a089c47f14cd04465558a66821f3674533410d96ca299a082c45f14cd040602489fc81ff012465f40f79856) (ReplayFast.packedGroup 6 0x8bc1b98075013208b452d801d00ce001c5328053003a297c11783730132296c13d8a630d9201c4013814b08de0ef419780bb070a2c1c19983c5051e09145f34071800e09ec0298a65045e0dcc03a8099045a2fcc038821b031e0914199832f064a11bc217803b010229c2033c47b0082064401d8a6300e6001c53280530006296c53180f505c616bc0a58e0708de06b40338c79148e2c8403f800101da0ae2039cbf300e2086c053818d048a0c0c13c83a9041a04845838a7117760f92038c0070132095c10d406d9c121b3c0d1406b800e014c0b580f910c501863f88b2080b3296c388810b02de1a3c27a807080a7296c0298a5d02161c442d58aea80a7298c02980f514b5014e0038a5914ba026c0af802e8093001c1f7896102823542021c00710be21740b586a2807b001c0088017166d00be52d810b02de1c446a3858f024a383c01784ab01ce0ae408c81a304062bbc16287cd04fe1d52017c007132a049438884ff01060a1452f806300fa09ac09c401d803a066c531401d800e29940268a590216296c06b8089190a00bc0348a65000202c403d80370256237c4588089005e04ac53180d7028602c40d5801d0246001c2d58a6301621be429d88c5032a2c6438a8674806f1ae4003402f8a42035c0448c85169d00760018a64801f201465d8cfb00ae2752004c0c500b2231c22e8463003a0122003c037005e003c52e8a6514b22a440668127001202bc003836100d605945ce8a5b060e2c8410d825900d900de0078a5d14ca296454880cd070600241f680070b5e26fc175814907320eb4692805308dd00be532800f14ba296454880cd0545003e0038a5906c2003c01780b106ad00be53180d5036229940d2835d005e03e4001851b0086022c7048c850356034c08681230df216ac48b8675020900be52c800f000e0d841ab400f9bc2298c06a81b102d6062c602800f197605d444c8763132a00dc6418991019a1f1405f8c7100c2366c37c85ab054e116401789530b1e038c3528073132a298c0d8805f1b3620f42d586f9100a31c40438dd114b202c404f815f1c0602a45368e43007a176c1fc8b190452127421b81ae80e71d8c0d8899514c603540b5818b006e033405f8d9b0b561be4017895301a603f40c0835d00e619d42ed85dd11ba308c53481be80e702343b181b1132a298c06a816b031600dc06680bf1b3616ac37c802f12a6017c06980fd14b2035c0d280cb0a2601e405282a30a0e0b1438685db014201cc539408d932a021c01b80cd017e298c09f81b100be366c41e8dd11bc2003c65d8175113226443e28c0500c211646418c71054e1d8c06a816b031616ac37c802f12a6163c07186a5052620146998b19057212746c28e430cfe2944229808d08fa1f643ea8411026102360d88a63132a017c41e8de1010e37440b986c70be633ec01e81a71bca36044418049011a25345c98e0311be05f434e40738fea01ca05fc303060e00245328007136604f40bb4037860e00240038a59006e04cc569403794ca0c1c18188bd00120fbc4ca876314c603540d8816b031629646cd86f90b5600bc4a9858f0bbe296c58c849f18a220dc5e882130ddd00be0d88a63132a017c3b180d301fa242c489829d1a1e1752004c037001e32ec0ba889914c603540d880e50ec604d44ca819f1ba22bdc08e805f14b633442b6895d0eee00d460e845903661a94035800901ae04a47018161017e378401780f30daa0a4c04e8a510cfe065c6c2402f8362298c3b180e5033e296c03581291c0600bc0078cbb02ea22642b68035006e307422c8cd1132a047402f877703661a946e88c05000e2fbc0668ce305de31f41fc82290236027408f812c832f053c7094161800e04a452c836106ad04a63b18a63033e296c035800901ae265406a81b101f238240d08128817f298c0d880d50ec62bdc0cf8a5b00d6002404f83351226242c069816b06ba255c4ca805f1b3616ac14e8d0d071901ae003836114ca296452e8a91015e03340ff8303173900260078cbb02ea22643b18a63033e15b452d8035006e307422c8cd10362265408e805f0eee06cc35280e50336380c05f815d00d600bc05f876314c6067c52d80350012058405f8a630362265408e805f0eee03543b18af712ba067c6688a5b180a003c65d8bef19c61e5c63880f30daa35020b0cc7d023d0026531819b0ec6067c52d8cd10362265408e805f0eee06cc0078035006e05d42b68c1d01ca37446028a59197603545f7812d005a243c004867e80d72ecc233806a805f1d8c531819f14b6001c52c80d5036233ec054837502c223c46cd802e823f1d8c531819f14b633440d88995023a017c3bb81b301aa2bdc4aa813510ea361408f814f1c26069403c80a509660b146f08553093212a40cb8a50817f298c0cd8763033e296c66881b1132a047402f87770366003c01a803702ea15b460e80e51ba2301452c8cbb01aa2fbc05f890f0cfe0fe4004c2a31b0a33ec0a78c7d0012338a096c40307f208a409641b3801e00d46028a59006e32ec5f78c530f3233ec3cb837518e104f652c8a65027a001a07fc0ff11d900f6602800f1976298c5f782a71702275460b8c150aae163c2a8803c827b04f4654417d81f206c40be8dc082d315b41c88c050b610026004816880f3002403c41b1801212c20a8c00902a1)) (q (ReplayFast.packedGroup 6 0x1f1468480ad1bc237440878263007e20f400881af1906003c164404189e6010a01fc0311b36298a01dc031001600040038017013601d41b2809f0472004c01f8a6305b6061c0848111039a03540d880b701e205ac0b380e6807300ac0b44013800e000411c807500f6004a01ac03114c6027c0b6403380621c440b7800d0b1e060c10840318002001c3898a58805f00d4000402b801632ea013c0171b3100760b5846f02f604440c540198b6a022457540178006001c52c838301361592009c003000e026c01e8365056600cc2b240119bc20a4c4878005000637847218a51035e027402488f8801b298c4ca858f01aa003452e816f152e04944c0400d94ca001c001800114b212940a680de800b380c001c001000e00743898a5880032964003805314ca004c04c80050002300401e4001800e001402980130132296c00082590e222f9c01e4001800e296c2c78763132a014c00082f1013201ac0b780eb0402000c2548a97053a23c2002ca63000e296c0088a650026003401d800100a601ac116816f030201d41b28b270066010452f8983093a0014583814d04a62a441f7811500a21b0436d8e9502e10016003805314ca004c11682a314b60044006803b029a026428580f5005e0012009c00700a600040358a65003a005c178809914b605bc46f82210ec60a74036400594b605bc2c780d5044226547078d0a800300045324003840212ac08c4001800201ac52d816f14c6056400380050032004c52d8053013208b40018d97060629bc02a800102de01ac4a58097022e042c05385af07810066531800101b6296a00bc00700a602640a282530435004e003805300ce2a44181801d191d0016000804b14c5000e008800d14b600ec0008005000e014c0a682d70132296c116850b000605bc0e0811700d609a443582c501d2162400982eb07c2297c46784990c521d2c5314013800e014c0a6801105ae0264035822d14b605bc2de806310b61d7412582b9043e03bc068894a800b296c27a801105ae0034000803b14c601ac52d816f020202ac06180f08007296c0838135149e04da000ca63000e009c0298099000223042968a65007a14ec52d814f000a037401d800d00050016003802700a6026400088c1029e14e4296803d0a7601ac52d8b7900060b5c07a82b88007001c0298099045a296c53780bd091203d415c4001800e0064002847b002e009c029807514ca026452d83650322013400180470786004c0008a631306055c015812e8027001c029800508f601d41b28191008e299400c801d0026005c0138a5b0062003401d800700a6026452d822d029a142c026806b14b605bc3c088df02a2024404a850d14d61eb413784b28063001c1b2807501320acc2378be702fe033c1ac402b9a46160c0b14019800e2994035805314b605bc4318303060e298c01d8181000e296c532805310c60c0c183803b14c62c84002847b00ea0d940c88047164e239c00b8027013201ac116816f0a1629ac00c8a6f007200c47274019800e296c0b7805314ca0264431830706062c841168b2711ce298c285806b007629ac5838027029e001423d807506ca0644023801702f2088c17586c10db600641f087a9154a00c403c802a8077001c0c6810b02f100c60038a5b00a600140b7806b154a009c4c18099045a11ec03a83650322011c523803114b603d4013814f00d60b5c15c876302a500c653780bd07a2174200cca5b01720294630803100b10016013800500a601ac00c80fb14c50066003805314ca02641168019007601ac52d819914c500ee00985e9029a00ec02681508077001c04c803d00e50066003805300d608b452d86df0332298a002c0270076001c531800514ca014c04c822d14b6015400c801d02161b0436e86db029e2c1c038806b00a6296c0b7813b0d6623c45354071844600ac16d80790d660f0c0ad4019800e014c1b28a6314ca0264035822d14b605bc00984430bd216bc0a68983093a11bc6918c0700e223c400c4079800e0e6c16d8053013208b452d80551aea16440758e128057001c0298099007a01d40358a5b02de23c453586b300e600ac0514073800e01d423782b3142a033c0bf4071800e13ba01dc00700a606340138a65013208b452d803b05ae05342858a63029e03d415c84f509d900ee531800700a629bc04c803d031e063403a800704ee29941b2846f011e040c5dd82728013341468e8008802f009c003837300a601d45328099045a01c400e80170b7a00ec04280b4802f001c0298a6500e200740098099077a01cc5314013800e004c00b818f02f101ce0038053003a296c07a804d00d6239c1a48b070786053c15c82d902a62f443b2896914de05e2038c00700a629941b98075013208b418f856501662c8402080a714de31840aa822305d6032416381908083001c1b9807514ca02641168070804f001c029807514ca02641168a5f06e6009c2b28041000a02dc038800700a6299418f80b31642029c531800700a6299452d816f021602642b288e700d606643668a6b0db61b045838a4700922c644648bb68083001c532805314be009c18f80b3164202642b2838506e61f2c1178075045a296c23d8041032200ec5378d2d14c6088c58380cf17a20f940498a7080e316f401d80c680cf001c4b08c00804f001c0298a5f14ca) (ReplayFast.packedGroup 4 0x40038a65134e009467d8003021e007452c80010016001c018807b14ca2584531800d006608e402280c1002a053c6308ad301aa04d4020401d98e20ada001c007002e00ac0178027000600140008a59004a33444508a65134e33ec01c8d09062a3744131815d003a297c6c28a7b005a012404e401d94c6265400e4041807a0ae200ec03114ca053c06a81b10ec60074020816b0316034c07e8043008e239446e8674808f005c2f38526808700342d5813f007a0ae424a80648083000c0038033147500760038a5900b601040008031000e03540d8801c8083000c0038033147500f601881b1034900ee0018001000e00cc532803d00f61ae2012c02500060004003803300ea299401e803b030a06240e981db00c2262201dc0310b56042c532800d0e222baa012ca65001a009201bc02b000a297c3e08d830f8a0d0c68480ff00690096018816f14c6042c0ce8cbd0286145c0008003000e00c45328a63021605bc65e819d02860b5c39781a914b2037c4dd8024806b009c00b80051a0a0b240968bb3009e007a019c00701362962008c0310b56051c709400d800e00c41b2809f0ec606c4008800d00660102008c0010006001c0158027000a005c005803514b2298c4ca81b100be390c03d809b007a00dc67d8c050b620e4401d8c71056e))) (q (q (ReplayFast.packedGroup 3 0x31c400780770011007e01780270056005c00380010016001400189950362017c0128cd11142320c1c9856d19f6342418a8de100ea37446c1857f18da057460288ed076a043c01088f9006a2ecc6f2800f003e08e437f83b680330004018800714ca003405b8028802b00c4532800d14c6035401e89950362053c6308e1300d22c342c58dc701b10046015802f0016009c00b80050006390c0128cd11142320c1c9856d19f6342418a8dd100ba043c131815d11da298c6f0800f1a0a0b240968de51766007c5c9803f066d000e003800114ca269c0068a630006297c0a780310b563184008806901ee17d400c40038056) (ReplayFast.packedGroup 2 0xe5403a8365006e038416b802302260102004c001000a061c5328012800b00040058007007601d4002801b1cee0042002c017005e002c0158027000a00ec5318e43003e000c06a89950362017c148802519a2228464183930ada33ec68483151bc2374436a8b11052623b400a8d8518da355c5288bb30032)) (q (ReplayFast.packedGroup 1 0x1bc52c8a6301aa390c003802f001600ac0008005031a2994001800d03261cbc6e88025007633ec004801d19060e4c2b68d09001e3344450880500ae) (ReplayFast.packedGroup 0 0x3114c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480008080000000a0006000000004000010086004000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480008080000000a0006000000004000010086004000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480008080000000a0006000000004000010086004000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 74, 85, 86, 91, 100, 122, 157, 158, 173, 175, 207, 215, 231, 234] 0x480008080000000a0006000000004000010086004000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
