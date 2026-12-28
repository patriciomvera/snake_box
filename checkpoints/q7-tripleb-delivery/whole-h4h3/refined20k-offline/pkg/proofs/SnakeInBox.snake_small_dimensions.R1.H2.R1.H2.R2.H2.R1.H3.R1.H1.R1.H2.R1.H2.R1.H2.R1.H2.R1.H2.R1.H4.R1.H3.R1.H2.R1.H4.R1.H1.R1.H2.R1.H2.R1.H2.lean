import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16bed029c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ea1b)) (.fork (leaf 0x1da2f45688d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021f43a83d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bb)) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619431823) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844f89d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xd219422825) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4568a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1578fe)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043f861) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217c2d857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0xde1a433847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c698c3)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61b435863) (leaf 0xce595242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0x20230440841))) (.fork (.fork (leaf 0x101133) (leaf 0x1141dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1568fc)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a625449883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba1542681d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846f8dd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x5a034)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x117195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21a432849) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x173ee02a0)) (leaf 0x1822e45a839)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6789f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844f899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1131c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x12b826))) (.fork (.fork (leaf 0xb215422815) (leaf 0x5)) (.fork (leaf 0x1822c456831) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x2b3)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xce19431823) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da39471865)) (.fork (leaf 0x16a25449815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x2022043c841) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(start h 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1816fb2a8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1a433827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1b432863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b45588d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0x122894))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16ced229c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744688b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de39c53867)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x185703604)) (leaf 0x17a2d45683d)) (.fork (leaf 0xbe15c2781f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x13625449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59833) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742a81d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0x10914b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5602c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2bf)) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a433849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(start h 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742d81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1a432825) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f47c881)) (.fork (leaf 0x1622b454831) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c32863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234467851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043e879) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x154878)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d639c728e3)) (.fork (leaf 0x14224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a29451825) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232463889)) (.fork (leaf 0xee1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc39857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10d1f7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4e899) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa33462845)) (.fork (leaf 0xea1a432825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d639c718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f87d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x19222424809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x153876)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11d80a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1101e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x6604c)) (.fork (leaf 0x16e2d459833) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631461883)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2681d) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c4f85f)) (.fork (leaf 0x10f18d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e434859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7)) (.fork (leaf 0x1622b448831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b7)) (leaf 0x118a2f)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15587a)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xee19c31827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c53867)) (.fork (leaf 0x16e27c4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16c6d129c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2444688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca31461845)) (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1aa34c62895)) (.fork (leaf 0xee1cc33857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d639471863)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f42e83d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x1f22e45a839)) (.fork (leaf 0xc21742a84d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x4f01e)) (.fork (leaf 0x1101b1) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2bd)) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619431843) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21e434867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2e45b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742d855) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca1a432845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4568a9) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619c32863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234467891)) (.fork (leaf 0xf61cc31853) (leaf 0x12789e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17627c4d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c619c31823) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x105175) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11e23445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ce31c53867)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1887092ac)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1101a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744a88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d459895) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846f8d1)) (.fork (leaf 0x11018f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xde1ac3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x10e1e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x5b036)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31823) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469853)) (.fork (leaf 0xf21d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0x121892))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x151872)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4c821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1181c5)) (.fork (leaf 0xda19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x85)) (.fork (leaf 0x1e22c456891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b5)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c619c32863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ca38c52865)) (.fork (leaf 0x16a2744c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce394718a3)) (.fork (leaf 0x16228448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde19c2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xee1bc33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b45288d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd214424809) (leaf 0x114a27)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f86e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2744688b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1722644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x15687c)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e6394718a3)) (.fork (leaf 0x16625449883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x63e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xe61ac33863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2844f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(finish h)⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x1822e45a899)) (.fork (leaf 0xba16c2a84d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0xea1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x106a0b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c460881)) (.fork (leaf 0x1822c456891) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61ec39853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c871) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1548f8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e639c728e3)) (.fork (leaf 0x16224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xd219c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1101f7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b43582b) (leaf 0x122814))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746689d)) (.fork (leaf 0x13623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e891) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca1d434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xee19c2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc778bf)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15787e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842c821) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234467891)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1538f6)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023846e8a1)) (.fork (leaf 0x14224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1101c7)) (.fork (leaf 0xee1bc34867) (leaf 0x11d88a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a631461883)) (.fork (leaf 0xe619c31843) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742d81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1b43284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce324638c3)) (.fork (leaf 0xea19422825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e434839) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x87)) (.fork (leaf 0x1e22c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b9)) (leaf 0x2023045f8bd)) (.fork (leaf 0xd619431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2e45b897) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1558fa)) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17a2744d895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19a31461845)) (.fork (leaf 0x1ca19431845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c718a7)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1dc39857) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45288d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ea217ecb5516be2ef217dc4a9181e12aa17cc93318c224c217bcba110760b4a17acba50f0623fc09682aa85e725f43e1869f0c990bc62638c1509910bbe4b98a1113b50bb64bd816885cb231c56142d983061682166cba510761da416642d5918621ec47e42d3974227bc35286d4859b2e943088adb0f090b26183830102c9025e04b8665175d0b065d884a5095a01e4269816a857f2e9c0ce852d039d0a8e18882a28577067426042b984da300c13342b787ca0f840b542b583ba2e9a159cb3915d62e1a158c83d10862ef2157c93518be24e2156ca4f14a205a2155c945127e05ba0e1c5b50402070c13142a988aa157a153c6d917410a964f389df17790a8e185816485432eac2c280ab04250a7e0a7815102d50a761c8838f02c904fe5d78993027e265a14dc38106fa059214cc3850706059214bc35306b205aa143d05720cd07560ea8e9285030754748427d83aa3a3a13dc1d51d1909e60ea8e8a831306246d94277831236c212dc1891b5d094e0c48dac84a306246d541a383463692127c1a31b45092e0d18da0848f068c6cf4245834636720d3c1a71b1108fe0d38d86847b069c6c24239834e360a11ac1a71b0108c60058d78845b06cc69042218366347a10cc1b31a39085e0d98d1a841f069467f41ab835633ba106c1ab19d906b60d68ce0838b06b466f41a199a207140d08cc28413071465f420793a6319c4eb4205888a05020fec973142227420f7c6b1106107961c5816480e301c40b241d7828a2e8a0eace8700023a220e9cd8b0e7e36320e7c1d9174d072e5d181410066051a0e4c17312ce25fc5d78093011906d65298a5502d106be67b8cf90353198c5d440b58cfa02d45d541a79afa05d46bf41a39b32366c0cfc19f174d066e6da8db7031b06fc5d341899b4e05e46d441359ad2359c69d8bf11a7904a66a881291aa5002e0058d631aa2354c0c3800b036206cc6b181351a223484699800b036606946b181351aca35246a58d3b1a7a34bc68f81c91a1d061e6928bed1a4d04d66a98d511a0e2f84684400b839604d40d98d23036234540d78d05035633d40c681890336068c0d38187001641948318c848017002c6494187830e32820d3c1a71955068e0d18cb88337066c6644189831233620c6c1a919cd04d60d981b1034a06ac0d68d371a7234946938d211a22344c6838d091a0233bc6708135034206346608cc3197a32c406c8cae826b33446658ccd026a06d20e5c1b3036206946a68d4f1a7634f40e38d331a42344c0e4ccff19ee2f6c67c41c79a7a34ec6928be91a4d07160e28cad02e232ba0e2c18d196106d63778ba28367345c0bb8d18836306940d78d02834b06c40d981a5034206346698cd5199a33046618cbd1962032465741b3835a338a0d8c1ab19e106be0d781ad035233920d7c1ab19e506b666d800319b906ae674817319d506a60c481a519ad06260cd8189198d066e0d1819b196d068e0d381a31951069e0d381a920c6418464141a9801632420d3c187193d06960c481a1198906260cd81891969066e0d1819b194d068e0d181a520c2417c64041a58016323a0d1c187193906860c4818d196506260cd81891949066e0cd81a120be417463f41a1801632320cdc187193506360c48ca3031a066c82d905918f5066e0058c88831b061c64b41898312063482e905b18f906360058c8a831332640c3cb9d1929002e5cc8c8680130024615800a830b0024614800a83070024613800a83030024612800a82f7002460f800a800f0024604800a800b00145e6800682f300145e5800682ef00145e48006800700145e38006800300045e2800282eb00045e1800282e700045e0800282e300045df800282df2e7c5cd8bb882d72e745cc8bb682d32e6c5cf8bb482cb2e645ce8bb282c72e3c005415f96f6002a0aeca29001504fe45c8006827322dc00341379166001a099c871000504c64378002825f21ac001412d8eb6001a095c757000d049e3aa8006824b1d4400341218e9e001a087c74d000d0436345800682171a1c00341098d0a001a083c67f000d041632280028207190c00141018c7e001a07fc63b000d03ee31a800681f318c400340f38c5a001a06ec5f7000503662fa8002819317cc00140c7800e17c400240c5800e17a400240c38006179400040c18006178400040bf8006177c00040bd8006177400040bb8006176c00040b98b92002205bc5c70011027e2e08008813b166c004409b85fa001204cc2f70009022e178800481130ae4000408785620002042c2ad0001020e153800881030a74004407f8366001203ec1b1000901ee0d7800480f306b400240778356001203ac1a9000901ce0d1800480e305ec000406f82ee0002036c0c9000901ae063800480d30314002406781860012032c0c10009017605f800480ab02f4002405181760012026c0b90009012e05b8004809301e4002404780ee0012022c0750009010e0398004808301c4002403580da0012019c06b000900c60348004805f00d4000402d80660002015c031000100a60168000804f00ac000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2b747ff410f821e409c1829024821f043c5d843a7a08e0614824422da09e00248284221841e34d411681dd03623442107c221074e06bc10743a783ba343a0d7ccf7175233e40d7809717410e5e75382eb1d49084e1098baa872b04b40b488d513a10e265d8845305810e165d48b3d07031cf43e841dd9a0e02cc68441d9974e076403981dc869318444f7834886fb2214482436b900e201415542c580020c2416243698ca6195c32c8ba1175e15a420d82c707390b1616282bc86cb1f5c5d443638d2a18142fe435592de1954326434b8d261a540b443398f9e2ea20f2c38703c9087610e8baa81170f4404583d6866f0ba42604317947e29040b443138f0e2e92182cb4f17510c0646b88dd02d1018e0318ba685db134c26a816a85ab035c06d816484cb2ebc44589e512ce2cec4c98bae83c7116c5218bb082bf0b84269813d89962fdc262413b941a285c5de413392fa1adc4e841318caa1b52097c7990f3e2ef2096c97d05d904864658168807325ec01c403d826200e646589d2804b00e45d08ba502e200f40128301174227bc182813a804f1a644ee4025804a008c020802702420522092c69f12fa274a087d025204e0d545a08bae804f043c01380391742100c1b7410f804a008c020813d070a2e9a01dca4d149605a2014cde91bf5009e5d28adb0086009c0208025004600e45d0803d024205c4014803b03c604cc1a58bab174e05245d28125021e040c61d839905aa20ec41f884b10921afc3618265051a0a2c13f87c5143227bc5d38bab062e0dbc0968705175e0db41b983bf08220e540c184130832067c5dd852703bd049601e803b004a00e45d081e313de0d2402180270082008c090817102660d2c5d58ba702922e941898305066e216c41f884b1092099414687c5024a19d41b483170d321b6c3718395033e1d040ef81690a7614f409782f8824b00940118027007200f40218041007604840f1813306962eac5d28ba113de052419b8305109609943e28849107e0c4c42d88c711fe0cfc4a0833b024a057a16acbab174e27bc16a836313de2e9413f83a7062e061434c88c5170e2c3414742d587020ce409888c314321a644ee428f94322772087cbab174e2e9416a810f06c60c9c147839885ab20ec42582670516216c1b2412d97562e9416a81690e5a1d043ff812d0eca1e2218bcb5716c20c5c46388fe86d32e8437386f10db504ce0128023008204840f18149007200ec5d2803d02650d9636186bf06d630cc385413397420c045d089ef026505260a48ba282672e84462869911fe1b5c38682aa826304c409988fc86772d5c19d41e3974a2b6c1b48043004e01040128023007200f40908ba7007605c41c281e306ca0a3c1cc436597422e941b2884117510d965d089ef174e2eac5d28305021e0d8c0d4832702060e6413f83a706fa0d241b78c1d16ae2d84463836511fe05a418b82d510fa21fc0c28b87175e2ec42b783f507390df63ff87ab1751078e011802700862e9c1be828f03c62fdc15a437d808200940118039174200f4090803b174e0e145d2837d10822ea21becba113de0c14513836f13de10f41c4869906f90e565d587ff101e0e5c4638af707290efe4628b9107290e9e388879110d10e665d381e317ee0ad21cbc8c717220e5618b88fe87130aac46388fe86c70d8c5d2438597460a2c0a5438197562e9408783630ffd0df608381090e0d0606808818120250dbe4f7836e86e3300413243698086009c0118ba7033a0a0c0f1435f85060caa1accf4b07ce3d321a5cba7033a0a0c0f140b582962e8a059c0b3016a2e8a19ecf1d1e6505ee7c9817b1f290bd68188358828b2e8c1458144827706d43298ba88243008c013804302422e9c14781e317ee0ad2090c0250046010409e835f14322e9401d8adb00722e840128023004e00f40218041027a2e9c1af80b5027604844f788c711fe247448c833d06d60da41a582ab05ea0dc21b7c8c506490da65d081090d321b5a1a5c10f06960aac462893a8277009401180270086010409e8ba706be04ec0f18bf705690d7e5d38ba3051605121a2c34520750d661a29038863b0d645d742f585060bd209ec35f143a000c0118027007a010c01d803917420d7c18e89ef027a2e9456d8ba7016a231c47f893f06de05bc1b88283051e0dac08782f486cf2e9441d836885af0b5c1b342f5864e04ac17a4371974e078c5fb82b486df196c5d4436d9246246447f436b8d7e1b0c38343698ed2049a1b3c88f1761049e5d28787024e1e121b2cba50eca1cb43c24363825a04ac3c1410f821e2e921b0c6930c990c761af8ba5007200f45d089ef063a0c121afcbdf17450d661d08c0f07450d5e7ed84d71fb90d56812856f204d0d2e487891f11fd0d2647e8c6111f50d1681a8183206d049609287fc867b00e401e8ba5174227bc180830486270c4c5d04121867a2e8a087c10f02421e0a1a1cadb118e1da4561434191ca23a449a433f92862b8447f433d8e0230fc381415f97560c9c3fb815f06772d845de43398f861f040b44305860a2e8219bcba110761a5c36a432d8d3e1b52195c1f904c50c4e4f7831310760b4a0f1c1e3174d0c9e5d5880118ae1fe2192c699064728644ea431d90822ea2086c10d025605ba18bc94112862ef2189cba104ce075c42583058daa30fc36943019082)) (q (ReplayFast.packedGroup 6 0x6ac6ca44f183ba373a277c1dd1b9908b6820822c868b40cc1a2410fa046043a275d021021d10fe80f843e89d3407421f41819ff60602271cff903010fb67fb83ec878f3fd41f642819fe20a0213ecf8304f909ee7c0827a82f73dfc0bd83c71f1905ee0bd8f9a89bf3d3c26ecf3909b33c9425fcf13097b3bf420fcee707d30e5c76942539d46094a125cea10495091e74f824687a73a6c11c439784f20f4c1f48e99072e3aa21f4c3e91d6d0f4e1e98ec483ab39a40ea42179cce085a106ce6504190fae730820884f312ec13c83eb1cbe107c73743eb87d639f225dce49097338d425bce1f096b3824256cdf90893379c128cdd5048b066c6e242359ada07120cdc3bf033609441228d8f1ad608d20cdc19b1b710efe6aa83a79a5234fa0d7ccbd035d0a1e65d81ae845b0a1c11683a7209908b61169054850f0a1c1df83a720950efe11690528303060480783bf200906060c0901887db0fb480683bf20050fb60c0901685030a0480583bf20010a060c0901484fb09f41e38f9084fb05ec7cf427b84f60f1c7c7427b82f63e7212dc25b078e3e2a12dc17b1f31094e129825b072e3ac212dc3e91d7d094e1e98ecc8497092c12983971d5d094e1f48ebc84970f4c7654247848e092c1cb8eac84970fa475d424787a63b2211cc239048e0e5c755424787d23ae211cc3d31d8d07560ea8239083e39da11cc3eb1d09085e1408217083e39d210bc3eb1d05083613e820d083e39ca106c3eb1d01082613d8209083e39c2104c3eb1cfd07760ee825b01aa364c12541dd833636f20e2c1c504a6091c11c8d90838b066c6dd41af842e07740d7820d038a08241f64405944e11245d14363838e0c040b4862506c505f60ba81b9032e05f2172cadb05c90ff659e8bb116862cfc1fe84ac8727160c202436987260da2149cb3d05250d560b98354896705cc057808c896305cc0498379011912be0ba81b7033205f2098cba10d3a04c2255c17306c112a65b18b6716d20aec5d542f382e60bca1ecc3d7182a0f621eac3db17be0f52253c9d3188a276a252cba90fb230e43eb42fb85f62ec2065c1770195128e3ff8baa89431fec5d5449f8faa2ea224ec7d31751126e3fe8baa89331fe45d54007800e21a224bc78d17490e761ce8bae892b060c5bf4493830a171208dc11b1741124636a8ba0891f1b5c5d0448d932a2eba15ec0010579122e4cb8bae891305d40be439b87362eba1cfc39f175d0e861d08bae874b0e945d743a387462eba243c1730119045608a8ba0823f047c5d04117822e2e8208cc1191741047608e8ba0806f05c401b41df83be2e9a17fc00505fd12162568bb0890712a45d84481894e2ec223fc4ab1761076e0ed8ba6842b08545d5421b84362eaa23ec78b174911ee3c28ba488f306145c344778fa22ea223aca611761050e0a18ba2828305045d1446782e6193221ac701174508f63828ba2801300242e5421989b2137c5dd41ad8c2e2e9206ac23d01aa35c46b98d691ace04d410c80d51ae204d46b38d691ae61c545d18d531aae35040d68d2501da349a10ccba102ae2e8c6a88d571a8206b40c3cd250d6a349a06ac4350432354c6a8818704323544233843501aa06b46a18d29042e07740d7820d038a0fb41048cbb17a232f2233c2191aa210d45d08d3d1a8203540d641879a7635040c381ac81ab349406a8d2688bf0f5c15b83e307be07b40f88bba88bb27a4352820688b7163c0ce81a488a303a40728164889f2e8441b8661054d11364e88c6313ad112e5d1829500b60502221c0090b5e172a0a3c14717450fb61f68cce843308646ad410f821e40aa21fc10f205110d610c8d5c835f06bc67d41dd83ba342a219cbab01620a5410944319752201c3ea442b95a22b6419d435b9df20d6c77d44279c62202c719442597522ef41f788090fa9108e0e5816a884300140b5441f9cda06cc73544159c7e39047188e331c4a301470e440b9df2251c77d44078fee2eaa202c2e90995100e0ce84c887fb0b445d743fb9756086c10984c900a20bb2031c0630c4e2e8a1fbca0d13a10df6155837d02dd0fce07585b704dd07860f08ba687e306645d343ef96722cd45de43378cae19643298baf1742106c08b429397622cfc5a18baf05a21292144c33b177a2cd45944231975602c4110c58f0425083e469860911f9071e3b2876b02d106ce14482931756216c5d141b1840608040b241a78eda1dbc0b441a58a760cda0d1c1710bf9062642888030ff9052e5d181d717be052a094c3e307be2eea091c9d518d62742005c3ef07e206240d181ab1b2e069c110820f001606940d881b31af2359c6bd8d25038e048c6938d251ad2359c67b8cf901ea1aec5d0412399fe344c0948d271a4a35a46b38d071a12048c3708ba2825334846878d1f1a6a35240948d5e841f083c6978231026a3512110c231026a08846a48d61001635ea1f8c19b1b810fbe6e18dd0847f066c6df41ab847e0fbc10c8d61035608846a543ef9aee08646ad8d511aa635d46b48bf31acd08660d58d471a8a071c0d6c1a11a5506ae0d0820f1a61068610c83ef07e206ac0d683ed03410fc60d78cfc87df077468643ed87da2e8c665862719990fb6665806319990fae73c80071cf50fa675980051d690f4e76088e31d850f1e1e38ba31f0e11247c243c79f0a289c7c343bf9ffa) (ReplayFast.packedGroup 6 0x74c0d782451c4d13c600584f089c70a1c271410f850e043a275c28709d50fb614383ec878f0a1c1e345198b36146228bc59b0a2d09ee292827a84fb14947b9827c8cdf166c7d546698b363eb2333ca0308f10b5e44682d7175d199634e86a10369198e355897d13a1197e0b281e50cbb0b9c1e84659836e06ec0b24655975e0b4420b83730739193e1358bef04d9193620a8e051c1d1236410881d02dd122e2468c590915192e4b6896f02d119262968199039d191e5d180d3028d19165d78373056e0c7208bcba1083a00fc08b4097812e2ea2184c309061e0592321c7bf175519065d7841b06390eb61d583ad042518fe6b487151acd07165d78f2306b2071231ecbab0b1e067410a463b837a0a0c1354639908211ea31bc1af03a6374c0cd463594222772319c9e513a518c65d38283033a07821adc35b1dda3b3c76c462d8f5a2ea22e4c8351751002e0e98dc30c5a002a2cdcfa114ad074e5d281d317510a1e2cd8ba6835f06bc0d682868b8f171c5d785c88a4b3ddc7ba8525140a2e82317d045045918b60d580d48a7b1aac33a846683e714f42968ac280b307cc02c83988c57178c2b7816a8c530b841f083d48c4f35a40ab8d668c47016c50c8ba288232ea43288430820b106c20840d9820a03640b440e181c2037c4e9461f8d561abc0b4461d92e6186230dc9f10836276230ccb67165106a60d486610745185e5b3859107b518560d4866106390096012804f006d184e296850c895719d4255460d9752201439d83648c172b745d281c71585180e5d3819d127224ec031853d039d17f65d2861115b6071c0934211898e0844265413991fe04e447e412b88ee04ac24f45fb85da0bc2051c0a3011d15d62ba85610abd17e626084c905c201f40b545bf8b7e24122fbc5850abd168614185a08beb0eac1d4813c8be73f3c7f145f19bc607cc6f245ef8326135417845ed9ba60e5a2f5c56b05b117a65d488070cbe068224ecba9107a200c25241c59e563cfc7aa41a197521274623849e826b068409a81c48bcf2cf45d445e59bc61e546f240418236010408b45e3975e02541f2831c8bc3131460984c888fb2e9439b879508f9177e5d180b1028117762c885831651176e7038e0e8bb30a2c13345d785ce13022eac53d174d174e2bc84d109890c6e18d831502c917460fa81f702c9173e05280ca8b9b188c49a45cb8e5e05a213acba9100a09d22e4ce9505ae3a5a292cf750a4a3dda2e3ce95111a3a5a267c4d1099d171657a819d0a7a13040438165005e00ac0e745c39c62207471945c184e609c45dd45ab900616aa2dfcc31120509d65d4827506ca1cdc5d2416d9ad2359c0b3816d02d516f6173813c8b6316c45d1428d851a16ee29c80088b630a2c0a045ab90122ef22d4cf431eb1023e04784868b470a2c2d0c1bd04c5167e155816f114224ea2cecfbf1fa63f9a2cdd0070a7a4022267c4cf17751666403816e8b2f2b6c47f459591fe316448045938cae119a2c5c4cf0a4e13222c0c65308cd15fe30788ff02020c4a2bec67708cd15ee5d089fb0c222e843308841092115de138827f057110ce5d5858f033a10ca2a5cba301d60a140a0430596a20c145d742af855e152a2b9c8350a6b1564418452f8a5e14d4498457194a606d40d381a2864f13041e8819f01660c9a2b7cbaf059e0f841d245678c0e068a2b1c43d01a610422acc7670ec605a22aac6090345154e22c845702c9152e0ce858f08b624e449a82eb0a7a13022a4c8350a8f1da44184543860a15a459441ed8086011c08e41e783ce07b415b454183522e8210ecbab04362f8c10e42c385860af229fc2e7057914de41881f910a62eaa298c2c7057911c60cb848888df11c42378164860b0c142b78bb08a5700fc0e080368a531aa42334525885e27f45d744df863e0c840b244dd9eb23d6c1ac8f3f1e423caa159c4d10af2132a0c2c9ed030a210c15941199742047c5ec811889b3025408d44bf9f6e3f2a12dcfa71ef6096a25ecf511ec912ee7938f4089733c9c79d44b79dfe3c52104c2091dd112d676a8ee887d73b5477743d387d60f4a256ce371c95112671b8e50883f091471043e99c1638821dfce0b1c4d066e0cd8dfa874f371c6ee43979b8e375a13cc27909be3d9a13cc23909ba3d4a11cc23909b23cf211cc239097e3ca211cc239097a3c5a11cc239083e3c0211cc20907d23baa104c397041208e413c8e9c872f0e5c76b420986c2082425d8e6286c309dc25c8e4c84ef094425b8e3884a3091425a8e22848b09142568e0c848b066c2248dfc8337066c1288dea8337066c1228dd8833706040cd8dc8811b05cc06b809303ee023211ac9790ca605cc3dc867706c106860d08276838b06846ab81c5077e35ba0c0c1a1046a0e9c6ac410f8302043a275c18109d5138e27184ea8a473f5c7f645219fb23faa28fcfd71fd514667d78fc48a2f3ebc7e145119ee209f2285cf471ebd14267a48f5c8a0f3d1c7ae45059e3a3cd2281cef51e15140677b8f0a89ff3bdc78644fb84a63b820eace5703a913e672c81d489ef38bc72144f59c5a390a279ce2f1c8913c67018e168017002c6f942779aae08d20d0c277034234b213bcd291a8508b681f822c849f40f4116423fa07e410a0eed03d2085035606a8dde801703540058de0835707746e540d589e208fc13b824f01aa))) (q (q (ReplayFast.packedGroup 6 0x393a3bcc37502c91dde03d816a8eeb0ddc381470b8e163eea3b9c61f0e0d1dc6034816a8e070adc31483d7014e05aa095c4310255019e1ce80670749083639c820c835f1ce40d743d38e720f4a10bc739042d13e639c84f883ab1ce40ea42098e720822334c0df0cd11a6634c87028edf2ebc0b582b705960e8a3b1c69913de27723b0cbb10aa60bb417d475f812e119c3dc8ba8891b1d7c246880504391d7e0b7848d100e0872311c5150a19017e031805f0c4624d2074c28304c500de074805b006d1d064f781250e82274a380c0b10e010dee1bd896b175d13360ce84cc8ebb18944628a190cd101561ed805507a11d6e5d089fb0c2212423acc37306f6081a3abcba300c216c23aac697106e20c22edce3f082a109c2ed460f974601840a544e78f7e2d84594437d85560df4307859489cb1394273816a8ea727c420e842913a6259c5d7463b8c762f9c2d047519bc61e746f245c38b862ea23a7cef912ae3bea3a6ce3d1c0a0fa23a5c9e5118a276a36ec6dd17511d265d486570f7211da1cac0bd01761ae41ca4747800a05ba3a2c19d0da5129e46789e5094d1d0e3db87b902d11d0635181b48e7f233c31942ef91b20bba39dcba7050606f415f47399cba1cb472d40d581aa374c6ed471d9e223c3c1bd896b175d1a86350856681ff03fc0b7471b8e361c740b746c188361b02356c8a50c4a05a216dc2db05791aa635486ad02d11cd65de8809168a127a399c5b9037a09ba398cba9167e1eac0d041cb974610f40e54715834a14ec1748c210985118e0d8846309110dc61b88266825704ac0b746698d6a04b44e845c783660a0c24d454790a61a5c2a345198d2e20c228bc37b12ce2eba0f8c1090e2907a60f481f1056d13de4b98a1513a113ce27b84f31c6238cc7148e1d180a386a247c37b06e61132211c9e512ce2772084c48f0212124213ec6a90d5a06d213ccba31aa2061c09a425b9746079421e808b0845094e13e8252848f09f428b420d841a091a06ac0d51be1094e334851883a719a47e0417b82f63d447b541af84b6171c0d781d304f1092e12585c704a63b8a337c24b1dbd09ee1258edc82f705ec33740f19ede09ea077c0ef01e11ad607686b517451cb65d2884517511ace07686b3174514de3da8769106a14da2e7c01f0b9d182e28a860a8bcf0c142f3464983721922395c7b10cae14a233fc7b3175114ae188852a8a63115c173853088071614201466d861611a433f457d92ea15f2245c48b175d12ce3d486510cda119a1c5c1f701de0e2c25942c588ae0e1c17382c4874f13bc1d344d989b22e82394cba3014a051a142c2851755147656d81388a37147428d8bba8e4f2cfc594472596ce2ca2391c72f08ed1c867b6827a8e3f017c01b4719974200fc08e4717835a181408e461992c22cfc3d5861881e303c40b24715827205ba33ecba50c0a19f2389c481090a1b7456e847a8bef07e42fb4137826e05ba232c11d17ce0452231c46308ca059219ccba9067211da388c0c1017a00ea073c0e301ce0592387cba3028e2f4c0a44287850e145a386cf550e1719bc7b4817a825f378c0978de4878b0f1479b470990a620c2383c8d91432274205cc8d90de502de05c80b7028d1c1677c8c191df512f625e825a877b0ef479b412191a20482381ca1913d22772182c30517511c065d18285028d19e634f86530f5219e219ccc5106711bfe5d58e1b084e389471d4639974a184431c46a78a5a131c60a86ce8ce72e8469e86728b3b0f1c334859c8d3b1a9c34e46fd83fa310417746f393b631044e845cf853e173a378c97112ea05a233cc9750cf2119a376c03f0dd908660a9815504320a7a20ace41082a386c712426b84d62f9c13146ef81ce00da319c9670c651bb60b282d5006d1ba630281a28dcf2e844f78611091d1b8e4b389e913a51b6e07186da8dc338c42468e328dbb1cfc5d246db815a121a36cc0cd019e05922f3cb3f0bcd1b5e3348fbe8dab302c1d046d38a5a1302367c52d09911b3635c86b702d11b2e5d782cf0d89050e0a08be502851b264f889e507411b165d783a517b20e7a361c2cf02d5179e5d786c305a2179c5d846c3975e10a41d246c193e2274a2a0c8370cc2124204bc0970a811a4e3498ba68d7f0a7c0a546bd967e11da1cac1fd1422236c1ca46bb8d4a1a764f789d28d3727c44f2839c8d27014c348c295039d0bde5d0861105ed1a3e0eb804d02811a3634581cb011605aa316cf03081515f6355857c83f718b40fd8baa8d172e8c0a780a7028d1a261b980df08720412343c0b107a11a161688bb08d0727bc4ea468182a605545dd418f831e122233fc37505ce0b0a33ecba50e7a2b5423d467791b21442258c0af096118be7e3851f09c60d147e98fe7078e13a417a862e885f106c21789db118919ce09a81810c4e35422cdc6ad0ece1496312855487372ebc1cd8c1b0739144650c86b113a10fd64f8840507ea276a143c5250a21096e2cd852504b50a06143828082f714940bd44ef83a613ba1e9c5c707a5091e2e3824684ef074c0d782771ca1092e2e3824a89f7171c27d41ab83a606aa06ac1d301a908260d781d30b8e082220fc1d3035e107a128c1d3035e094211cc1af0b8e074c11c436183a606bc1b04671835e074c13b8e4a8337074c0d7819a8303074c0d78180826b074c0d78134848b) (ReplayFast.packedGroup 6 0xf1c087823f045a0a0617a82811fc63f941ab8fb1097d0a8676782a08acb3d147ac454780a60bb2225c0b10e1d0fae228844a85430fac205879c83ff07fc5d582950541118e7a2859c8027005c009846288df0804009846e8a0b20ec2a344f991921a542b2424b89f2092a0eac1d5049513ee27c84fa868b075427d423f868a08fa0eec34503b904fe09f85048f8304fc79843ad827e3cba06ac0d50759085e72a8216868337bc1a047a3918a1e8a072c0e5174518c64b3863084c71ecc13146078c0e2e822e7c01d0b9d1e664b487988957194c255478191a21e022cdc8c90b3519263248ba68a630dd4298471b93ca18d22cccba30d02191a1e9cd691ace1c6c0b641d7853e075a10dc59907a50146109805104351d3671d844884ef1f043a6420d84ee08322a0c54117411f4634f86a302d102e650880b88f9f00a41df47cd93ca233c4ed4027919e285401347cb82ae052a354c8c7034e1aa447781f2899b3c1426647c980c60e623e3c29f0e1d1f1620281228f831eec71d466795ae211c333468d93be28344ed43d187a21a341758179055624da39ac73517511ef603189348f77109c70e44ad895a0f4a38dc0050e351ede0a18ba28cd338c47198227844e19a23dac2950281050e058829502851ec60e98fd2895b10fc25647ad9fa603c436b40fb81f61242316c4cd0c591ea6776879c8f4f1b3439f42a7854e2e8a3d1ca190c3e108a1edc37302520f6a3d0ce53042d19762c18165053a19723cfcded068114fe184853e8c7f079431f47998cae1e623cecf0309991e6e4f286cd040d1e663d4853c86a70d4c17f47978052384221fc02907d10bd621f82f48f2b393c106475d8162112a1b0c36107a5039607280ad028114ae053870e819f016c067852a8d531aa40b4862503451d1636689d2896f12d425b473981be034435a870717451c760a18ba282770a9409d438197522d341c042859c621814719426383f61eac14282628da32ccc59446c785062eaa2a3c7bf0a8d19c60b88362890b2e943088adb024d090e2428483060a090a153c681029503ee07d82a689131b7424446698c0a05aa09dc13b13b9190e0bb816e8c6f189449a463191b21a62317c7ab16ca2ca2104c209096d181e351860709211596312856689571ea4255427f84fe099a274c4e905e906be2b08565177503b638e80ed0d8e06ba20ac4150c5d171636380ed0c6d12de38e84b684ef03b436382768a0b1c74282433d8e3a0cf2104c0ed0d8e082220fc0ed0d8e107a128c0ed0d8e094211cc71d0d8e03b439c823886c303b436383608b3303b43638670833703b4363819a826b03b409a40298d8e00a2122c6c701da0912278c6c709e1002e363800b1c0638621a2c41506890bd620a82f4899b1c7478c43ad8d8e38021a0c6c71bfd04fe38e8f1a821b04fc08642d5900a166215ec6a513a5090e36e8476847b1a94418420b80620d4203fc07f147904562c7874480ff03445d180df0d6601fc4f88a1911b2275207ac6c701da370c0cd407f80fe233c0688ba302ea2864334859b174901fe03f8bb105aa0b9c06f80d701b6154c0688ba3049a0974359873f175e02545d48ba5119e1da43c98adb17562e9c0f9858f033a18c426681cf006a0bb203fc07f01be1acc39f407f81be2ec407a807f01a22e8c12186b3175e0b1c16a8175119e286433b836f0eba04cc334897b022a069c0d681a281eb1b4416a82e70002037c12b80db04c2035c5d88553041601fc0688ba3049a090c12e86b30c86286433b88d913aa0dec4b3897d057a0e745d781a70ada03d411e885317562e9c2e2819d075a0a340f383990c62018c0f98340847b1acc5d487b30a922e9207ac8d9174628642c78bab036a214c312823d01ea068a321cbb10aa62ea4524864317491126224820c8da305d403f80d11746037c12186b3143219dc46c89d5026619a44bd81a70c4a068c0d686d10229082e5d880d11746037c3ca86b301a2037c1058ba28f2b0c741bd86768c871e4c10ecbab08b62e9a105ca1911b2048a07bc8d90a2103d60d6811480ff01fc35980df01a22e8c1bd870680ff037c0688ba30d6601fc4b3870680ff01fc07b80f5063a2ec451e409b86f6259c1d1407f94ae2e9410e864300d603445d18257049a09743598ba90f262eac04d83b10416011c03f84c51491026e5d58213033a2e9a03fc09b00fe05aa3c9c8530f4a1522023c033008e0e6210ecba501a22e8c12b824d0d662e9c10e885317521ecc2a4421d9756067410e4643974a03445d186b30b1e190c5d588530a922ea2393c9670e4d190e2c786428e0b1c147724415a05a164481741e99c5610520f3c1e703d204a2302c80b04562eaa2e5c6050b95043623b810d093d1b1e6fa81fb1bed19365d58e1d1c52193211ec23d0d8e068a3c8c04702d516767ac859c8f1f1b5c7e9478d91aa236c0b4478b895a0f4a3c4c0af06f20232339c6a313de23444ea463b9c62089c71941878b7218ea0c0c0ed030219ca076cd251a4e061c0768ba28e9b3844712874c8f0f09ec778459d8e4216723c2c8cd11a605a231fc165015e0f42257c7af0f6205a20c0c181026a18fc6a9446f88de12ba179c0b301620bcc5d542c1976205ac16782c08d0f163c34347818d46159a361c6c3056e1e040b5478387ca029c1ec478185da0bfa3bec20d1c76)) (q (ReplayFast.packedGroup 6 0x15f40cb852883232ebc0df8371174a1dac0e3812d0ec62e842e0827104e60f7c1ed81910639072e2e88033174e021c044817505ca2e920e4c5d506862e92039cba7033a163c50c81fb06e20a0c1cc81cf00e6072421140738baa28f45d8828d14322ebc5d282e50eca294c0da861f025a1d8c5d0827303ce0c7404b875f0f8615f4059807308bd072635581b483731d745d141978166197a0c8c0970af901ae5d1808b015602c4035417d92e625f44e3812d04ee2e8c354863682eb175457a858f0575046e0008ba702362e9c0ba8ba7050609540234175802a05d400a80b100d505d65d186b11432204c5d783a3056e292451e806b17622f8c26a880c823702ac50c8ba902361d8c4be81a709f21064096411b8476046a055c44b174501ae5248a3d1762163c1ee880d00d60bb2019cba7081a103c18f8321006617442d0408b97460a54086403380660c8418f85d080f3163c0af4033974e0fe4204840f11c600cc0ba81970372022c0be88e3063200cc03c80ab174905f65d8846102fa2ea436e817f174a1ecc14181910396043410f4191974e2ea43d98ba1039214b40c8421f8c8a072404b82f6839728642cd81ca8393191431583050b9106465d38283006902ae5d48a11174e06e40cb87b3167a28dc41a82830b1e11b429682bf022a00d40f08063079a17e4157821302ee1834155407980662e9c47184090802022c5d781b9032e2ea43d98b3d174a20d439e85c905060d9452b8a3702fa0454353858f0a5a0b8403c803502d60adc05488110456032a045c96713ca0a3c5d180b1052a2ea40cb87b30b0e087c109880b08d605f436e84a5106a2e92019c321063e0c645d384010812103c47184df02e602bc24380970c0e2e8c38780ab052a017403180330eaa12c40e48baf04ca2ea45d887b3167e122c2c3808b0d7227240c882ad133e2684297872714ae100a0c8c63f04b60f5c1758179137a19fa045cba717460a54211871b037a207c12d808b137a06441e8821f0baa18e23aac0af090e025c17b8ba488070bb4201467f855624e22c3c5910b0e1c9a303c0af02e628643588423175e12c433f8ba1175227bc3b1883712f60a0c30381690eaa214c110475597521db43aa477787de2ca2108c2ed04220bc41708195053d1dc60af88170bde1dc20e5c12d0ec501c6044802f00e104365d180b1039503ee07d810c8c73078401a877688f3212423c44c789962fe42634367974a2b6c308836688332e940e38adb0c71012e032804b0429104e20c8413099d212e16b839c908f08e425e41eb9a7a2e846a88ba3005217146f18de50bca07ac1e948459762025c04a82ed048510c62188ba88c731cbc31c44d9829e13622dfc2d70b7d210e5d7841b01260e72218c65b08611a8646981a70d4100d60f08035039d20fe3588a19024520f663b8ac290730f941d0482d81261b6a414cc570fd20d92413c405087a27523e1c7c30a7920965d18155086e051a16fc29f04320b7a411c2bf03c200d42fc48218cae0682404c80902d5207e2028a1107ad207604b809505ed1fb60b582ed0fd9206e26b813c8b93025c2e484768d7b1af45d4481980820ada36ccba30db2059402d814a902f067414a821e902b018c498445d92ce1172047c0a1011d05265d1814f029108a62e7822304522eea409c8c508450df6462837c902301ac02683d68e3f196438f46d5975e1b541cf47b59c1e193471585da8d07233c34141eb83d62e9a343c1690c3e15521eac37505ce0f521eec58f07b909de0f2868680ab10e41748054848b06042778ddb0f3e38441228277175111a617384690229122e04b809309150836128820c8a572e8c0a7852a8be3387410d40ab974602ac3da4131974227ec09844b79d9e12da0c5cde31bca2e9c2f8818a8df302cc37c8140804f27bc4b98026901f145c1f086c480f70adc362407380e601ec10a480d8aa604f224ac3ef0929202617682df85be132a402c8c50e3508865d5819d044111f63088312856b11f415a43f385160fca401cfbb0be51fce0d987f290031ac43c947ff90a61efc28c44cd9e7e13341e341398dba11c207fc13901fd1ff633d8baa8f5b1cdc3d6470b87da3d5438585f28a3320ec28c47258f7e1c92367c19d0d9d1fee0b881b48ff306f42dc850c831707ac0b5401382fe062c00947f780ea11fa14bc16b052e015c1a845f39f8e0d5c2f94495892a2ef23d7cba10cc20bda391c7af0e451f960e087e48fe7067c0e747f19b8617b23f6c1930d9d126624c84a118aa2eaa2f6c3a70bda0d020ebcba303b2075a3f5c19309aa17823f2c1b902c9093e7028e0f049e2ea23f1cb2918f11ca65d1814f0e510ce619c8ba88fc338ec10b453f8a7e05922cec27b0b391f765d1828b01c904fe783813e8fb71e2c2138ba8883f2ea420f84270f1512de772840b096d1f6600282d48dff1e5411fce0f0dfd08b611f822c8f77233c5614733906e08f20a4c0a70291112618f840f03621cca106c4490f7608323ebc21704950a3e358828e8fab3d5407847d38cde3bc23d6c7a505aa129219cc661106e0ce2127c3bf04ed07760ee824e8e9f1bfc3ca4695826a0e5a2cecef105033c1c1d6410f9f7a3f3c7f483c7021e0774140824e87e706c41f944cd9eaa1eb47f344bf8f4a1d5225ac79d099a1d3c25a86e10f150bd67de8fcf1fd2) (q (ReplayFast.packedGroup 6 0x643a8824c8ca3002c2798e051c25176e0058e1509e50dd670a8e290bb50b0e1ba82c28c87002c2798e051c2518fe70d8bab001613d427984271c0e384a2f8c58b0b81083e4c08983041d094612887db0be1170e02e870e85af2ebc1f086ca84af240447f82d70d3501ee5d7837700f5086e3c5821b0b86095a210c7a510661082084cba10c2204222cbc7850b2d18ee04b81a08b670c342d9850c8bff0bac4538114855b17fc156454197421a942a0463998f21c9a18fc31f0a6118de0ca84d50989185e2dc86888c1b29545298abb0e8901b65d1843d01be14aa032c06d00ca0e8a303ca53036a2954338460196ae1b421a7c7b50f410be6031834f05f1151e5d184d309aa0a7c21e814b0d16151a2fdca190cc517e64f781248ba7101450c871c842325f410845cd805a2ec451e450186ee05940d8882c89ff13fc28087051de116862c187748aff06041cb456f918e167a2b3c29f04320b8409e455f829e029c0a6453f974e067434840218042006c03d8bae8847391c21187948a5f376c3cf418f88b2063a28ec8550b5502665d7816b056e0b841d280990279078601a85f903c10b2e010801b059513e622a85f6896b231414744af974610f438044898d9a07f2242c6110a3907c64678ba515b607c223ece291c7d11de56d847c88973b9420587a883e32e844f78611090a028c0f84421909a20c2207c5590ffd0fc63a8844a83d70e5c0f5435393d20b8e33086de85970adc165835283df20cc0f742c385c60b0a1e9c83b175212bc39e865308ed0dee41d876904790cbe5d381990a76073a166cba90f660d9212ec0630baa073a016c02d14ad095e31d83d281f72ea45d78967167e03ea126c63b08421b82122cbaf056e1b5210ec65b02dd036e56d80da81cf04b435d402d805a039c207807f06de2e82016cba3005a2ea2077c0870439038e2b482a8805b039c20780d11742091435980e3005a097412680ef0dba0b32077cba10d0631bc1bd8405174e238c3718baf0f062e8441b89ef0072238c09281a70dc62ebc5d282cd011e172c56d873d025a068c01e8313065e01643b040e784ba095c25a8baf01de2e8c0688ba10a62039c1f884890599063e0bf818e848b233c34e41218a2a184a077c07f17420dbc25a8baf04ba095c0778121174d03be29880ee82432e9416685050dba13e207fcbaf06e615ba01ec9ef174a184441a86e705ee0424329803d13de2e943088835048a156439b872f0626048407f4323918a0c8a294c723175113e62388baa89c31d6c5d244db860a177225ac4b51742136c5d180eb08b9136e25a8967174227a446c828e83df213c0f744bf975606741fd44b581be03445d188d9107d12c647081a28433086426d84e10d01128e5d785690c55124e5d780951071122e14581bd01a209cc1374487975e0c1459e8685073509de776879d04ee3bea067c135030235440678d3a88df2e9c0ce852d08d202a43f2882288db034c35989d088d705ac0af8bb114790aa62c182a882eb2e9c173817488c302bc110445f83320bc2227c0bb0242099206dc8cf089d01f603e8790819b036c01f80cc889f1da441e404d809a01a410a444b8bca190c0c544498f7e1c2221dc1b10abd10d60c68769174e0a0c136442383f208fe5d48e05047d027e1398492813b2ea459f8661093d0206040809d013e2eea20cc639032605aa206ca19118a1d8a204cbaf08361912203ca1112ba1f32050c58306ee18a2048c0910142121a201c3050ad21c921eecaef15ee16aa1edc59506d6128a1ebc4530a5a17bc5d1815f0fda0a7c1e8c05302950f362a182e10c2d0e8618687f886e3111c221435f90320e821a1c2c70db10c864a285cc862b114c2fd42bd8cb20d7a15dc601055b18840d1428d974606cc14187fd086909de3ce84b5129a3be2132c7670aa9096e0cf819d080d09165d2855908f508ae52981b50c4a022207dcbaf17421a944f488370cc203ec227421f9432204a004c43b00110846328866b08cd083646485668397184441d86de83930e9436289f1082e0af45d0419b81aa370c0d54197829e08420c8c1210d0d05f61068ba88237079429f40e98642112206bc19b04890336008871e8187259c40740a38afe2e92047c0c30831022605d86a080272574402400f801e004a043c853097d0216066808e80e70e4410180d7014501ae4be87c2806706cc37c402f9672199a015c00f08dd006600d801903150076010801d0315005e0d98853042500564be8580800300bc5d38033000200545d1840f01161004055829501620504206801700562e92017cbb1147900ae0588a490ed20b9452b85d50b1e1dc200bc0b101d207440e68a3d14922ec42c7881714ae01a42fd401594922e9c2c7819d002e238c0df8ba515b607cc5298015005605cc32c402b838e29540da861f0a49005e2078ba70002103407488e3002e27944b3828e802f2e9c206840f000203a40ce858f07f2238c5d78ba5147a1da456d8bb10506295c0f981e1006a17bc2fc881d0c890056043808909810006019840107f21034204840f11c60004017802b02e22e9c0dc8073033a0a0c0e481ce800317440438089062a021420083f9081a102420788e303962e9c0ba8a3d1762005c000801503f6292452a806b14321e8c2c7819d0ba613042c585390322046c0be81a7012e) (ReplayFast.packedGroup 6 0x14b4324804703b20e8415b86fd0136145c02e8a05104e05043478703015a0bb40b58c15074a059417f83310ddd026e5d180bb147a1a3c160816b060a072202ec5170136185402e82ed05b507262ee815e8177101421e86f2806f0d4c0318157006e16b42d2825f147a2ec40d98baf05a215a41bb839903ce07245904037974a1a940ab8353175e06cc0318037174a1da441b867d062e28fc59e80ba806f2ec401b853701c500de0168a3d174a1da45d1814b14922ebc168856906ee20dc2c18455055211e412a8399008e08742de871305f210640d68075006e2c8418c86f2843b135403e805d0489055e5d28769106e27bc1b3861115b612140ab80a304390e061d583b502810d4e35289e906a61bec4b389dc86a706cc5d28ba30cc220dc0318381005a0d4a1c0c38117610d4e0a5861113d21a9441b83530a810e9632482a281972eac0548605009a032a169cbaf05a215a41d2415793de1a940d9806305a61b7c3758ba302ae03440a5439f975e0b442b4839c835320dc1cf81a9060a127a0cac03300b62e9a05ac4d508aa06542c284c4814b2e8c052814f0169121e4f8841b13b512064f7812d09690d6e4b9844886a7055c1a9429185020d6c148439f874a1b141cf8ba1012e281441b849088fb2ca43f1859107ad11e622a815e87f3238c4f883f913a50b8e41b82e288df2e8c145860e831f063c0af816a88cb0664369444f974610f43e3444993de021a188c09309bd070615b81a882430c440e08120883315a421d43e99e563c8c4f243d386f21de21e8c0d10bb10e162c6818685b70e14121429b82ca0a6c16d41db85020a44021c7051dd900c6021803103b50efe7e982f4875b03340b24225844a13b42f5420b9492163c23e8ba6808b011410543a78d4a1ad43458ba0872f126c3f9849883bf2e8c0a883d0821706340ef4107820e042c24c418183020d046e9857e849b38145d4877d049a109c70e843e870f370c09a43758ba210d21b8ca0f13c227721a7cdc304550d2e5d783730c550c662028a110b4108160308204861f28444ba89d0861b18444f788fe860f101421e844c85f311fc606848085bb259c3e64135826a0d046e98694859713c41a742af8016092c27982850c9907260e48bae85233c241d6428d9e121f0213dcf070f8109e633784fe84cb19bc779424f84f613fa126ce3d0f29035606a8e128497035470a400b81aa002a11fc5c5077d08ae2e283e8842f1714708418183020e9a108c18109dd04d609a83a6832f05440cb403d807a2e820fbc0af08dd05f620c8ba6817702ec1e9412188a6048206bc0d702f907ae18c861683ab1aac10841cb967e121a071c37701c5066e26c8ba0830f0a441b8414785160a32066c307019902f605e844e81eb0de441640ef88ca2e82067c5d505f1030616e82ca817f2b644f98478811302fc044408f8182023a007c1b7001d021e46286348053066c067863f01de066c067863f1c362eac0148abd010e1fc41ba823f0fad03be72381d50f420a147028e12819f00a45d38a490a5a28f45d8851514aa2ad455d8a5314ae033c077830d0ff103be5d3819d0a5a1e9c3668283175e06f43a982bf006a018c22d8115062a0bac2f1893711da1d62067ca5500522af455d8a530e762e940a38063019e17ec0c840cf80522e9c20e830d0b72061c2f681f503ee04d40678165070e3542014cba5033603bc69e81810fe2176c11581eb1ba6066c0778d3d03021fc42ed81cb0c4e03d46a9827d0f262eac70e830f049600a410b41cb81de374c6e181ca8457196c125824f042d084e13e8448841b233c09940299b8638141cb8e0f005238941268e3a83d7066c0778d3d03021fc470a85db1c8e07543d08e050f69072e69e818103d503be6e9819b01de1ecc3288e4703aa1e840e58ba481df03bc5d241cb83361eac1878e1d175638147098dc31c5206ac71f8ddb049a1e7a073c8cf01cd03be0778769028e1dac3b2812d0819051e723819b1aa6190c09a81d50fe21e8470a8e050f6903be0cd80ef1c8e0834467814701de294c51e8bb114aa1d041a586071c8e066c5d384ab0ca6119c5d5865101660a0c2c7819d03aa0b1410987a10ba20c3c01f81ca841b354c09a87f10bb638540ea87a11c0a1ed20a1c43d0285072e13c87f0828f25f430340ef828e146434b88cf14aa072c5d3851915b606cc06d88cf01de28f45d88a5703e614145d5819d0d2e10741068517045605cc1aa85e30b1e0b1432c81e0841b2e9c28c88cf01de1a5c2c0822a83971a0c35d812d0df609920a3c19b1aa604d43f885db028e066c6a981350fe2385470287b4828f092c10b8ba30cca051c202843d0d05051e5248ba715b618445d18a57147a231c0f98bb1028e29245d38adb14ae28f446381f31aa604d43f882e11762134c263823e828f051c2f7829e81df1bdc37286f515b620f42828bab0d2e18442b88a570ca6072c47680ef055d051e463866514aa2e8c068828b028a051c03180b3041a15c40968580869f13cc1a745ed9c8e13bc06a8dc30bda176c70a81d50f4238143da46638336391c2ed8e1503aa1e8470287b48c9b1e840ea434f869e0752187ce150c9900fe01f81bb006f0c3c01b465f826a13ba043c1350302354c0438d3c870f0e1c2b1465b9c2a38440f4447d833a1c52142cbab1c36109c23e424d850a))))) (q (q (q (ReplayFast.packedGroup 6 0x166207ccba11756054c5d7842906b23c8c03f8ba30516077c7b080291a7a08446a9838704960a143138ee5084e386c3d98fef1e6e28f45d88fb306ae0b447028e0f1c4a1f845d28a571b8608ac3a682790fa60c7c19e8f430a0e3d6414387210dae105480d83770ad22c4c2f1839d05da03e42e4415391b2259c34687b3167e17745d0807f17460a2c0ef8071147a2ec452b815f174a20d43b481c914aa294c36682070246108441889e7080a285c28e852b02d617bc0f98735094a195c3bf857082730dcc21e8702820f04e41b24071949201c403187b3174a20d43b48adb118e07cc52b827d042620c45d581b3033a163c0e785d70cb2095423040f3897a094c0e9851f077d032617084d30985023622b817480ef1ecc0f74071949201c428b8ba300c61ecc4b3897b12fa23645d781a7020a2e8451e8bb1005a01dc3d9807112f625f40d38105174628f45d8802d1742259c5d7851700c60a2c0a581df029e0bb452b81b502e20324058858f011a16f42e88659031e0592064c7b300e225ec4be81a7020a2e9441a81b501922c645888a57174628f45d88ba1005a0a2c0ef80630296053c17681530baa2abc16d82f101e6049c002819f05aa041c0b7415391b2076a03bcbab052a02c42c7819d014a077c31e862905da05ac03b8a5705f6054c1784107820e0682082c0330e6501c652487b3174a20d43b48071006608f2038cba517461ecc5d08071020a28f45d881551746018c5d0828b0f661da41308a3d1762052c59f85dd14ae057c14f85ef0baa0b920aacbaf06e600845d8876900c6236456d81f314ae0b6a0a9cadd03e504ee3b488d90d9a07cc0e4842115b204ea0a4c07705b104165d08ba3174a0a2c0318071020a236413081af0d721adc0da410591b228f45d8858304ca17540ed4021975e0b3c31484db004101c65248ba102aa2e8c0698063087a050c5d587b3147a2ec45d285b1015a0a2c2a3814900e202b43d98b3f14ae17742de865880e32ebc1b9841b020a23640ae807105b617540ed41499746034c031814317560a2c0ef8bb1087a1ecc0a4818d17460a2c0ef876900c61ecc0a48bb1167e295c2ee815f02d617bc46c81c903e62b6452a8a5302a61b3430084e7084204ea0c6cbaf083623640ae816b032609740ed415d975e0dcc1f083cd01fd055633b8a4902aa1ecc51e8bb11742018c46c8ba5031a05745d78adb14ae07cc16d815f0b2206dc0dd854307a60b5a132c45508f20b6a0aec7b31762236459f815d14ae177423c82db0baa076a0aac67714921ecc5d28a3d176200b43b4815517462e8403188d902ba2ebc56d8a5714aa294c0f986cd05b60c1c167815f0b6216441e08543004106be3b481c90f66018c4e883f71256285c1328ac317562b64210828882bb2e8c46c87b3005a1da459f872714aa295c2ee8a5302be1b3416d828b13a2274c0f9815d04ca2eac210842a82ab28f45d08ba51492054e5d8802d0ed22e8c03188d90b06295c23c82db0a4e14e40f98add0516052c0ef8155029e054c14f82ed073206bc3fb43318bc60c5218fc28108150c5e3a3818a85b72e8c2f7829f05b50c4e2c8813c8437354410d40998926026210dcd3d0afe2e8421f821a82d31bc40b4430f8d6e0c3a171c52d0a2a16ca122c45504890b6e5d1828b005a052a0a1c143174505a62598168807327bc2fc80390a6909363e7824c859b2e8c21e8ba3052a177a154cdc3042d0a4605385c284cb101450c85de848b0dfc2b485f6843b27dc4a088fe83c71a941ad41db8ed22b6c56141a98fd62022033c2d10ad2019a0abc7d3052103e636e82f881373b6404d40f381f203cc1894141800a04aa05fcba3087a02c42a5409b84ca076a041c649063e114202ec611174627ec2bd82e301a61f2a019c8d9006500de7028e0e80672e9435280330dea0054303403394922e8c5d286a502ae0d4c5d7809b147a2ec4168802d0ed206cc0318033037606dc0418ba3174a1a9401982550866215442681bb006e018c0ab809b017e25f428b8353175e28f45d882d1005a1da40d98a0513e6278c0a089e313e6281442a884d174a1a940ab8353175e026c51e8bb105a21da40e4833b0a3a295c0da80c903520f9c02e85f48283050405681c90cb2154c19d851d05ce06d406481a907ce0e0440d84948107209c0a080ad0aa6046c4ea892b05c9017626b8494806700dc0318ba5106e1a940ab809b017e25ec4be8a3d176200b40d9814b17460d4c5d782d1043a018c41b8ba5006e026c51e8bb1005a06cc0a583990106011c3528157017e25f428b8ba306a62ebc1688769140a27cc4f180330296011c4bd897d17460b442ef853f0baa078c305805c80672eac426885500660b4421b844703922ef40c18a570a360172019c0330d1e0bb40e4833b0a3a0e5c52b81b50a72032438981a90ada079a10ec8270bbe05043478bab015a295c10e860b036a097449581710332046c4ea421d8366011c5d882ed00c60e6416883fd09061b7403a81b5059a05ac31087d880bb01741f282ed0be902fe5d18a3d176200b43b486a5036602ec2ef8bab109a21540e481d913ba283414483ef017d07664f989e3051107265778ad11585026e0d98063037a28f45d8809b10a60afc5d5409b974a055c1a98baf0366018c5248837005a052c28a82d117461a940de84530cda) (ReplayFast.packedGroup 6 0xb4004896700e218e4393859101d2054c55d851117460a2c1eb852b080a04cc09186b90369054e4b38ba113d21832074cbb1001214b42f7815f12ce00b446c89e501d20a3c5d1844f0516029c1eb40e98f5e2e92073c515074101c64b38b3f17561ecc5d8802d001206f42da88d902a603a40be8ba50a222e8c145848b04de039c03885e904e20534185852d0b0629240c385ef07ae159c039852b0db210dc0bfc4cf024905f60048bb1037a0b8c5d28b3f0f6601c42f4814c81d3054c0048bb111b2259c016823b0492154407380e9107e18cc3a58a49080a0e9c1eb40e7801216d459f87b3176206f45d280710bd2184c28a8add01cd054e5d088370cc22e8435284e0829b2b6c07341418a2a2b7401e40ab975e2e8c05883d7104a02ac1f2809507760c74216822882772e8c14a8546827302c40a8805301a610f40a6413193e2106c19140839746020c09c411f9d9e3b94205859c821b381470740f983320692078c41b0695039e4f2837c81972e8c3138d53069d03265d783770ad20b5c00c801d018e10b425140c7918a2ebc1bb8de3003200741f8818b03ce01ec49f80950d9216fa062ced9089502fe03182be81072e8c0298083008d02be113863c815308145d1409d8bca1d4418b40439e6e13747a1827b00860a32046cba3016210f41f54089880a174c02d865c80e320d406280c70f5900be77287d3063d00260048a48804716dc12240179746034c2274009805e1ecc0ce858f011201c44638ba5106a1da451e8adb03b6166c1098bb1050600b40f98a5704fa06d404684c90bde15242fd8017006a073c0f084bf056e02a4025804d047609642e8863d019600240118223023e104c04e8644802f095432c80af002d01c6044802f0b1e06745d18295174a1da451e8bb100e20dcc21e878301d6043446c82ed15b607cc52b84c880e32e9451e8bb10ed22e8c017858f033a01c401688d915b6294c0f98a5714aa1b3406485ef0aaa04b4073830717420a7c0554091805a2e8c14a80470162163c0ce80c9039e016c05f845708e6154c2e883d3102e02440be40bf97460a540ce81cf00b61ecc1bd86a50b1e175c2e882310fde005409d4089975e2e9405f8631011102fe5d7896701f102265d1845d0ed200bc41a80bf00a610f40588295147a2ec42c7819d00e2295c3088adb118e022409881f301e2191c0cb83fa82771da433280bc8207174421940f9974a28f45d88769106a2ebc59f802f033a1ecc52b807902760a0c56d88c703b6166c10981f302ea06d40b9872b02061964059803501f218f209dc02f174a28f45d88baf14ae01e45d08769174602c456d88c714a629540f9879b0bde037c22740f9844e068202ec8d90d19013e0278398805f29245d28bab100203e4017807100ba2e8c22285cd0eae02cc3d986a5002a022202ecba3005e01845d2828b088a2e8438e80a700ba14ec3b480710f6600b446c81df05da04ec174853b0782132c52b413b94a6295c52a82db00421b342aa812c81f328f45d84089811206d202ecba30516018402e8ba3088a0184174853b0f661c7405385cd03be0bb403f80f880bb2e8422e866500b9049622c845e81f31c9c52b831280ff11541c9403f8a620592017ca49175601c43d9803f106e2e943b48505147a2e8c5d8828b14ae19942a48421005a215405e80f10ca62ebc46c81c9005e05cc0168ba30f662c8403f80bb0b02011c05981950b42003c32e402f81f200bc5d18373087a1e0c0b98bb1058a0b4432c804705da090c56e81f30bde0adc17983d8805f18440178adb043a109207cc12512fa0762078cb3f0f6619942a48a5314aa1da441b8339013a1f7c1aa81b50602172c0d140bd94aa06d418086e8808f2e8c0298047029501fe12f825501c501b63c58154807f2eac01f8801174900fe5d280f1175e0d6479b8ee51756109c70d8d3d0422002c27a8ba11aa60e1c1258285007e3b3c27d840b0a063c8c19e8507118e2e8c31380710f661da451e828b15b62ec47d981f314ae29542f782a91c4a1f843c382811e863d64123807f03be0adc05e843d06e6106c036854702720f640b582f10b2202cc0ae825b1056155409640bd947a2ec41ab8a5514a63ecc7f78f610d9a1c8405e86d7036a10541068319203503c659f803f118e2e8c5d08bab00e21ecc078843d01a614ac51e8bb10516077c2a38ba50ed22b6c0f98a5714aa17bc178846b033e16442ee864b0aaa182441583da81e31cfc35c86b7036900fe5d18ba101f210f4069828b147a2ec41628547007e19643ee81d1039a295c178403f97422e8c07c80d305162eac21e852b147a2ec42a382c506ae3ecc0ef803f005234f41088d53070e092c14286271dca109c70d87b31fde3cdc5d2883501e22e8c07c8ba1175628f45d28bb1058a00fc038813a81e32ebc79183591c0a383c71287e11b8608ac3a682790fa60c7c19e8f430a0e3d6412380f102a61682078d01b082a1b5c07881c502aa05fc1828ba1176238145d186271aa634f46e98361003a062c3a88409012e05020bfcbb1175e0b441b982c5083a0d2c421855302ca05fc17c41559db63bb43164153801e140209dcb3f1746034c145854703be10f429587b311b2259c52b85dd02be04f40b582eb032617bc2c585d50a7224c452a8a53142e04ec0c1860107e6003c1398165015a)) (q (ReplayFast.packedGroup 6 0x25cc3588a3d17621da433b88d90a9201dc01181c910ae02ae4b9818506e20bf43bb4087805a20045d54031848e3cac28f8f3f02861f540c6402d94922e8c0188a3d176200b414580e917460a2c51e8bb1005a077c0438009147a2ec40188ba300c20a2c22981a7015502962f7862a80632924043883502fe0a0c0048a11174625cc462846d03c62ebc2178a3d1762114c0d4803102ee0254394814f014a03bc1ff806303fa06b456d882f08f6049c39782ab091217fc49c4031974600240f18087118a25cc508846d02fe0a0c5d7852d033a00c40ce852d147a0c545d841a9810e23140048973142228f45d88baf085e078c5d1846d02fe0a0c0ce852d00620674296833082ff00244628baf02fe0dcc1ca830f0369067e5d183c5077a0f0c0af85ef0f8d05fe5248ba30516021c5d5800912e62ebc51e8bb108062844462846d085e114c29680da82c717bc0ef834a81b717bc0ef862a814f3f1c3c783571746189c6a98f23175e0d64284870d050e05fc05382f4810f036c043876915b6295452986cd0012233c52b8a3d176207cc0ac81fc810f2eac3d988cf0ed2295456d8a530d9a10840048973175e28f45d887bb0a92058c36080db03e606140e481fd010e2784144837f033d069e5d18445079e1c720bec2870e4205f20d2cbaf08520e7a0a8c4551746160c1d983b9075e04f4387815105d9067e22a8ba30bde160c251805304c906562918194832f3b94281840a82b317bc057415782b23cfc14381570a3e1c840a1818d8f1e08b47f3818c832b050c7f381dd031b0f1c09d417b9eaa05ea0c1cddb068105fe0e9852082fb1b5c290415b9e8a3d6a0accf430a15055e7a18f5a8017002c27a4153801613ca0a1d01b09c5050680d84ea8277406c2744139812e119a01dc2c9007504ce1af8bae806f04d401b408d852a04e2008c0110119019e0338bae802b1a7c00a409f8b4e027a098c2f9176104ae082823e819b1ee40ea400d801a033208cc157005d04160c0821681f7106c1b9833081a706745d1829501a6050c2a389a51346033c17840e788ee2e92062c309053500c601881510d26090408c40bd8a5a039a059c3cf015502be5d180b100f2005a055c53b0351029e70288468117086429d82df03261782041c1790add01c676780c480d32eac0ce81fe808f08640a540098012295a01ecbab1746077c05880ae8013002451e403b85860eb2019c58f00f211a45d1808b095e0b3405887ed00b601a42e88816801300f4358803305062ec401686a51742077c0048ba3014e02c4023803d0d721adc01d4047822a01e4296858f033a1fb42f7858b0e52053c00b84050156259c3a5403d9762011c01e8065149200242968033033a163c14181bd03c1019650c8813175e04c424785e2807b2ec400480330416011c50c8283037a2e8441b88d9010602ec5d7803d0066011c5d0808311b22e9409980b2807b0454296858f033a0bac4988ab1174a01c419285110bf600f40fb81e113e2145c4bd840f05a2019410a40bb92ce1a62059cba109022942041c283001206f405f404780660a0c3d98bb1005a00240238083175e161c46c8a4907ae1b3c394813b0f8902463f48730810700240198ba3014e0a0c0588bb1005a011c41281df0122292404f8082814f14cc1c2409f8a2615b4216809e8123011c0048bb100662e8c141802d03be02c441285af0b4e2924041c0790b1e06743f6858b012a0f9411440478f6603ec5d08033176200243d981bd01222e845d28083008e2942041c009174a14b404140918a5a2e943b481050121028e21b84ce81072ec400488d9174220dc35d807181ce060a023c97d0f1a05f2019c0330d6e1ae40da4033974a2eac4008ba5106a1ecc5d58a491762002429685ef00e200b40de8ba30516011c0198039014623645d18baf1762029c28b897d010627c4413852b0e06305436181b514aa251c30484290b2d029e5d18bb1089a0c1c18c852b05820c1423e40a3801206f45d8802d14922e9441a87b317562e8c14580330a5a17bc0388baf008e0adc28a8add0a26143c46c80a70a2e25f44bd8559010627c441380a30a561c0c1ec831502d61644059819f000a0b5424c40a797460a2c2968baf060e1b04295818d0b420f5c23e8579060a1a0431583c10e1d020e4bd897d0ab2145c5d782b70bc60c74315816b012e0c14002852902560aec096403997460a2c2968baf0b720dcc20d85470812158c0928310806700240de8bb1005a29245d287b317460a2c023852d0bde01c45d78ba1006600245d885b902822e84524852d0bde01c45d781bd005a2e9441a87b317562e8c1458047056e061417b88cf0c2227bc35d8097007227544138517063a2154506878307b21c0c18a82c102d60bb405983cb0b22067c60782ff09420ccc19f85aa806723640198ba1001206f40168ba30516011c28a8add02820c341b98083087a251c60a87830d8500ce28680bd05a219b401980bb07f20634053856d02a502f65d28835030500ce3d9897d174a25ec2b980330ab202f2053cba3176214b42f78baf02a6150c2c8815f0e061fb41bc80a70d1e1c3c02d815b02b205fc0b241539746054c1c4418d8b12110a0c1cba10d4a1da40f8417d8d4a1ecc4be897b025a15cc019813282a70a441cd41338ece1ba2074c44500c2157a038c7b31762) (q (ReplayFast.packedGroup 6 0x13e007804f14a6295430f821f18062c840078a5314aa080c1008baf00e61dca027c00f009e294c52a87a2809f021456d88d9147a2ec422a800903f22eac0fd800f175e0ddc2b48b2114a62c6c52a87730e72187c03b809900ee2ebc1bb8a3d176215a422a8b21001e286446c84870926294c52a861f0e721dcc042840d16262b6c2c1847903f22eac0fd822f04ea013c0e38ab30cea01ac066875f06d20aac0d882571276017c0d682eb0732047403e813c809f28f45d8845503f22eac1178077001e294c52a861f16421ce43b9840d175e286446c84870ad20ddc56d805b03e606d4052867500d61d7c1b481ed009e06c204cc2b90116071c33a806b066e1d7c2e381ad06d6095a045ca5314aa187c2068baf143223642438adb00b607cc0da85ef0cea1d7c0994077801e28f45d8845514a6295430f8b210e722ebc1bb8adb143223640fc8bab040607ec0df82370cb2016c0f982c7036a17bc03b4085947a2ec422a81f91756300c2c1800f010a1e644b3855d0a9a294c52a81b50ee605c4162843a81130c243764085947a2ec422a81f91756080c100800f175e0ddc1688b2114a629540d28773012e046c03587fa80eb286446c8bb109aa04f409882eb00ea1f24498407b9b86060203bc675175e186c255813910320e8a039c31b0d11016e3578524808f071c3128190808712e41f6817b100500b629682a30c4500ae3568190801f2924015853b001e2e8c5d2828b01a22b6c0ef80e9005a2ec439e8b4d1116295c23a84e5072500ae524800f12ce00ac5d180431806003c2db84330b060a2c06881df174a1f34202852b00b611e40b58b3f0f5605e4023405b976228f2023c5e9029900ae0218ba3180610cc524800917460a2c068804705721cb42bb81df008616dc2d285ad1806003c5d28583147a2ec422a8479167e259c2ab85450f5609d42f4802b001e010c2db8406805700ac36e86bd0e92129404b880b0db601cc202852b031e0bb40b580890b7a04f42f781650762149c02d82d9054d01ce46c868d174a048c4ed89e707ba295452981b501b2071c06e8497126224d408081368057160c5d8847908aa2e8c14580d103be16942d6802b02620bb426a807300d9011e02188d90b4a16b46018a3d14922ec40db81bb053a06fc5d1828b01a2077c2c18455008e11e404280ad02d60bb42f7813d0a4e07440f982a70e3a2b742b083a9029211fa021ca4900122e8c1458043071e15741c88076808701ec0048ba301a20a2c2c18013001e2cfc5d2845508f2022c2c1847908aa2e8c145801301a2077c0dd80430cb206c404280ad04d215d40b58825032617c2045c57705720cac135872d04e60804101854d00da13542de816502e228f40da87490dba098c5d58179082204c40a6407b976228f203bc65904d501b60ef8ba30ace05ac36c852b014616f2021cba305ce16f402184d50d7d011e5d1828b01a2196417385bd0086011a033c13f0815003e524800f00122e8c06885b50b4615342ad855104060a2c0e18baf0a5a28f45d881df08f217bc14f834300f5003e0078bb11479010e0e681d10981004e22385ba801f29245d785691fde3c8c6a9865f00122e8c6e181350496054c5d2828b01a2189c7238fc706ae115400985b7180616b42d28f61001e004c2d285ad08aa2e8c14580d10a9e010c030808b0295010e5d180d1119e004c2ab8973175e2844243804308aa178c03b404380122e8c5d2806d1ba6370c00985b7119e1bf469e840b05de391c6a981350cbe092c70287b50f423c8c08f8ee505963b3c127833d1c1e3d842d68fef0c4e2eac70d874f084e28f41158ed90f163ecc13b84b707d212ec0ad87210192029a007cf3701420d6446c858303be0ddc07a802d1dca010c5d7837717460a2c06881df0b0611542b4842905a6019c04c80a507c60bb400785270d0202d2021cecf018e2b6c205834501ee374c28182b90d2a0cf404387970a0e381469e81e904a2035c3d08edb054212dc3e980431e5612ec25c87210e1a03ca05ac5bd0db101b60098557175e10a40338ba301a205441694069826a383c5d58e1b0e9e109c115806c802711541ab8fc7175e15a47f78f231aa6197c0048ba31b8604d41258ba5051603443138e470cc638143da87a100263b3c4678adb049e0cf40348427016a3cdc1ac858303be0ddc0718507005a13e421182031dca047c70d8ed9081616a42258dd31e563cfc3ea82530a3e03dc1e880871a7a08ac3c584b7097205ec3d8810f097a03b47b0801d01e103de0df865903e60f542f782b6810f044c04340698ad22eac03484f907060af205ac009174603445088baf119e25cc243828b08aa02d45d180d1174a28445d788cf12e6121c56d84550ad20a2c0df81b7037607cc14c80da816b0f44135855d0402080c2a881df0bc60544176831d0b7a03f436c40878222212c1a4407f897205ea011c30d08620aaa009c455175e15a40048ba30516034421482d10736160c0ef8377012a024c17682d3014a16f41f183df0a4e14e432c85c107a10026011800914a62954366801280ef2e8c14a807903be05ac05a85ef05d60f242ea88150f6d00d679584cc8047008c5d2402d8a762e8c03f84450a560bb2011ca49010e0674141802d001225cc5d78a3d1762008c0de852d006a03ec07b4023810e1ecc004802d175e) (ReplayFast.packedGroup 6 0x12b200ccbaf083602bc00c801d013a0d2c2048807060a18ea00bcf2306ae2ebc1ac8fef1c0a102c7728ecf1b8606ac70d8bab084e002c1a28503067a28f47d98a491f8e035414287a1023e1424143851f028608b409d83c71fce1e3c39085a90aca3cdc79580730dfe01c2006cfc71e46370c5d28305167a021c7d98d3d0f1e15fc7f3843f02821e2c0ee84b7008604ea003c00f1492005c59f800708720034181845b05d214ec5d585ef0f561864025800f08b62eac3d5815f0b221c9a025c29700ea01544b385dc800f005c00782c5083a002406f803b174a001c141858f033a236401a808900a2012c02680310ba202ec38c408994920a0c0ce858f017a294c05980890f72071c1724089801e29240048283033a163c05982c501be00d403c80bd14aa294c01e4075871a07942ee80f8807b2cfc3d182e5007a20840e340358f561c9c1418b3f0fd21cc404b8657071602d40da402b8f562cfc3b581c70c96195c0488b28800f005c00780bd14aa294c20e80df174a2eac3d5896711b21c9c3008b61005600c430f8799143206d40e389dd0c4a07244ef89e7054a12c42d582b1093a1cc43bd80970146001a015ca5314aa2eac00b8a49174a00aa018cba3087a14aa015c00f0f562cfc4b385dd02be1c9c46c80df15b61e8c5d1828b03be151c0b580a7027a17a40bc85d503e60bac15581c71276195c4e487310fce164a00bca49083a2ebc057801708720c0c0604017883a02bc52480bd14a600ec5d2802b0506163c0ce80b3002e25f40e382e4802f00ec0078a49001200ac141841d015e163c0ce80b30b1601e40c58ee51b8606ac70280d5175e0d6479180bd1fde0b141ab8a3d1f663f1c529802901be2e94723840b05ca140c6e981e10ed6071c19e80ad0a5e14e43a18797049a1ed43d0802f0a1200d420e80af0b1e0674141800f03c202cc5d7878906e600c42c78079083a072c2f3809707660ee42be8637002d00c60188b28806b3cdc2d482470a3e050c116813b078e3f9c3c787d51e7e3cac0aa8035165201d470e843f0f1638cc334803d011a103410d4075975e0dcc06f87e90fea068400a80970caa19042b583df0b82045c1ba403580020024141858f033a02cc1b980df060a179c1f183df0b82193c1ba81f50022009403a816a8063231c0ce8283058a034c4d18b5516be269419080cf0c06022449f8943128207d424682b1020d00ae46c8ba5175e017c5248a5514a6037c01d8adb005625f44e7812d038e05c42aa81f300b6018c5d1828b087a151c0eb80e5024a0312015cba50012003c52480bd1ba63c8c0148e471b8606ac70280d5050a1e840cb833d17561eac2138e1b1dca2ebc1ac841d015e3fbc1ab8a3d1f663f1c05681831c1e1d3c0178509006a003c3d584271dca38145d7837306b210740578f230012292405e8fef06ae28f47d98fc714aa294c72383051616072c2f380ff012e0f9c0c5803114220ecc1dc83b7027a135400b853d0cf600ac4d34031887e3cdc3c585a902aa00c201ac61d0bba3cdc0af85a90316091c21f851f0f16050c0aa8035045902b634a857f015a354a060c2e90a7617bc14b84d3018100d601a813a816b05c42e881650c9e11c439686dd105102ce2ea81e0815f2ebc1b985e2815b103469e40ab8b8209b2015c1c70055022604481648147059c38b406181be2e8c14580610882075a039cdc3174a06040398134813309c413f405f85a22ec451e403b97f606fc0de8ba515b6233c51e8ac3107a294c52a8bb100be116c1748bab0f5600ec59f896713ca1774070813d125a1e8c2a382dc80772e9401d805e80f70d742c4856d0d01008622d8bab0f562e8c06880e903be02a40598020807706ec0db8baf07a62b6c0df88cf037a20f422d8bab0f562b0c2ea8a3d176217bc52a8a5317f624bc48d80990142028c4be812d032218242aa8ba30d6a26fc05488ff015a00ea02fcba515b606fc0de88cf1586175451e8bb1107a17bc52a8a5317f6017c59f89670f461ce40ef80a70f9a1014295816b08d601e405585dc80bf2e9400481bd001e102c7728adb037e233c56185d5147a2ec441e85ef06ae3f1c7d98a5514a63fbc0dd8bfb036e370c0d58e47175e3c8c1ac83d300be2eac3d580991ec2028479b80a312fa04b403d805b04960abc6a982850a061e8419e8507050e147c0a1822d02760f1c7f3878f0e4216a408c80370e9d02ae3d58baa814f2e8c59f85ef015e10f45d5852b0f56177423540a38e721dcc010852b07ea178a050c7ab175e25cc5088b6700fa1ce4243854301b502665d78adb037e233c0de883d1586175451e8bb114aa06ec5fd81b701be106c04c812d139e270402d860903462e8c0b1806306da10f460780e5023502665fd88cf001e2b6c0df81bd107a294c52a8a3d17622b0c2ea8aef15ee2ebc02f8085037606dc1e9841b0bc6037c5d587ab0bde0614010805b0c3e06d41b881730cea0f74144865910a20b9c298849b0802164419340219746077c010816a810b2ebc20d80df001e2eac3d5897316ce150c0b1861f0cf60624055407d8c3e13da03dcba5070e01ec6a983631a7901de6e18ba50d2a15fc039cd531a7a013e11a8606801f003c5d2400790a2001a007ca49009e003c5298a550f45013e5d7804f001e28f45d880e30b6e2c845298a550ee5017e3c481750cb1)))) (q (q (ReplayFast.packedGroup 6 0x446c8ee506ae3f1c7b08dc303562e9400780091c8e2eac70d84270016000c767840b068a140c19e800712e625f44bd8f37038e141c51e81b51f66016c1438d530a3e04d4702824b1c1e1ed43a787a100e200bc79585a91e7e1c84008401384e6163c0ce858b0f1201e41418ba30162004c412806d025208942e0400780062eac5d7800111b2003c01d80091c8e1ce400380090002003c7918ee51b8606ac70d8bab084e002c72380031d9e0d142058503067a2ebc1ac88d906ae3f1c7b08b3d1f66294c52a87410ee634f45d18d530302189c12581051c0a0a143a7822b0f4201c4017878b1e56142425b8565050e12ec390851f0021001e2ee8a5314aa1dcc0038ba3156a14b404f828b07a2061c2f7847d04ea159c0bb852b02960aac20287bc80231c343c78fbb1fce17cc0a083ed027608b2003cf61002d000e5d780010076370c5d2800900be000c003851712fa25ec0e38a3d036a2ebc21485e311b22b6c02d81f3174617bc068828b07a2077c39682ed02d60adc3b782e105fe0cd442240079e46003c01480091c8e06ac70280d5050a1e840cb833d175e0d645d5861d1e6e141c21483571f8e3d842ee8739147a294c52a815f1f661dcc1438ba31aa60a2c01b81df0e9e00bc2d487210f1e06547f781210fda178c29583d307761192001cb11175e10a40e58093167a3ecc70283591e46000446c83571f8e00ec004873900061454016829300de168c5d187070bf61abc0da4003801e00a40048e471b8606ac06a82850f42065c19e8bab084e386c46c8ee51ec23fbc6e980ad0306383c3a7802f0a120a1c0ca878f0e4216a42b28f371e561bf40aa8a5314aa34f43c5807d01950006524800300022e940038a55002207ec2198ba314a61e8a008ca5500f20a0c06f8a530f4600cc0ac85d50079001e001819d0b1e002401d88c700022e9456d800f006a295452985d7005607ca001c001000e2e94463800f167e2b6c5d580110c5e1c4432586090b2a0dac001873080232eac3d5800700022cfc5d280df12ce29542ee8a530f46057c5d180310516077c0b581790bd20532001cadb041d0006000800308b62922001ca49000214ec2f782e914aa294c5d587ab175e07ac21c841b015e001c01d8ba50032000c0088001175e002401d8007001e292429d85ef174a2eac3d58a530032000c3448f231c8e38146e181ab01aa07ac6e9852f0f6a1e847678e1b084e002c1a28e0f0e9e09e419e83590136142476c82e906ae28f47d98fc714aa3fbc20d83730872233c56d80df15662bdc577891b061a34f42bf843f0f160a847958565048e147c0a1822d02760f1c7f3878f0faa3cfc79b8973095202140ae85430466022c030401185ca1dac0e3812d02ba01840b5806b0956015c022809706a20124077400d801a2e92001cba5175e07ac29d82e914a62eac3d5841b015e037c1a683470d86006c03080110012003c524853b174a2ebc0f5841b015e0ba41a386c30036018450c8a5314aa187c1a68dc30356374c2978357147a3ecc7e38fef119e391c559892f00b60644096817300060c6c79b8147065d004617281c702e601ac33a80150636025c0cc81ed0215003642080e680072ebc1ac8f231d9e06ac70d8bab084e002c1a2824b050a1e84127833d0a0e02b4086874f1db2026c2d482470a3e050c116813b078e3f9c3c787d51e7e3cac150878b1c0a10fa000cbaf083602bc06f803b118e292400182830b1e06740598001022a00cc05f82eb143224c2000cbaf001e2924001800706ae002406f803b0506381420d80af00f2062c00085311e46102c7728ecf1c8e370c0d580d502a60d14281833d0b1e06742c580b3147a3ecc7e38a5514a6231c1ac8ba51fde0b946e981e10ed6071c29785390e8604b470787b5015a1e84126811f00e214247958565048e147c0a1822d02760f1c7f3878f0faa3cfc79b8a11001a2ebc1b9841b01be09cc1388129063a025c07e857d095d003621a837503ea0094008816b064203340414003801e292452a8a53000e231c5d7841b0012037c5d28e4717561eac00e8abd0a5a17bc01c861f00b606d40968675095604e420480411ba61cb40078a491f8e0d5c791800708163b9476780091c8e370c0d58e1b1756109c00583450a060cf45d78359174a381406a82850f42047c2848a3d1f661eac00c80431c1e1d3c0388f2b0aca091c28f801d0b72231c1b98adb001a1cb40078a491f8e0d5c791800708163b9476780091c8e370c0d58e1b1756109c00583450a060cf45d78359174a294c70280d5050a1e8408f8509147a3ecc3d580190086383c3a780711e561594123851f003a14b42f78abd156a16e452a88c706e6106c56d803b12e628445b380770a8610fc07f8087014a1e2c0b68d3d000612dc25d87d50f1e3f9c0a081dd02760fb42f98fbb02f608e46a98d510c3e016c145805302d20ad42cf400d9e6e3cfc3ea878f001a3f9c13a81410046077469e813b0afe0fb421f85f30f16012a01cc0df174600e414581de80973eec25b807e8087370c0d58dd30a5d00765d28dd31fde3c8c2058ee51d9e370c0d58e1b1756109c00583450a060cf43d58a4906ae28f47d98fc7175e0d6470280d5050a1e8408f8509003214bc707874f00e23cac2b282470a3e050c116813b078e3f9c3c787d51e7e12ec79b84b700ee) (ReplayFast.packedGroup 5 0xa7c2374003800200ec5d28003000e003c4b38739050606742c7807914aa236456d82dd094e10145d1852b01620f5c0598a5300222b0c015803c800f00247238dc30356003c000800312ce295459f8bab14a61dcc6a98135055e092c14287a1032e1ce45d1828b0c4e1eac3938b61147a3ecc30c8f370c02109c70d805d11b23b941ab8fc71ec22e940c2840b0e820b740978d3d080a0414295874f08fa1f4c0338fef1ba6107c0aa827b02ae3cb470282088007236401d8ba50012000c005828300f2163c0ce858b14a62954003897d025a071c0b88adb00b607cc5d185ef05e2175c06880b1053e13442e88825016e02aa003cf231b8606ac00580090506000400787391c0a03547238a5514a61dcc6a9813505961ed43d08197067a01e40ef86691746189c51e8fb30b1e06742c58003175e0d6446c83571f8e3d843a08d3d02561df40178509050e147c00380090506077c3348e471aa62e8c3138dc31a7a04ac3be80b1104a163c5d783591e4610a402f8013012a0f9439485cf03360e6c223808080270d5c7e38dc3035603540048e471aa604d416587b50f42065c19e802f0a120a1c28f8ba30c4e3b94007818b07ae3fbc0a18dd3045a094409d81551e56118a003c0711e56159400387211c3a1e3c1158fe70f16050425b822d09761c2c09d401183f61eac110400b80062ebc1ac8f230002236477283571f8e3d846e181ab174a00247238bab1c36109c00580111d9e102c1a28503067a28f45298a551f66004c4b9897d025a3cdc0e3805b0a0e2e8c6a9828701a204d428f824b050a1e8408f80071e5601c43a78e051c1d004e51e8fb314aa294c7918ee50356386c5d58427001600247238ecf068a102c281833d175e0d6446c83571ec21ce43a087731a7a2e8c6a981810c4e041412581e90e9e1e84038802f1e5614242b2817d000d00465d78ba500be004428b897d12f6071c0da8171175e10a42f188d915b6016c0f98ba30bde034414581df05da0adc0b5876f024a0b8417f8093065200fa008cf23005200247238dc30356381406a82850f42065c19e8bab00062ebc1ac800111b23b941ab8fc71ec21ce451e8a5314aa3ecc3b98ba31aa6189c01b874f005e1424143851f000e3cac0348d3d0e81001e5d1828b175e0d6446c83571f8e003c7b085650e421e3c7f38141045a04ec1e383ed1fde17cc27e8fbb0e1a3cfc79b819f0141000e01d8009000607ec3d586c704d5000e5d7800111b200ec5d2800900060a0c2c7819d04d62b6c003897d12f6071c0f985d70ba205c40da400780120a0c13581f511b21ce404c826700261c1c2fd86af0369000e5d783591e46)) (q (ReplayFast.packedGroup 4 0xc5d08bab002100265d180031742009a001c003175100160818baa8007000c5d28ba1175e15ec5298a550fa1000e4638ba717422e9456d80030bf200140f9876b036900165d38ba100060dbc5d1828b13de231c2fc8ba515b621040478a3d1762295c5298741036a17bc3e881c70bfa145c3c08673055a209c084800d125605bc3c18ac3000a06f402c816a80072e9456d88c7174e000c0f98a53002a071a001cba7174a2e8451e800b082e004c00180eb087a2ec44208611011e0b4452b8a530bde27bc00487d1036a071c37384910f02003c0318161028900565d088410c2227bc004400380062e82009cba51742000c5d1401192e619e40da86a30891002e5d089ef174a2ea45d088410c2200245298ba91742023c5d288410fa2002a007c3730381002e5d281c703e100265d086530659000e001897d0819001e4b980b88007294c52a80470369000652b8001176228f2000ca490002000c22d853b175617bc3d58009167e259c2ee8a5514a6057c3b980068013000c29d85ef00022364004801f000e17ec03286af036900265d2800311b22ebc29d85ef05d20acc004897d12f6071c0da805b1746001c068801b02be0b3c061846f00f61b0a004c0030a7617bc000873914a629543b98ba3000e0a2c0af8021078202a2003cba301a2) (q (ReplayFast.packedGroup 1 0xc0008ba6800729245d08003000e2e945d3800f147a2ec4005800d175200240018ba1009e03ac21e81b9058a0012007cba900062e84008400d9752) (ReplayFast.packedGroup 0 0x1752))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808080800a000000040000000000000000080008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808080800a000000040000000000000000080008000000810100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808080800a000000040000000000000000080008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 103, 174, 205, 207, 219, 227, 235, 243, 250] 0x40808080800a000000040000000000000000080008000000810100000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
