import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23646b8d5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x110619268))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2444788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdf5b724c)) (leaf 0x1141bd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x105145) (leaf 0xc2d7e23c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x5d03a)) (.fork (leaf 0x1b62744d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf8dea25a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xda1ac2682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb1d5c2b6)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe95cb252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x20220438841) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c244)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x131832)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d21a433829) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x17a2ec568ab)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16224446889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea394628a5)) (.fork (leaf 0x1021e43b869) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc9d8c240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x18620c21803)) (.fork (leaf 0x17a2844e81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xff5f725e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c6785f)) (.fork (leaf 0xde19c2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb9d6c236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf0dda256)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10ae0e264)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433865) (leaf 0x13583a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee35c5b897)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12781e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ea1d432835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc658523e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb5d64234)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2644b893) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xed5d3254)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d239c54869)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd55a3246)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e891) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1328b4)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c678c7)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16625449883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe6dc6250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x102a03) (leaf 0x13f84e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcdd94242)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4d897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10815f) (leaf 0x1025fd260)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61d439863) (leaf 0x13b846))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11d88a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x20238460881)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf4de2258)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2344580d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10d613424)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe05b924c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239471865)) (.fork (leaf 0xf21d42a835) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc4581300)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x73066)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfadee25c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1121dd)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11a804)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xeb5cf252)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c728c9)) (.fork (leaf 0x18622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x123816)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1422741081d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x105e04406)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61b43582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a22c448889) (leaf 0x1458da))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1288a0)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13466127c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcbd9031e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1005f93f0)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c436831) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbcd722e2)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023e478881)) (.fork (leaf 0x1422644b889) (leaf 0x14a864))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12c828)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2444688b) (leaf 0x142854))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xea1942a845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21a433849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da394568a5)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe2dbe37a)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc7d8830e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744d81d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12f82e)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb7d68236)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeedd63aa)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x124818)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x109e0c264)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xda1ac3284d) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe7dc8250)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce38c53867)) (.fork (leaf 0x2022043f841) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x122814)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13a2540e815)) (.fork (leaf 0x1be27c4d88f) (leaf 0x150870))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff260)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xc0d7a2f2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x87)) (.fork (leaf 0x17627c4e89b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12d8aa)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdd5b324a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10e615428)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 15 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdfdb824c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d432855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10c145) (leaf 0xc357f2fc)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x6a054)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12e82c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xda1942682d) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea5cd252)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd259d338)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105603262)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a432849) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe45c1380)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcad8e240)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1322240c809)) (.fork (leaf 0x13a2544681d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xffdf825e)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021c437831) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbbd702de)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023f478881)) (.fork (leaf 0x110197) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xba15426845)) (.fork (leaf 0x1c629c51883) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda19422825) (leaf 0x133836)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235464859)) (.fork (leaf 0xe21a433829) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x17a2ec4e89b)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144858))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3a472865)) (.fork (leaf 0x108175) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc758723e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4a81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfcdf225c)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb6d66234)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee5d5254)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd5da4346)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x153876))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10960b264)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b43582d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1a233c668cb)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16625c49883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe75c7250)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43d86d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xced96242)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x128649276))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbfd782ee)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x85)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xf5de4258)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2744888d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdcdb224a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x10de14426)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 26 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11f80e)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x79072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef3dc)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10a16d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4d62234)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2744a815) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a8a4)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c72869)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd45a1246)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x106e06262)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61ac3182b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba354668c5)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12e25449883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xe65c5250)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x121892)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbdd742e6)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023c470881)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf3de0258)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744688b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10ce12422)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1d21e434867) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c578a7)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224447889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe35bf37c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x120810)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf625e)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1de1bc35867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb8d6a236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12b8a6)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844f891) (leaf 0x154878))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10a60d264)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2644a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x129822)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043c861) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd0d9a244)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e27c4b81f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e00260)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x11e80c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x5602c)) (.fork (leaf 0x1762744d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf7de825a)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12689c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1348b8)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e2444788b) (leaf 0x144681286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12be50278))) (.fork (.fork (leaf 0x107145) (leaf 0xc357f23c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf95eb25a)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3746689d)) (.fork (leaf 0x1da1b43584d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe9dcc252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x20220430841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd1d9c336)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x151872))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1318b2)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432849) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2ec578ab)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe45c124e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43b859) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xca58d240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x108a0f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc78881)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf15db256)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21a433849) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x14227c4e89b)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x146685508))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12789e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ca38c52865)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x109147) (leaf 0xc6d8623e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfc5f13e0)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3384f) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb6565234)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeddd4254)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd5da4246)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4e821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x108e0a264)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21b43584d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c678c7)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13625c49883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe6dc638a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021f43d875) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xce595242)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2844f89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd3f8)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbf57723a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x5)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf55e3258)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23bc678af)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x10de14266)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21a433865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1da394718c5)) (.fork (leaf 0xfa1d432835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc4d82302)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x7506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x10616d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4561234)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12a824)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x123896)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x14227c1081f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106605262)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe5dc4250)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x121812)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021c434851) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e470881)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12c8a8)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2744688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xde19c27847)) (.fork (leaf 0x15a2a4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10ce12266)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21a433829) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3945a8a5)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16224447889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe35bf24e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc8589310)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfe5f525e)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb8569236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12b826)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x124898)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x109e0c416)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13a2644a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe7dc838e)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043e841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x122894)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1541a815)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1035ff3fc)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc157b2f4)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf75e725a)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19a2b44680d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b452825) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x134838)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d432835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc3d802fe)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x6b056)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x10f1dd)) (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeadce252)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd2d9e33a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04262)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61b435863) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615429813) (leaf 0x128820)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43a859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcb58f240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x15222414809)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xffdf83ee)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c436869) (leaf 0x125643274))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023f470881)) (.fork (leaf 0x13225c4a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf25dd256)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2444688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12581a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xda19426845)) (.fork (leaf 0x1c62cc51883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21c434867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe2dbe24e)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21dc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc758730c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a26c4681d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfcdf23e2)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee5d53a8)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a472869)) (.fork (leaf 0x15226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd65a5348)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10960b414)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728e3)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe75c738c)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021fc3b85f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcf597242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xba1540e815)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc05792f0)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7)) (.fork (leaf 0x13e2744d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12d82a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x10e615266)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 26 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c64859)) (.fork (leaf 0xd219c32829) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1be35c4f897)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe0dba372)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca38c628a5)) (.fork (leaf 0xea1942a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11f88e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfbdf025c)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21bc35867) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb5563234)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xecdd2254)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239c64869)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd4da2246)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xda19416825)) (.fork (leaf 0x14227c4e899) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x107607262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3946a8c5)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13625449883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x101153) (leaf 0xe65c5388)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcd593242)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x101dfc260)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11d80a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023c460881)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf45e1258)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613266)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d21a433849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1622bc568ab)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224446889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe3dc024e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da39462865)) (.fork (leaf 0x106a0b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x120890)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x1422744a81d) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfedf63ea)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb956b236)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf05d9256)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10a60d418)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1298a2)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043c841) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd159b244)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x103e003fe)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc32835) (leaf 0x13c848))) (.fork (.fork (leaf 0x102145) (leaf 0x11e88c)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x5b036)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf85e925a)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x114a27)) (.fork (leaf 0x11318d) (leaf 0x143856))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdedb624c)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b3))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 3 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x377419d8dde8a3b1ab435582a68a3725f431e8a1f0c7508865fd822117f914663d18a350f41145e39989251151130626089848a131c2c36d44ff8d462632254c33b0951024e049897f0ac2261a27ec33b06ca12a227ac3bf085d0ac615882ab0549138e16a84d70e821ea212dc7f504b61fea270c15307f5137e4bf8147042113764c3874b0fe9136e4c3893b0fe9136643f8881054d135e3da87af05a913564c383250fea134e49d898c89a3212c4298998899f200c26744c189821f8c267c80705a913360488206899719a450e86628993043408782ce898f24ec4c344c592fe08444eb820c898702444bf893f130d13064c287df04ba1f8a25fc32706460a9225ec2fd06060b3a25dcdfd1c190ebe1d78c5e89730ebc62e44b7875e316a25ac3af18b112ce1d78c5683bb07745ba44a783ba2dca252c1dd16e1128e0ee8b6e894307745b6436986d22d9a24fc36916c912461b48b6288f70da45b0447986d22d7a1cac395169111de1ca8b4688e70e545a24471872a2d0a237c395168111ae0058b3888d30f345714467879a2b82232c3cd15bd11361e68adc88970ec456043b987722ac2224c3b9155d0eee1dd8aa287af0eec55043a995260f5c1d48a84886b0f5c54043c192f2158a148c977052109f64b9827c84f725cc13d413d92e604f21dbc98912761d3445d43b58bfe199a1d7cc53000231520c7c18f0c890e664c182e3008a0baa045c54d011626121cacb3d05e62cfa1b4cb5b16ba0556304860b12fe05544c44343969627445a641dd96d20bdc5b540f596522c9c4e48afc81c7038c589400b80162c8c58981dd00160f1c1e68b2301ea2b4c5718af500160f341d88b2301ea2c945848b0b15fa2bc4570843515a1077657389c715d103d65898ac9137e2b2a005c44901ea0f3457283c715ae0f0456383b9156e07741b4839507320ebc1a1800b1c163824523400b801629521a1c34314c50ebe1da8a6c87330ebc53d439587322a2a1b4c369153507761db8aa881eb0f341e383b107720eec57c8afb15ce2ba45718ad315aa2b245618ab1154603d41d4839515062a1453f8a7303ba29c207aca93151a03d2224c3cd078e0ec45868b0f15fa0f9457a8ae315aa10d65608ab913722aea1f2cafd15ce271457443d787ae29bc16c8a7087af0e5453943cd95b20bd456d43c787620f0456243b1878e0f341d883a9072a2a5454b8a8f15062a1453f8a7303b629c21e6c3bb15490f1e1dc8ab287830f041dd83b7154d0f061dc8ab487772a740018a9e87732aac16f8aac876f0da41d88a9886d30e641b48a8887330ebc1cc8a78875f0ed41d78a6a876b0ed41db8e091c0e29121dbc00b14a50ed61a18a6087630da41d48a8686d30e641b48a7687330ebc1cc8a68875f0ebc1d88e071c0a290a1d8c00b14a10ebe1a18a5e87530da41ca8a7486d30e641b48a6687330e641d48e051c0629021d4c00b149d0e661a18a5c872b0da45328395073238046ff8a3c8733002c5254395868629621b4c369072a380c7008a3e872b002c526436994b60d0e4bb8a56801725cc5244009801227fc0054341801227f4005433b801227ec005432b801227e400542f9801227dc00540078012278c0054005800a26a400342f7800a269c00342f5800a26940034003800a268c00340018002268400142f38002267c00142df8002267400142d98002266c00142d592f225d44ca42cf92ee25cc4c942a792ea25e44c842a592e625dc4c742a3801625c400442a1801625b4004429f801625ac004429d8016259c004429b92b6002a14cc95700150a5e4a8800a852b240c005428f9202002a143c86d00150a06435800a84c71d8c003425f8ebe001a12ec75b000d096e3aa800684b31d4c00342558ea2001a129c71b0005090e38c80028483184c003423b8c1a001a111c5e70005084e2b88006840b15ac00341fb8a6e000a0f6c531000507ae294800683d3148c00341e38a42001a0efc51d000d077626f800283b7137400141d9800e136400241d7800e135c00241c9800e135400241c5800e134c00241c1800e134400241bf8006133c00041b18006133400041a58006132400041958006131c00041938006131400041918012130c005418d80121304005418b801212fc0054183801212ec005417f801212e4005417b896e00220b3c4b300110596253800882c7128c0044161894200220afc46b00110576234800882b70ed40044159854e00120abc2a5000904a61518004822f0a8400240f9853e001207bc29d000903be14d800481d70a6400240e7852e0012072c295000902f612f8000814b097400040a384b60002050c2590001027e1298008813b059c002409b82ca001204cc1610009025e0af8004812b0574002407d82b2001203ac157000901ce052800480e3028c002406f81420012036c09f000901ae04e800480d3026c002406781320012032c0970009018e04a800480c301d4000405f80e6000202ec06d000901360358004808f01a4002404580ce0012021c063000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb7c04885aa82570bcc0bb814d02551a1e00087730e921c82314c38d0c51179e1c68985124a18a203bc2df00f601da2e4c97d0ce2179a2e1c2df0152024403b45b3842e04d42e185c08adb24fc4bf893b128216cc4c4452985be16aa270c5c9131911b64bf81470ad90986000826b07860982229c93b131224fc4a084e112fd002600485288337114c1958413061211b20ccc97d033227340cd46858e2a002447e886712c111f64c689f508f914d629a810684b7096c4c3467f8db62602053c2f5014d0fee1fd89888c8b19144be434f869e2612339c0010e4119be46089888cd722fc4c446698ffa261a333c7ff130d19863f089848783024c1e0465f8002098232ec7e3130914ae001852a8cb71e444c143bd85e604aa1a6c34d13090d461a8898486ab0d544c242f985f20ef21a9c3531309185617b86148cb30b7c03b42e385c6260a32bc2d900590b8617089828553001415443fd87fa2622202c4051311100e2018988880310044c4416985ee05a2329c32b08d9067e0cf897c885f06644be419d833a25f212bc42f1315082e105897e841b08344bf4209841225fa003c00704ad083e107897e85d70bac4c142e985d2260a172c2e513051906320897c8c7718ec4be46438c8625f2328c787130518f631e897c8c9f1e244c1434186822572326c78d1305192e3fd898689f71fd44c3447380122582232c91513190eee36d89808083104c20c8996807f010401f898309f625f2057c473015e2cc45948b27022902be3258465015e0eec5818aeb089a17bc2fa844907ae182c21a8a7d135e29fa325c46515fa2c041dd80af95ce02bc57445519a2a154468b4197832e25f2324c2c1058e0a9231fc0b9016e0a9231ccbab0cea2eb231bc3cb0549139616c876b0a22139231ac0ad0226035a1dac66d0769132e265823b0ce20b52319c04d059d18c64c589f1085d182e3058a908c0318046e9462d8c023742232c465163917d62fa8abc8bdf17bc566405d930600ec02e82e48baf086410b8983059e09c42eb82ea8c5707d44e981f88c5326141c883971306188639987e68c2f33141828cc68bd70b7c19385ea8c272fec3628bfc8c2334544048d168c1f260c17180f705c9183625f838d0705181e34181c705aa001416745fb98720da461b446b9812302c5fd8bfd17de27845f34467998a1edc66342e785ce260a22ec0d51382034a225c8fb08ba26221ffc98307cb0bac4d682e6879b20144008998878f03744d680d8876325fc10a820e872b13bc3c443698e1e26021a1c6070cc10c46070855e83bb0d84404898482770ffc4c440e385b21392070c13b0bf625f205dccc50622331a005c3430c1a07741b483b916b20e54233844b00160ec41e383cd16722c9c59d8ae707ca03845738b2701762ae2070cac115aa038c5738b2715920382071cae315a22b8457b8b0901c62c7a225c44b15e211ac07a8b0488cf11ac07a846716122c840058b3a8c1b05d45c14343972e2e543068b8506862e1a306c3b916aa127c253847782ea2e021dcc4770c1a119459083b908ce2c2a306cb3708ca2c6c5898b351652272c593446587722c1c58283e507770ea457643b98752112c57943a988ca183430783b90776182c1d4460f8bea2afa306c5ef159d182e5468515151d18266228007188d181663f800519010aee6468605191a0aec647460593061db464743ad9a8a0eb46a34447888e369c4758da4888f260c2238da511da369a223c97d1b4a111c6d346019b9e120c6e645fd9bda0d046f744699bea00246fb446788962bdc23485ef078e2b4a225c4670bfa17d422545fd8bde2b422facab901122aea0bacb7702ea2ddc4c0862116f105d64be8b7902ea262a2f9c98718e21d3c6394207840e25fa2f7cac901262b2a2f6ccbf19a633546628cc7197227cc65845eb80fe01da2f4c2d505ea0b3a2f3c4f30c89179641d88391331178e00082b304d6098218fc31f0f6e260a2f0cd89082e362a11dc6610476198a2efc321062e0b3a108c21112fd1776039806d03e5176e31f897c8bb318844c044839252120c4c645d18ba20b522ebc983042a085c10d82cf062616c44cb45d58396073415245cb899200e406b45c9924a21cc48a45c7886610f44cb45c58e9a1ffa2e1c9bb03ed170610b813503f116e606c80df0de200f44be45b589920b3c01c80de8b67054410345b1930610cc18a82ea8b57073403b45a9842e072c09681f88b47103420782ce8b3b1f143e582d48aef261439988290aeb24942b74573930a1f8c51787e48ae312f4172456f8fbe26122b6c217041d15ae103820d00fa15a610c82ce8acf021c06a45639b1223346c54561902a205c16a455f83e626d40fb422797f6089c5fe455b8d1e1a344cc45578ede0a9a2a7c9810de2153a2aac9810d451546409880f05a9153e4c086190af21c2c36d454d891e0d3a2a5c7f9130d15265d88bc68a8b2fec10e8bfc8a83217c4c3453f930e24ec3a5853d8ffe283c3fc453b8fce261229cc74d11f2146229bcdb9065636ea29ac9bd020514ce6738cfa8a63354417c8d528a5f3764297433b8676378a297c33b1bc114b646388c5133114a649b871112c1148649d85208a4f19bc33989988a4b0cac29244119b1210446c5452588621024227846c8a471eac50487a88a431d343fa451f93061e2451a87868677) (ReplayFast.packedGroup 6 0x1f2e5948115164d161e2c3858b054d097602b87c884ab097412a866684b3097c12c86668f9300c432b47c7941614ea025c02f0096195a3e2c74d11851efe13687bd851a197a3d2c44b0f490c2e18582ce8f73125c4cb4079811a01e23a0c431132d10d633682d4840b13ec3a08667040a0b521d4cd091a3903d61d480f508691ece1f08402897706e408f800687af12ec01f83d68f63329465c468b97561a2c5d647af9b12237c6c5404381b2010c06a41b3975606cc5d6453d8a7a261a09dc989027627ac20147a9900e154c325479d9ada35fa3cac081045618aa3c9cbab0d062eb23c8cbd117b11b265fd86c917f9158668a85611a2d084e29d82130add1e3e39286728f1b023c053478b8f4a28c43d34789975619ec5d6478798c21cd46314783927612744c443a19a720e8469d476d88161db2091c667040a13ea08ecb29164e047409182ce8f033434690407980f219623bdcc6104ee318a3a0c9870e82199c12f87aa83c718f40f186428ef30774167476d8812265a22ac45513111d965ec8bee8ec7144c29c4455881211542014761930e133c16a87410ccd07a632781e90cb51d7e4c184f911d2193a3aec7c10f7e26623adc0b101660a9213bc73704ee2612395c72b0d0d1d664c18441007a0b8a3abc20b13aa08323aac2a70c46038a3a9c97d085e273c0cf41278d5a1874397851c824b049c09289968ea325f422081390ea205cc0cb475192fa110409c826b0e7a065a3a1c4ed01c5188e3128623054d1cf60b882a48e77266429688e11159187630f861d054d1cbe27780e2829f053c1de416b826205ac1de472185ca279c174471f8e4e19ca38ec2a50baa04aa0ccc8c911960b5201dc97d035e00ec0cc4637856e02cc38043c9879218da2b3c2390acd0936122824d132d1c6e38286e70cfd1c66134865e8e2f05341de4711835606bc167470f810e0d3a384c07b0a511c0601981790cad0e861d0883f13091bfe16482cb05491bee43d887d054d1be643d86ef8e8e19ca1cfc6ef105e0e7c4c246ef906a260a358c439055e095a357c08301b11aa66b58d7c896f358469e84b68d4f346469546a199de342a34fccef1a091a766658cde8d330aec65a4697994232d22fdcca1197517ce2fd85f28c17300460b460998023072303c49f17d518165ea8bea8c032f545f8447988f22f1a0bac175174517f65c58ba28bd305d45ce45cb97162e722b2c4b30d62346a259c4b30d5e341a259c4b30d5233c2259c4910d4e3382248c44d0c123332226c2bb0c0a32da15dc2bb089a12442598c6885770aec651444d8a6e11343508c2e8a6f12c434f8c188963128434e8c028943127c34c8bec893f127c34b8bd6893f11e43058bc888f30c842508bb2864305d423c8b9e82eb11bc0ba8b8c8563007400d80ad0b9500b6007800d05b2015c158802c862f0c843dd87c3062e17a2231c67b0386181a1d9c9490e7509464aa8564828309440a0429387660a4a141c463050504fe231813e84ff12c413f43a98752127a21ac3a9162e10d42fe8b2e88df0ea423785371631111e22386008d671acc30046ed9b0a365a372cd871b291b8e6c28d948dc3359c6bb46df9ace35d236ecd350a611b6e6898d268db3344469346d79a263492369cd111a491b3e6738cfc8d97330466b46c79986335a361ccc319b11b0625a8cac875f308c1d746bf984a0eba35ecbf918191aee5fb8c0c8d732fe460746b7979e2f82005c00b177d129e0058bbc893f2c5c23743a9893e0ea4577449f95d62c0a234cde508d111de6f28de8815f02bc5d34449815e2e92005c0af00162ea21dcc449171d02be35b8477094e127c05783b916ad1ade2248b928d6b11245c844699bce11a219dcddb067518066e486008c5b371431644479b46111a359cda1088d17d66cf85f48bdf36742fa45319a8617ba25ccd4109710eb669f8531075a352a298c5311aad1ac668186af99da1aa666e86a79992182665986058576327a25acc6f0969129663684a4894731ac25145f398ce124215dc4b30576181463285f318e918163028c8285770aec64843af986a0eba23dcc3308f511c661884708bf730b422644b38d4212cc3048c2b0bf630ea304c60918911a8660a869f97fe1a765f4869997a61a5e5e2860b975e12865cd847982ea2e22237cb2d086905d62fe8175094211e45a78b2b08dd05d60ba8b7a8bfb2c5429bcaeb15fd0f5e53f83d6897729f41eb4469897611a42fe8df288d311a46fd44bb897614dc2fe8df08a6f11a46fc44478a6e36dc2238dac8a6f14dc6e045f58bea36d42238daa8beb14dc6df45ef8bde0eb46a745ef8a62356a25cc4b9075a353225cc5311ab112de25b83ad1a9112de2988d54896b12d425b85f318f912de3028c8a896b0aec64c44a5894a12d42f98c7a896b181464444a58576325a251c4a3094a17cc63c44a58c0a321a251c2bb1929124624884a30be631da251c6051909124615d8c92875f0ebc24885fb188512463048c5088f712e423d85fb188111ee3048c4e88e312dc23885fb187d11c63048c4c889b12d422685fb187911363048c4a8893112425280af16a61242224c17516fd10d621a84a308f611c45a8443582ea2df21ebc44d0bde17d422483d7086a182a1e9c3d310f2262234acdaf089636c2347cd3b072634e2346c861130d15ae2b5897e8b57))) (q (ReplayFast.packedGroup 6 0x177c3e18876920b13bc482490b9b12362c2f0890a829f0f440a7485390a62612390c721130509ee13b827a84f309dc4b982788e7309dc4ba87388bfb1ad42fe496d811e04124b5c7290fd125a649d846492cf0f3c1e882a492cb10d44254963924a26324b0c74d1311257e09c897c92bb1ccc4c147bd879e1ef24adcd310971256624e846492af00cc06d4955807e13ac06d495389f200fc17149518fea0baa083c057020d1d7e399875e8f930e8436f416d815605b43e4494f8ac626224a6c31b063e265a4a5c32108f215240d98b98926f24dc4c386111309019e08289b30211018e031806703e90f1e04083c684fb09dc13e49499a3a250e4388d2d075915ae4c0802100320eec1b48a290ad6023c4bf4757804200644bf8569011e1d5a4a0c75712fd01b6036807303e901ae035806f03e910d63388434927b116c4c4424184820b523c6c021003e00642b4878c9237024c2ae891a926f34541b38d16823b008400f811c8ba317442e64933925a0d0218fccc5063e331a18dccc7198a0c6c498c46713051a9e66289f3198d12de35384b6925f262c220892e8aaf1dc42ab492f8c4e095a2eec1290bba0b3a495c859125320b4410419d92fa067c4d8819c924704a4167491d92fe2f94309888997de3012113cafd1111068601b81af034108861138221132d1e36264878c8ad3085c2b4439b8fea0e6a48dc0a7043225fa48bc3fb01de100a23ec5f71151073e4c68499039e11f2489c03305c524460888113008213223a0c4370e8111ae605846b17ca2fba270c93b09c1243e288890d8c3613ac071490b883a265a482c61b09c9240e1cf883305c1240611f85098a122602173c98305ce279417248ff930610e42b845d78bae10e44c140a9815202ac15248fd8c1e0174167457790de35c21d3c0870aed0e6e21985c711160e6c1d382f891f7151c16a48f39312116c1fd48cd9312116c201441f883e23344c4458f8b22163c153410181fe2704080414f82ee053a39ac08901b509de13b87351305237e34d86a311bd175e2eb89828cd726243378a1d0cd50146028853491df249443988d891bf234c4bf48d592fa110446a48db8f9a000c16745d78e4200e42eb48d99156286445848d5807a065a2b8c983055e15c2469c12d042e157a1f2c0390fe103e607c812907c923463a58672918b08d406945938b06164c08788c4919f25fc10789bd0415232609888c7847207c238fc76f0e3d231601c839d01b5230e1ce88a09183176412b48bf93021a6a45ec23f03e122ee4c1831d073a00e417248b7807e146a37ac6f50de200e406948159302092c40a43b791f20eda2e2c8510b8922ce01c82ce86a326141a8835500fe09a415248af8206019407f425f9962333c6688467193a1a5a0f4c65b03d2097c16a41c781aa01ac06b41c397562eb40e181c7059d17462e785d09143260c13a843905c5227e0cb8095085d025e0f8809703e9223e4c1826f05d5222e0888113132d051609681450779222623787ca8e5f162430f850f0e5d0b864c182e113de0ba243cc53506d61fc2284c58d0a1121de17b82d48f8f1bec38f47878e6a1f8433946dd930a1f1c33043a187421b7225bc787074212da1d6c3a107591ad63bd86b48be71a3c2f942bb8ef61a3c1eb82bb1975128e34784a289631dec1eb84b11839129634784a48d831a3c36044498ef611221dcc77b077105d61eb877b02e902be3bd80ae889b1dec34783d708991a661eb877b0d1e1a62303c77b07ae181a250c77b07ae1282259c3d70d1e1dec259449187ae1dec347849119bd17a61eb877b0bd114de3bd83d70a6d1ade1eb877b0962305a23cc77b07ae11e2190c77b07ae0c82237c77b07ae11ba07ac77b07ae03d224fc77b07ae127c5f846b380161ada34ac6950d65111e34a84468beb1a542fa45ef8d2a17ba370c7870dc11b7e3c386de89730e8425c4531874234dc29848718f0e358a437c7871ac915f62be857f054d210e421834081bb043c01b80dc90db05441de486b8722010a434c783130d21964c48153041d20d62a28c088b9325f42e484f30ce220d2430c7f505f2265a42dc0db1356036242bc7490f1d214e3308a2d0cb921360568104909725f432288359432176a18bccc5062e331a418c39100660352417cbfb04662ff2412c983060600e4174482385660ae4152481b930a021c247834c902f263435148158d4625fa2e9cb290ba62c9a2fcc0e10bf207e2408c11b0232171a405c9810d451ffe4398199115d129e37d84a7054d1ff66c487cd1b151fee1eb877b064218e42a447f98fea0b923fbc23901a91fd617f8301132d1cde3ba834b90a22082045c7370696022c2b747f3810e02242b747f181ae26d406d47a98f52261a280c50109ce038a3f7c98b088205bc12b47eb810208640fc47e782721f9a2b3c03d073a159a3f3c03d088a06823f2c9810776162428e47e38c2e32e464d8ca48fbb0cec316852f0fb91f863b3876b054d1f6e46684211311129e49287291151002e3bd84a70fc22e643ef87db00151f86224800a8fbf06cc5c24787931635741e98d5e8ef72d2c0708b4c8d2b1a544c5468f8ef61e1c4c143a18d1e0e844c147dd9bd611a23edc3b9015d1f66032806301b1162e2c5850d0e5d1f5e31c8b868fab11641fd47cf92fa00c421d8139032d1f3646f88dd05a9) (q (ReplayFast.packedGroup 6 0x333c5058cf293fb2494506491d97b62f9448e8bef13f928de6848948946b306c2384a338a922f6c5f74a2f92b61b8c2bb8d811b2217bc3ee448b8916265a1c3c983055a0e1c3fa82e892a3260c15689508a6f14dc2f942138e6624941094a2d9b121f346c547018cda17dc320405580aa02ac3804a2b80da0a9c514c50f01c509261248102944f222c033402d806600b2512c0330cad288e30b8c9a943f1a5c34e4a1d93060e441714a1b931a1a6a50cc4c90a6908965fd822517f9285e4c086a28ec3023c1674507930e217c3b044cb876a0b5428384ca89e725f433884f30bb528465cc8a10942b15bc394857c942317a45084a138a22038a0f6c1ed054d1bbe39486ee942315243eb87fa88e7218c2394a0f842a0842506c7330add274639487490ce519ee33d868305a9252e098899490df1ca437c483590d21264232422f97f608bc5fe47bb829605a2024c02f00911a6634c869c8c5b1eec16a452f8c5a14ba3fdc83513a2252a1d6ccdb106a27441d646cf906a27443fd469d99b61a7215dc83513a221bc15d44b193a220d425846b799b61b3a299ccdb0a6505d64e881748d33274441a86988c0f274441a86068943274441a84a08967336c41a89d110de12ca2f4c9d10bd114de4e888350a6d1ace4e888350d6d11e64e8883508f10c864e8832081eb274407a4549906a152224fc83513a2127a235c8350d65002e41a800b179e2f8a19dc46b067514be235852e9417336c6714a09906a2f32503c8351795281666d8ce49407145429a4a0185d60e640ab85688093012432b4951870e25421dec143077912464c183910eb1113641a8cdb13a2113434e86c509211f7623584470fb927fe2a28be48f9b26cc17a87cc93fb301c5e8860493f7249404389848c13182423849f9931a1a6a0cbc445032d27de09989b8813b056404e82ce924701c4026892293931ccc4e446c58d4e32c2235c98708d626246ea89451bad11ae6ea849d1bad08ce5fa846a844b1b14112897e845f08cc11782ce906b2f040e846a592fe2f9c5f9883483a3260435281d112fd27d62b4862a808f011c16749f38e161f924f8c8bd0cfd27be2bb8d8093db1dcc3ba82a692270e7448949e7873a279a39ec1730e7916ce2d989e493d7182c2f948ff93060b3c01c88fe93d309d417549e780720bb24f2c569059e02140fc49e397a215145ec888893c304e43f5c2390fd51d164f8838284c726244c387450cd6098c29e49dd875602b41c149d993a22c4c3e583209257160c49549d58ce60a9a4e9c133025511be2b48210844f2744237822693a32b9c05a8ae893632f6c5f789b0939f1f1c65e49cb8e1a23dc239422b897a08ac3fa45d3826e07ca237c46f01ea174c58949c9930a20a429d492b8de20eea2c5c7710b151e9e04480870cc10e3e070813911510e1e1c3838e8ef733142ef8cc68d1f11c46028c1a8acb331443b8cc687af145402b87a6875b21bc1d6877b0d1e0f5c2b28d2e88e321bc23845f390de17ca23dc86f08f51afe43786be875f21bc1d7444d90de113234cc86f0d31124643784908af715ec49549c78af620cc41049c5890611923d2c4590f49270e1ce8984938302e402a8656937f262c1df82018876095a0fec20103fa18aa4ddc6111a011e46604846b0c261e424dcc48f03e126de241892703e126ce20f87db059d0f4e1e9898a8d232eac3488bac8477144c385823a8f8733143e18cc69363151460248eb888610e445348db8fb6236a120c1e30482190a3d1c7750a221e82221c44311d6260a185c50b0f861e8a05dccc5198e02ec18546458c8a280c32147618f521d824d7c6e70de62662331c50b0ce2198a4d6c9a50621130626089849357001416a48db883e236a4d4c08101bd23ee06280c905c5130647d84c08f1b02043c64731930a200c39847d58faa26224d3c98902a623ca4d2c21b042a265a4d1c08f00cd26864bf82170296233a2ceccc50b3a331a4cfc10d078d26761d580570cae0314081486f985208fc61340af90de02bc4cd8ba0815f02bc5dc499b97562eb44ee8b988e8715fc3a1409f83e2027c0f9499583960f444364993810e08e44c8c1f1131f277c0f7435381ca03ac1a9497b82b2045c1a949798512197a4bbc983087209ac171497582e609724b9c39d007a1172036c5850b120a9a031c06b00da018c053497193060e2c13a839892df34346c08d2112b615da32ec65d10a60e4e1c98982928f347468f86111a021a7a438c97d0cda17dc321474f8e9e261a3fcc74d130d1cc639886dc871f0e3c4cb46bd83ee26ec0fc4355930a0d4c4dd83548d731af435c8bfb17fa2fcc5f389e117c91b864148820852f22a414b88ac839f120c49281ce8dbf260c2e387f887430e8437045318a621b82251c5310dbd11c623884a2889311245dc486f815e2eea370c86f0dc121964378d72896b0eb468c8d2e894b129434784b5195d215e2528caa8f8f129465443ad875a21c225ccd330971063e01f818e893b261c4a3849d12fd1efe12186f88f0706c43e342bf857e0c8c3df470f930a123c387461b927e25fc49d878310c9162e30d858a8fcf08e43f3425d81560972278c4ed09de13c43fb897c8f7b1d9c42b472b90ea1caa38dc71b13011ac6358898a8e030af438044938906124a160c2c10f7905b602a816c81f303e44c148778f76) (ReplayFast.packedGroup 6 0xda40908a8b114d0a3e4c4815311b220d409d83b104fb107420b899684f321fc12b41eb895e261c270845f095e2634546827d085a109c1e98989077e249441a81d107a2205c05284ab0eb620e44c689871306262447485170be224943568705102e286c0e88153106a119449c893504ee236407081eb107e0eac1c1833d04f209fc141832f092a0cb403d805f1282081c10d8369092622f43c387e483d7260c4c385f701c223a413b87f30756068438f8801099e13dc328828f03d61b9a41cc05b04960eac4d08a648f0f1d1c3c347058b1a2154382455b9002133c27b855a8e3f09dc314853b067a0e0a0d0c98902a608e43f585c103420b3c072c9b301ca0ff2382c5570dc1196e4c6869a836b06dc0da89968bdb250c51c8d1c84fb260c474827c8bcb1cbc3de851c897732942f68cbf13a21b0c68686b70db628ba13ec983095e261c22f8a8d072a09f21f3c4bb059d0e564c683e707be0fac1f6892509c22a3c4c480a102a6233441a887b1126095c0e8869b0a3a05bc43f84ef14d218f213ec983095e263413b88e904fa20a41ca865a84fb2a34257898709c226240a9845f095612b438f8a8d095e26344c3892509c2117c13b898304fa20e44c481531242114c4348935127224243a7813b11b2235c2f289af0e0a1e1c3f24921895e263449289830d5a119439786fa8e3f016c12580ad075614d453281130d122a3c46680a11241196e356851d0df6196c38f4921892e298c12481b7035109f62578987151a260c25684ab09c226340e8869b0d5a1a8c13e872f0df51386270898c9153045c0728a8e84fb26240a9898d04ee24943f9898311d2117c46c88a908ca20d40708453122e0ec409d812b014209f420b841d0eb60a0c4cb849507460e241c1833d0426124c46d821903e50d064908340872b260c3b883949523265c4d2823503e92a3e4c4815308012a36257898d12fe1a8a064c0c9012d2a2e37885790cfd24b616784bd00a60bea100c16f040121fe0bc887e914f0b5c16e87f0845b08c411682ce8d131054344415f82be1a2620d824885f3044c17c46439b3217ba120c803100e078c3218241099e229c344892d079905260a481a88ab7156c2ed48ad8bee232c456473b86d20eea373c9af0bb5018e0408062852f1b9c14b873a951308fc37880d49237261c27d853d1012246a444cbd9111228d2542c5fd0c72293a069c23f01a5234626c88d094cb2a145324a8794322a1607280f705f5268e08689a2950726240a4840f027518de10b863694c705e40bb82a50c7e298a43fc177054918de09b855e80b3016431b47bd90fe1ef24b6c10d12d92a06602847a94e31f1c5384a7f807a0e4406b444b8896262a53ecafd13b1257666986b68c2727ac309899c8f2f119c64e419d83560672327c95d0c9d1cb64be823911a9196e4c187690f2e196a31accb108ce287a2cec6c9105e1efa05dc0bb05ea16722b0c3890c6913b60e085608983260c41e84ed0a3d11a623484c08d03133c34083cc88d31cb436e433b867611a2518c64b1462152a53dc937096d29e63f086f88ec7217c3b141678882059a3a9c6090ea611c20b3c03d02cd29de288874294eb347425c494b90ae32f23f4cd1f0971151e2a388070fd11c1e0b8894a8687188c15385110e0e0d0a248c983056e124233cc9810d35150e2a1856e8cef19dc33c899894e703d42e54a71997a29be66989d094ab33fc34f45d197562eb43c481c31626118c002851310be154c2bc870b0ba1292601e839101a92826240808703e904965948125164d281e10d821512a128165e88bd90c0229524cecbd1094227ac4ff86b28e2b201c334422b934a0c6438a4229845608a43fa47bf94922eaa35fcd8911b6362a33dcbab0cf62eb2162c0b3058a2672129c2530f7d129635f84a4875f0ebc25246c18d7e1b0223bc3af0d810cee19d84768d6f281435b49fd940a33e24e8ca0519ed11262248a08815f02bc504447b984211ea4d8cbb7140d0e6e21e839a8b7308fc2dc491d93fa261243ac87513a11c06380897c8427084c4c249139226260a3c3c1b1037e1e1a3c1c1a50f05237e0e888de87871a4c4c0402d815600b20c7c0e1031d0afe1e182be8e5f1dac397413d81c204f2148c74f0521181e4d8891c813b01cc04e45f38c0e17ca536c829069509264458249132d29ae445884c80a3043c02845c380f6170a534c07b1179299e6908cff1a192996264810294c7024407f4a6180fe16aa420c84112651ace35985f2945f1f246908a2e94bf1a3429a4a45980a18224d8ca5f13611c565228568896333fc6844471896211c2337c1990cdd11ce38a84728c17152430046078c0e151430543a9875212e2505ccd11415297e3a98c0482cf0e44176416582ce05944cb4a5d897a0ffa52dc03d088a0e4441182ec8ea7184c5f346a78d4e17ca0cfc753033e03844544a59849603fa3e1c8651b011a9e51f860a8c5b331466387c30c59097e50586a704bd295e65c8a4694ab24742a28c04832f25f401e8196876325fc12283b094a7307c23d4a519b1226cc6c54a4f976a281a526c2fd111d292e1be8d289493118c5d64a47999e282a522c313134907562e5854883a7074c0ea82a49487091400349df93be0822520c54917b528fe2a486048d3b1a5c2b2869c947b329c65c4a3b8c0a27aa51ccd09141b)))) (q (q (ReplayFast.packedGroup 6 0xa94306807b00be33a413e84bb0b8e294413d811b0b71105e1718951007e09f4071809310be1e6427d4395993a261c3088cff1ad229444d984bd097623ac1708ce90fa600fc29e879901c50dd61c8882506023274255897f130e184467f8d690d1a0e8c1ba81e5134a08d413e80930fb2192c52889b3097633a404387d30bf207e4475809914b90d26257898d130e2494270872f05ad0d06219843d08be263449284e1131204844bf84ad0722054c16b8a8f0faa143c0b08341007e1dd407143418fe2222a197c9a5092e083a196c5330da50c364738840860310cc18083fe84530bf4181822885b712bc4c384e113122634492812112fe054c4c1873308be0b6c1e983d1079e236441a875b03a20c342578987131a260c399813d05b90c361d58757119e01444d9856905160ff216dc4ad095612bc4c384e1131204844bf815308be0b6c02d83ab015a092c29a811302be0a341458a63099206a434481b70806125c445415f80b614d40898989151e0bec0af891085b712bc4c68983027a26344c387330e5e0b6a16ec72f05b71ab453c851c85af04844bf8989131a269c41a86ad0df50b462b4830d13490a160b7871103510a0e4ba82a484ff263438286ac845b1bcc1a04229845a08a2050c97f02f2176443f85d50142017c10341e1950a0784113427b9b1628b444381e284f319c4320425b892e100a0f4c9830e66249432781e909de1bec23e4241930620f43af898283d70a2c16741e58fea171c17540538586014a0f0c54f15f9018e2b48063059d06860e589d282830a942ea89d2827f20f427c851e827b23a42f8887d0a2d014e30c80528243263435140e593da15ea052c98902a62332023c24b00b6117c1d5863f14c6040c45780470351028e12584cc81430da45454053895e261c270805280ef085c03b409b8c56084411f83690fc902562b484c480a726240f58a8d095e117c02c84ad012a262402983bf07a609dc257898d124a236405281eb00b22a341c8809b02a6117c2ea8817106a109c05088ce812b025402d80ad07560c0417f8a870a6a04444c681d10d4612ac3dc89a08143086410b8571007203942b44053895e263434d81eb00a609ac22f8a8d115201641c8809b0baa0fac1f686370abe01de10c88fe80a712bc4c6869b015a12ac22f84af130e263454681eb00b224940e883ab115226240a982770142014c3a780a30b1a21541be871b101604844c38855095a0e440a9845f092e127429e84fb1012024c03b827d10fe095c21988611115048609d813f012613ec33489351272201c090808d11b6242446c412190021fbc43f871d04ae038422188eb03420902051c053014212ac22f84af130e263454681eb124a07441d58d69115226242568391013632740a98d7b0c2e34a41c1833d19d209ec142827f050605041978495065a004c03d805f01461fbc09e893f04fa2504103821b0ad20da401c8a8b0dbe04843f8413d931a119435586a310f62504103806d042e086c1b4813d092627c20d0c8d7135d04fe03b8941040e1c740f2856903c20da4545886a81471d3c6088bd108d615144c689870c2233fc6e1849d07ea36246cc87ef0d462e145f383b90d7602bc23b8bdd17e6302452987c70d8e14cc36987c90dc61a5419d852f0bde36446c0857712b6348468689d119a632fc652885f146a13ec4f18a85044e2bf42de8a8a80a70284255845f095e261c4c68a8d03d624940e883ab11520e4404d898902a609dc2298a8f11e6119424b87ef0d561ab443d86fb00da143c05182ff05f6014c2b4813f067a09ec142827f050605041978495065a124c009855f013204f209fc38313da140412d80e2814712bc4c68987124a117c229846510f61aac35686fb0d4607ac3f78989151a054c4798497151e028425581d1075622a42568391013609dc09f833d04f60a1413f828302820cbc24a832d0926004c03d81a1082a04f4051892c827f0e0c42a82d10f5204fc22f82cd00b60bea09fc18d04ae05dc43f813f00f60d2454840a38432157a050c4ab08be12bc4c3898d151a07ac49281d1075622a44c484ad0722026c0a982770002005c05080a304d2114c54788f30706125c2c688550fde1aac35686a30a3a1ea409f82ff05f6014c4f68a2b0a02096e01f85070f9a09e4172413f930e21542c6839108be0b440c68215046a09f4049825b027e02043f9892d10320bdc28082d4827f06840fc8495013204fc09e42d18dbe00fc4f68a2a84fb091450742798bee23aa0d0c4931521026e0f58a8d05a2026c0f582dd05ae0b6c546898902a612bc4c6898704ee117c02c84ab095a1a6c13c83d3014a10b41df83d1102e175447482a50eb6145c49282df00f603842fb85f111b2119441a8a890e0a24d449c83b103420d042ad827d07061c7c02f8777040e0da437c87e484f312bc4c38a8d08be09e447483948137015404ac24b00b626240a9845f015a0eac0808a8705f60244050887f054a06a41e8809b012a2334101812a84fb262434683a306e209f429483fd01261d3c334434190760d02147c98902760ec43b64279895e26344c384ad095607ac16d8a8d08be07441d586ab0d5a1a8c382828f016209e4000872f0a390a3e257898d124a117c45482d705b626240a982770706028c13c805f051e1cbc37d428f906a0a3c4a082070ad2) (q (ReplayFast.packedGroup 6 0x15245028bd1094211c44ff860882071d3c1fd405f89ee212a02cc98311d2193a023c2c3095e011c50d40538b460a2c202404780be0eac257898d102a016c0238053015a040c45781cf00be12bc4c68059102a0eac02d81010126068c0b0898d0f7a1e7c3cd8126839f260c21c83ff143a23ec25e80bf024225fc10b862b03a1068e02384af015a26241df822912fe04820c8c76914d9017e257805f09c2261a050c72f054d026e31b806280bf011c4c483bf08be064412b898905ae054c256804700b212bc4c6880b077e12ac0e8809b10d20a3c1c481a108be261c229828d0eb6068c35686ab00a60ec422a88cd081606444a887050706230443f80a100f6017c1608207047e1cea0c8c04713120efc16b845f095e263404d815312120b6a04dc04713120efc22f809b04ae12bc4c6804705ae26241df81a108be110c21c843b13061ab40e8898902a60f8c1f483db05b62a3c37d8893051a0b6430f84ef0c7a29a4152409b88be10a40238989077e0164257898d05ae176438d816f02f21ab40e881a30956202c4c384ad0342014c0e78465111a224437d887b112606443a7828d05160a9403d822d00f61aac0e8815306da017c04d82dd00ed08b63ad89870a7a196404984fb10c621541c18391072e260c11684ef079a194414a864083231aac0e8898713122a3c204840b05fe064416e89508347011c25584af131a0b5c4058989077e054c256845f0d1a0e8c0e8828f093a125c17f8a8f0e9e0bbc14584fb012609f44cb87410ca606ec2b484c50346095a17fc409081a103c3b689a5049a08d43ca83e685af12bc4c6880b12fd05860b0898684b704e4463408d826e07ba02cc059095e011c1df898909c2261a02cc0b5095e0164046898709c208a61d5805b049622bc29a804708be2624256815304b60a3453182290c61096e4c48a8f05f601342d14229886210dc4c480511116168c12d408d895e25fc0904059895e263402380530b1216140e886a30a3a25fc16b84d90bca0684000898d130610e41c8805907fe0a944c3853f05fa12ac256807b1276202403b862b08ca23ec241808d04510b5e2c484af131a1a8c4bf82d70b0a011c22f898902a6095c37d82db9312073c1ed883508050b5e2c484af131a011c02982d7130610e41c883ff07320bf40e886a30a3a25fc000856910fe261c03d862b046a08f427082da811b023405342db92fe0bfc4c484ad02a61fd424b828e85af1624257898d130e147439286ab05b90b064bf898902a6117c1b689890c56010c10c85690b460a2c2004229897a08a42e9427f8266157a13dc423084a222a0b0c74d09b5057e14584068237186c4c3407982a625fa023c2db095e01e402340b1931a11940e8861a808f261c1d5805b131a249422f84e1024226244bf8153049602c41e983d1079e20d40e8875708da011c25e828b05f502c609080b112fd01e62a782db00aa12bc4c68925130e1384090898912fe054c125807907a60f441e78465106a175408d82a480f312bc4c3812112fe01e405882da8237130c10340b188be0154270898903a2092c02d80ad075612b44d1805101fe024408d83ab0496016c145828d059e298c058411b8956057a058c145054901e62578987024225fc270898905b6016403c83d1079e0a942ea80b106fa170a058c4af131a24944c3812112fe01e41e982db09c226241e783d10eb6016415285d502a620d41d88427095612b41c8805308be02c435589870e660b72058c30107fe25445038941011a017c25e838308360bbc1fe40998472292203cc4ab095e26344928987024225fc2708989095a0b6c1c8815300a6117c0e880b110aa0ddc0b08053095e261c270898901620df4160838108be2634090897f05b6074425584ad072201e40588381130e12bc2708989024225fc16d81d10722054c0298099016212bc4c68987027a1c143564099904a026414583f50ad2233a04cc58d131a138449282d70c3e0d0203cc69b0c6221fc03d80790132263409e827e81330c041ff8a0105fe12f404c841b023607e20b0c403151e127441a84970e9e14f411186ad09f620243828093060209f4430888a823708d44cb40b188be12bc4c384e1131204844bf82db03a212b40a9805301621d3c08d8161095e261c2708989024225fc16d81d101620a2c1c88053023620942b4815307ea233a0b0c403093a125c29e880910be0bc427d83ff012609f41cd411b895e261c4c68733027a0b72058c45f095e2634492898709c22624090897f05b6074425584ad0722054c02982d7151e1f54229861f0b1205841a483010a1e105c22f84af131a24944c384e105ae014c16d8dc3024235ec4bf898902a612b402c81d11a522a3c22987d502c2196c6cc8c1117ce2bf411387ef170a2a144f18a350d6a02bc5e88bdd0d4a151400586bb14a6129442b834906ea143c64e8391104a0c0441a85890c3e06940c981950956184467f842910be02c422183911ad2005c160837b097e33a425d8a5104f6020440885b88163046c058875b0e3a051407083950102204448d8799145600fc46283868237110c16d839100a6209464e845f095e26344c387ef1b32162430f8d29124a13844c4812112fe01640e884ad02a635ec3088cff1b86046c38b814501c20e5404088110b72255431e411b8706110c694897f1ad2) (ReplayFast.packedGroup 6 0x261409884be8a77021c0fa8a0913890e4e2478636857b260c15e891283b7261429d839303b503de49184c901ee0d321d3c089074d1c764c1839112ed1c6e30c8627137e25f238bc24714d513ee428874709f51c1639f872313a91bde5f98c088d9b075451d46b39962119c52b463b97a2151429b462f8dee210a30dc48313f60d3a1dec3bd12f9077e0ef87aa8c0f12fc2a4416b829a05aa2fcc60712f917ae68a835d1a2d15c62fb836c87830bf41e044df842e137a1eac3d507b207c228dc6e9010e27da242c985090a14161b1834c877b13e431e412f825e0ef227ac13310d9106e48884150836222a231c2a70fc21962112cbad17562fec5fe82250d9a118a0ccc27704ea066443988aa89cf052c20144cd925e25f2217c3bf0c610dd66c086e506e90f0613782e8876710e427a4385944218ea01ac97d130600d435988fd085d0d0e07081390a3504fe09f8982841309dc248405989de0162032c06500de08221a0c2a70e8e2752182ca31130d0a6e2a880030b090a661c683fa82db0b2c0b64297874a0e143a2428181ce194a12cc983088200f4307425184e6082e0ee834c83b7198436e808901a9074e049855d0415038e273850501c506563f0878e82c3261c30d84fa80131dd44288705104221cc47c8008828701944a04105815a1fc2004c511020a260438281db13061dd40e9898b056e0e7c3a688511276038c38b87a10ae21104128897d09d6011c25782ab05322464004410593021c140ed89830eea074c4c582b7032a064c1cf874d10a224ec16c81a5068614443d18755139625fc38b87ad0ae20c1401f828708861104174897d04ee041414d862f052d041633f850906d21c0c1d580ad092604140288143130a058447741d38c4a26020a1c0ad12fe09bc13481d30bd611bc1528143099109464c086a280131c143ba80e309ce21cc4c081db0e9a214449d81a50326133420b84fb05020d04423884904a20ecc1e080090e36266447088f10f5a09642fc82d48e2f076c4c187050eea262c15b839f0e9a214421c88f90ae1081e4ef82068ae3260c3d087ad01c60c142b847058b22260237ec9430de7295468f41db83b6260229cc5110a71076e2c886f309ca164439b87750e9a21443be81db11f21eb2379c1a50326188a373c89310f62234370c97d0c3a18f2004c8f500111b3e125805b03510fee26483fb059d12a64c182b712e10026433800884fb260c15b827c884b086c21284a883ab089c0ea452d891e14b2364c6cf0ff625f224ec49d131225144c3465d8cba09dc17146b392fa00d444f45d98a8a1b244bf450d854e14343aa44938126124c4c3444988922eac05783b9170e2e144ed8bac82fb25f42ec817c868326144c1839d1089079615781e4824f0d040934469930a20f4234447987561a343fc851886ab0d544c1437b88f20dea16dc87f05b50806100898a8d1306c446841ab90a206aa1d8c3b1131511c6374847086030abc18046699516260232cc62514ed059e15b81668ca327244c242ab922a2632130c2ab04c10a561b4829483430f2c0d0430d8dfa0c322e1c1cd0b850b1e16389748b0b161468a464f92d22632324c01d0032070a323c023003e070a31fc97f0baa11ba31ac483124e27ec464457584ee09a42ba89848c1312e468e8d1f0c2233ac34f46078de214022fcc739115915262a489848bdf21cc4b4442386ba108a12ac25505a917964a384b8851f0bdc2a841d5942207520e9c1d30baa0a3a2e2c51d1319131e07081310a35088e263866683db088c0f6458993e62602294c9810d3510164c4840513ae1002039c2c30a5101a60398069041106ae34680ad0e8905a610b81ab02d1161668b89370ef115ee0b7897c8ae300fc1724355930a09bc447812906a9156e4c282750e1d1526134834e8a8f0434357435392f60d4c200452d810a07ca132c26512f112064c28481064a0d3a294c38d13b914860e886a30d3617044bf451f807a260a28bc75b10620a92283c97d0de218642e4450192fa1864438446f88de25fa26dc6fb13190a3e147897e899b261c428893b0e9a048a261c983087227a2130c28d04c112ee313898083ab2e644be8b850c72075224fc44f08ae222a24ac02d0549084e3088cea80a7262402982ce83d326144c18829124a23a44e4821303d1124e428852088fb347c4a14471847e021c0f8445592fe092c08d443784de0bb2218c45b12c1108e1b285c6882f17144c34315873a00cc22e408b905a022a115c217043208ac18a831d059d102618389a4880f021c464828287fb136434382a687f7020c42d42838c920a0a1f3c03f08b90f6e11c803708b90f362c180b50fed080622f82008763116c3f741618a5a239c0b043a38ed21b821cdcbd90d4a2fd43c84201808e08044be435784ea0d5a1c9c83f07250e562d18387859e15a43dd437b844e1ad45d08a4f17b6127c303812686eb36442f787dc86db13e44748646835f20f42a3419f92fa06bc01b819e86931f84377434189421d4a17fcbe70d650bbe0488a5885bb01ec12d42db854a1bfc4e042d796261f2c2f4414187920502160cc9b0c69070e0e1863912f90a5604985bd01fd0a3e4c686a284fb260c1c588a0845b25f411c87ce8453230c4c141cf810e08e44b941a395fa2c4c3e5899c82c320ac4994127844e1ad45d08a4f0b96))) (q (q (ReplayFast.packedGroup 6 0x22bc07f8493130e13ec4c4874710a206fc24e8523104209dc4d0839f0bbe0ba20fccafd10f2043c184810d19ea343c36d81f910ea1d2447c872b130a244c2218871130e24ec37941f994a2260c6bd898710de2614675839d114207e202fc97d11d221c421a805f05a907e66b481f88973246415541f98d42192469184b9094607e22bdc98908b215ea374c98102e625f4014802505b2263428e86e9130a1aac356887b0e5206fc4c346e9810e0e3454440a3814625fa0a1c021003e006411f86e900c501be0378142907304740e14757994a1d5a3dec7bd13090c26184844c8fb320cc1a545fb994e17ea379c7d9130d1926379864887830f044c1482b854a12fc4bc47278e4e1be23b0c97f0ec211ba412c83d123900ee4be816f088200ea3bdc77b12611fe64ae87f90d6d2046113875f170d1c861c88720857309d415c8912901718e45398a3e866f34542c283370ba7085c2e9479b97321e6a3fdca6f0f1e1fe63628cb88fef0eac02847e58ad211bc049816088a31144329464593060bf432245438a862612265c70b0c32132a05cc0b9020d0ef64be88e90779175e2eb822b13051f761b483ba8917121c24547ad82b21eb2113c227149e26c44cd85ca8fb32144102472180721c823eac64f130d1f4e4f581c3147d1f3e305868f0e3a1f362a287a08f8f250c14d8d1c8f7b0e3438747bb949e1f7c07a47b9947e1f7c3024715891e264a340c3cf051a1f5233bc98908b21012204c9870aa61c520f0c0f503c22c4a02cc05913050c3e40286770d010b46168830f0ad10b4620482d08f5b01040ab82f88f57262c43984af13191e8e2e58a3e8f432f9451f428588b60a123cfc97f17ce15145f78a8086930d2415340f581ea293c4d8899b14e51e6e3898ba113621d7c5c38a728f3317f452087918c722e1a309c46b0c251a4e35a86c90d721a9434941758e2605d23c7ccd513a11e1e66a89fc8d6f335435b46c390ae1b0a3bec857197d1dc63e386c28eaf1f1c65f447b980e11ea38ecc07146911262248bdc8e0b11245ef400b8892002a057c0af17b91b260578bde8d6b02bc00546018d921802302c6c90c0917f63648bda844f089c2fe450d844e1ad207ac0f50bf907960f2898286831c14153425184a226120dfc9ed068106560df819486f701b4286412786f6049a1dac881076910ee21d898a885f10bc4c542c985921c722f7c5ef1319137e26f897e8a3708fc28d461b924a186a27ac1cb09e9180e5268982884b121c21240b7816e180a344c1a50d1105ae0e5816a86030c044c146598ed619621a5c7690695152619185488e3f06842ad46138d72184a349ca53075d184e3ab83ae87871a4c5c383b9015e184c1e18c1108ed184e3098c1108ed0f0e3498b87077202bc00586b917ba0f0c5e846938d2602bc35a80f5044e2c4c38f8afc8e7725fc5f385450d751c7e4c085790de21c2c30c83ba8d27002c3498bdd0d72304423b471381ea1ad22adc985097e156a349cc1108ee184c4c08bd10d251b1e4bf8be70a8a1bda331c10d0106037a322c27107fd184e5f3897f0016151435d4385870a25f22bdc989077e1b1a111c9870e9a088a23fc48308fe0aaa250c0470af5032625080c885830b044c14603864e29821dbc64512f90bbe1d582ee876b180c1db420583be081217fc8f90cc60ed416a40c98c260bfa060c4c901820322177c05b05dd1bce35089468dd701544c1469786ce0d32341c2770e66124233cc98d127e0aaa31ec03f007a18f221dc43b02de18c2324cceb0d421bca0efc1df0f4117361df82c904ce25e22d0cbab175a19243418a2c84bf097c523442f88b610ba2ccc087137115d65238a0b0d8a1a5a2adc985073a156a2a4c9c30a9115363d7855080ff261403f854c870b0e14320455d8e8e261a2acc2390b810dd64be81a5032623a427786e086132ca408a8b26806b05cc01a41f98aee0dd20c3c309081100460088b870de22602008c011131612bc4c640f3821e00dc06f4011877200444c5855901e62e645d08a4f13022eac4be80ad0b3216842d785a7047e1bac385898704120e34043855d0a26154c3df810d0432037c01881870baa07e22aec97f0d45144e289873a8413261448e8925041103ce2ae84af12fa05b44c080ad0b5e169c11f81d1130e247440b808712fe03cc2f789890e0e0a9425f8a608abb25f44c0816f015a08fc4c187790722235401e813502620b6c264807b0b711566378898081e718d4152871f0b85004628989810e1600444c180010b3216844c3885f0b9a156423186aa802316bc2d382b30722157405689810de200444be8575131624742484011802e0044043860d01e616e22aec5af0aba262c2a786790e261dcc4c0877d0ee214723bec97d130202b44c184910ef207441c882770efa021c3f9892513091df611f85b90b821322389c5990b5e208442a89868adf04344d4455d8b3225fc38985a110b2144c2e6855d130d0826104856e8ef3260c01e844107220adc307475f973218e439247578736294a1f1c3e307d62872227c44f08ae265a0eac1d50c0911d61e9849d08ea0aaa3a9c74b13a90a3e14785848e7f1d3447c87a28d8f2624145840d08091b0e36186c70d8a32f22e5c2270b951cee42f85cc8e73016c1d581008e6f262c22082568e4b2e845274723856a197a38fc925136e) (ReplayFast.packedGroup 6 0x1184229465d8cba19823fbc77310dd05d60ba86a88fcb00ec1674653882a194a0d9ccff0fc900a601481b303850f1600e83c48e37116438d462f923e23943174169828e05a233cc98d124a19e23f4c98d0d351aee4c6893b10e624941554621930a2494310460b843e2fba109c94904261aea112c60b0c7208945c388248e87187415387e10e851bf64088d688d771a8437e44b189621aea0b4c13502d11f9653a87f70fd11f464a68a388f9f011c5c3436d8cda17dc30c836c8ae319b42b8467388d226121e2c01910810e2e3e8867280ff261413a807e870f2f444bf8be70a8a0e1a1c1c38b097e0e0a1c3c7f913d50d8e3f2897e8463008c33a8386814f02141188363014d057e2d1815f059d070e5e88b85044e2f644be83c506421a3c4178bd10f9e1a3c2ec81c290af1fec3264357897e0d5a424c0e50d59211e4bf8be70a8a1e8c52242eb930610e4157827105fa0baa422c5d30ec101ae03582ce80ff0e2c03f47cd8d462f9a395c5270e5626623d1cb990f4511ee54087cd08f520ae39882d48c03186430047a392fa2e1431c87a28b9f133c415425f84be33ca234c4cf08d114b610c852c8aa7260c39988e9027d144e2bc870b0aa6173c28947539ade1d4a34ec01b003e29421aecd151a2e0d741b2844e8b3b167434e860b0fae0f1234cccb10d32113241fc5770dda158c6bd48118822253a3fbc7f7051d1a76015859c886b10d40c7447d929211f449b869d0d3d01fe4c2832700fd16765f28bef12fe1a3c2ce87ce8d53143440846a58e0a1a922fac47d1ada35fc6c98447067614bc2fa8d8d0d5229ec52842b98572260a2c0c581125120e614684009057024c1824825878a1a3a1e3c7f1078e22ca3fcca3f10721ee2211cd150846345a1acc35906be265a242c98504ea0e7424247f7907e1a7a3fac69f09691f4e6758985129211f468a8d17126e1a7c1b087d305811c4605687f682931c440a482ce8fbf0d6c4cb417581ea1f7c0ba46d99ada1b6225eccb10d961e5c3b844b39306326c25e43ad8966347c1d644b59a3a12d2354c6a91b1d1b9643286e48ea721946c145778aee1b9236cc5771b051aee6878d228d73343436c46b58d6a1aea235c46b0d751a5635a86b88017002c35c46939b861a52223cdc3088d14be6e1852e8d031d4c153430f90020c3a030c06112fd10be217898a85a320944c24187830e0b42300c92b130106c63568980832b06c40ca45fd86461a4a103c20712fd13d63408988878b087c30043b5876a262214ac3c509e908de14a87f8843f089c2fe41ad904620aa08cc1ad046e091408c821e8d670e94027853480a72624230805289c7138c4c5417582ea293a274c5330dad01661cb839100b1138e257898d0d35018604880610989135e4c1876b09c6135c274443785fa10da25ecca50d6633ca242c4bd0fea020c242484391da095a326c1c5051d0a064c18275057903be077828089d313a43264841809e0a1239dc00b0e751a4664d89831962119c538468b95fa0b5a217c439085d11163a083ee83871a2c34881c28533008400f8019015a0a62159c2b308891fe6658894b0ff11ece1e082ce888b00f4222826b14390f661ec87b284bf329c65c825e8d331e5c34c483f838a287a41dc02300421dea0e2c1c1038a18b23fdc01900361dea3fcca6f0f2e177a3ddc98b08b60efc21d41c39356070a3cfc3ed05c51d9e22d816f03510c0e1818bee843f087c003460b8c1600aa3aec57519e51d265d087ba8e57238c2ed47218d362632060cbe7018225fa181c5fd0fbe2902156c983055a0c0c390472994821e7a393c85113da24a2379cc9b0bbd1ba66758a6e8db7291c3c346a78b061f62029ca8300a51a4e1598718852b252c14a468d9a2a0d9468b45df994a177a060ca4101811a1e520860a8cdf0d840e146499312048c33745df8efa1fea284c98b12ce0ec2084c08f021a042208dc97f0ad2046a27dc7670e4d08b64be82a50e7a08b21abc48f06ad12e6492896a819f033c068862a873f25fc5f385450d4d0dae53982e98e162c4a14aca6f0fc61e3a0fcc545111103065f7802b8a8a1a3a014cbd10f9d009e3248942804b05cc4be8981131a12ec3748509142e00a4013802500560b640e8851d0d5a1aac34d887b03f20ba43b9839f10ea1a1c3a4898506d6260c43d897f052a21e4060839d07810dae1b5893b130d0e7e4c1887b12fe262422c829510f2030417e828b07560bea1b5c36b05550a563b989810b0624ac1d58369052a22bc4c384fb10a206fc24e882104ee268425e8902818325fc26481130222268424b849b106a120c4fd8097018208f436f436b912e19aa174c76f0e4e261a0fccc111302263434d8179173205cc5c284bb0dd214245898a7312fa18e41dc875f14822f443e78a1712fe15145f38a3f13d6329c6588cb904be0b644c0898d0a3a1dcc0fc8c9d0e4e261a0fcc981131a0b6428e877303f21c9c4c341f9982226044c6869b02f22e640b98b8509761ba42848b1314e625f431c83b90ebe29045e887cf142e25fc2a28be7147e27ac6538cb119721b243528a530efa1e1c16c86ad0a3a1dcc6cc86930d861fe435581d11b8600a40138025005607e43b9898d10f626042c1892b0e1a1c0c1cf868d06d6208441b89870e8e06fc291827705d21d7449a84b8873f0da44c18773052a)) (q (ReplayFast.packedGroup 6 0x1c8213fc1cb04fd0dbe2c1898085cb043c1f242d58d4217920f8c98519d218443fa41c78716199a018c9810061063643c83e30135062e11c852081af260c2488779088200f413482e70baa0a9402681310b6503560c6818b0e2d022e0e886a3134100c62578031102e25fa018c08b13060ddc1be836f095e261c056823900620354257808b13060e9c4c640d581aa0f343ec4031931a0e9c1bf898d0d36170c05681d10d561ab406b81c7006200fc4c686ab0d5a04c415280010a3a163c31184e4838f00dc01882390a4207c416784830bde26243838967054a0994328898481af08e42ab810d0fd602042b788a70262216c01f803110660a94410800110aa280c3aa408b86de12bc4c680ad007a022c0e8869b0fd627342b7408b84720dbc4c380ad095e263404580870ace1a9c3bc85b50a41022e1be85c3047200f425584ad06de12bc4c68987015a261435d892513121c1c0e382c710ce0a0c4b387230cee106c04580d6838f26144c38239015a12bc4c689250d06147c40388030d76262401e8441095612b41b7837f10a219443fb877905ca1c5443b87f3103220b42918a7f038e1d3c3f6841b05ee0aac16a851d07a6140c3d284048117022c06f4715931a19444c18391047202b42da8520816704e438a404b8166012a3d6c0ad01e513d627a85d48ca3263427d834b0d5518a611c816f130618a409a88d48c53260c3bc87e48a3f194428f81da80e3261403888090c521eb20bacb130f9605d2022c045009a037a45bc62b03a122ce48c898c9047260c1c882a5104600cc30747ad8dba036207dc0fb144911ee5e88449170a0ee44be86390e4a0e6c529847b18261eb4343447b97a211245c283b912fa18e4392839b14a611ec60987ad8b9611a457e43a580820e943d648af8d4626323c7c98d0c6a17ba39bc98d0d591cc6537878f0d8a1cda35ec39b0e6101f64c686a280eb01f403a86bc8faf24fc4c3467b81ea2e6431c87d68bb3176433d48ad930a09b43de4587854e161c51442a397a21c4c057879b07362e644be8b850c7229cc15142cb8f762e12025c2cb02f2012a319c2270eca2f4427141c794fe071c31948ab815a15ba1cbc047173103760878037047203743f883970fe522a630c86270e591236354848d0f35229e040810d01b1227e056838d01b1225e3e589d91626049c271486d8b9629cc246cafd0cd22c4a0ddc087047a12340fa41b7837606da271c4e3130105ee0b1817b10d91d464be8239007a1d42448c4af1315222651e85748337066c4454881846e1b1453745758db6288c2ba47e38da61f8c413479d97321e72415c591120915c64c0898d0d35144e5cc86a90e4a15c457e423b92fa18645c28b9914e6172c5898afd0476141c289882a8e6b1a4c43142138426261a32ec65d0dba1cd2431c8630675216e05a858310b521e64c58879095e263243cc9810d3520a62768a2314190d2e414858f0695139e4c4840f09cd21d62a98afc840b1d3449d88f9040921c601f884a90db056c4cb46af883604ea0f5c80703b504ee4c4813b0cee052c0f5408381061abc06d823f116d202e01f896485c7110c171479d92fa2e1440542f187d60f741ff82f10ced190e42086430ac635ec3ce47a395fa1e8a3ebca73005516fe67f85be84f309e44be43078d522e642f483068c17113c20243078c161f5c519427989ee09e217cc30705f107a64c18985027a155c0f4486b801213621d9c3b313151f4e4c1846719d628e43e9486989ee14aa0dbc1b7059d219e146828290cb0f2439e812e845f32c44a5875c837b08bc4f540ef837a03ba430c7c30dda1a4c430833a90c7210429748618a5e1bf642086430dfa1e720ebcce904be34240eb485392de21023d0c95b0f2f27bc420400b8892002a382c70500151c763a48704846304dc00f801b0b4608c2015c68700561e8438e422f90761fec117460999fe16fa181c7810962184418145bf8f3212c4684860883af33a40eb45bd8b7a16fc26e46b597ce25fc2a286b484ab048c12a473f90a21cfa3aeccb1104e1b4c39bc7970f6119be6588a3d10a5088641386d30f620c6c18f82210d1d0306299832d0bbe345468b89370cde0302276c5fb0eb908ce11989bb0d6d11f612f8d0883af13b40eb847c84bf32c412f44ed99d226144a484ed08fb32c423e467d855e1cda187c4cf0cfa0c3a429c6db0f2e15d22cec7990f2e2092268ca0d0f2e1d72181cceb14190aee0ba830285471a1c23d412797a216740e140c9824e032465382ba853b0a7415184d08463006c00f82308e931e6c38987488c87364c32144479b22111a420cd910c851df6653877c8d27366434946b992ba1ae235bc6b70d7114ce29986b88da7257436948278d6e1b4a36bc95d0dad08ce35b86d6843f087c1194787948208ca2bac5750f0d20962ba8cf48f33291c67a42258f320892395c72b12f916763cc859c8fd312bc3f442eb8a3a26320d6c26f035901de175807680531e64014465d90a619723fcc2eb11fd0db6378836c8fab1ab44c647b98f720752192c3250fa90ace15989828f3305d43cc44bd894a12f2398ca530c2612f2366c73d0e6d04765e8811d105e1b322b8c7310cf511a64c2897d0a0e1bc430c857108d119864c68919126a1192170c4f905c1028627d80a089a31344413882088c3263443d82aa88a7) (ReplayFast.packedGroup 6 0xf4056866302fe16d2343cc110d1d181e30385d48a2f02b41c8823f0de216e428b85a9099106ee2b481bb15210f9e4be8b8507721d7c31c8b990b961a1c423419383261d5448683e687f325fc0a983f9041d1a8e10c81ee8c17262425583bf0c151a6e5c383b88bff17fc46587ab0f891a4e42982248d1318444c34571842a290a0c5c7c903150a8637182a083171b8c0c542a18f2e089214fc6db0e621ec467580471961062e3d0822483072104112417f810e062c4c640dd815a0372017c0ab005d03560c1817f01a90a7614f82a105390f36356898c867722442b8422586760f343494205930e08144c64029844a00a22c3c9ed0b0d19f6366898a870f138c1c3467b895e1a8c4c6411b8c42046a300c6011301199e33e898a824f1f8c3ae40298052049a24cc499106a2632294c52913190c1e24c895886070c0c4c342bb85760c1a328c8bf13191926414825e86af222433742eb930625f43a8849084df0e440438356838f1d3426980090c3e0bac0f18773038d04ae271812d0256234c241847484172614137820a86530ca440b89808c6b08fc31e45e9816a0642297cb850cf5049e5cc85e9024d0cee19d83cd0a5d0cc6198898c843f087c4c6408b81162632314c6a3131907a60f4898c83bf077c4c646218fae263230fc86b1319147628e898c814302844c6445388a6263230dc62113190d8e1b1898c8237046c4c642d185a2263227dc4fb131906c60d8898c8bcf1aac4c64223844626321dac3b513191796344898c8b871ab44c645ab8d56263223ac475131906660cc898c8b3b186c4c6416182c22632004c0091319163631a898c8b1316244c64493892626321fec3fd13191606351898c827b04f44c6456d8f0626322b5c8df131915763ff898c894f129c4c645558df2263229fc5e7131914862b6898c8a3f14fc4c645038aaa2632272c87b1319136649c898c89031ab44c6447390e62632236c91f1319115643e898c888f1aac4c6443d941a0e9a21ac50d0d8e02bc218c4e317a10e9e1d3898687cb24041f2436b93020dac4364415855a260c15b84390c8a0e4443c897d04721d643a8807b039a27d2097c1cb025d0f964b681430fb90f36257898a80df020403780de874f33fc3088a36862b0c544fb82a4805f1324167802f01b50e8e314897c86ff2694315437983c22e6460889810cf600ac589870b10d90cc65c280f517a22e645398687148a1e743e640838f1a043410c83310622020a12ac981028615aa0f4c9810d45077e49d88f708e506fe4c183910ff1065603d85aa829b15740ca4147806225f405a825509c6260440a80ad130e21440a682f70036008c2368217028e137c08d83630126024424983050e9e10c43a38989095a125c35686ab0a3a07a430e89ed05b2038c4b384cf080a261420a80870376222c4aa8a12829b09544c0898710a20534018897d016a09544c080ad162630444c38cff0326187c3ba81e9037e138c4be8815001226240a9824308b635ec30f877501c60b645e88b85077202bc07a839b14a6184c2a28be70eca1a3c3618d690f96214402383a30c2216046588983193a08bc57e894b05ca1ec43028761145a1b6c4f58781143e128c2ce86e31a1229d44f7834101460f320dfc985010e06fc12a89870012262416c8985016e259c043815308b60df41a941bf89922554509414d86f20534225845b08be10c44c4893b10e619240ef87730a39053612a8981130e087c4c2838d04aa261c4c0821f037e09544c38981102a087c4c280b7010e214435686ab0a3a27b400084fb0df21d1c4c1827700aa1204152814d0ec2082c24e893b122d06fe1e98985016e021c12a8981102a261c42886ad0d5614740df800109f61d1c13b8983090201541528967029a26243b0893b0417261c23086670906082a1bcc0ad021e013c1bb85348683126439a432f930612b43078105086610f40888113065e265a12ac4af1319090e41d87fb0ec102d605a84af131902d605a897f0d4626020f4c391071a07a205ac0b50b1a260205ac4af0169087e3fb851c83f7206c0ee866683c7263426c864e816b26042c8898d0a3a1aac1bf89870daa1b442c181fb03a2207c05a80310df60d041d381e3130a0e341c9824304aa09cc3de881b09f60de409484c283c726044c38591131a1474351858303a202d41d3898503c6087c1c680b708c217bc5cc8243093a11544c4856908b6054c48b84fb0dd6259a10fc7cb13020dfc5e88545006225f431c8c11170a26343518be71626160c57e80c91ad2261c67f881f0d5616440fd86fb0682070c1dc80f50d92087c5298a7d0f7227ac3be851d0d2a129436186d50da202d44c28ceb071a220435b824303c611842f7849d131235ec04585850f02128c12a80211076294450686e31a1229d44f7844710c50f364b38916874f26044c68591130e1fdc28e425592fa0b3c26482f510161fc20f1c0b51302160c4c385910a3a26141c68243010e1aac1d3848313020dfc018897d010e0e3440f86ab0b22261c0fd86fb06821b54368858303a202d42b481f30622078c16784c905ea10d43f8424385ca13ec4c141e3920e07ec2c886fb0a3a1aac36a86d1103a00c417b81bf0486226c0f18254874f241c2418985071a07ec37d881d074e07743a38666874f0d3413b81be871714744c6437f9122))))) (q (q (q (ReplayFast.packedGroup 6 0x25fc3de421f8efa19bc440804719d5071e34b85de837318742c3416188722614140871e823f04b40a7411b846a06e408f85708217131404984af02c1021608584ff010a26244c3885102a6046c4c2898b00aa092c0e882b7016e259c0e3898912ce116c4c2839d010e0df41a941c786c604ac3a783230e31042e27f8987088e12044f68851015a262c08d8985073a021c0e880190036007401c803b0b260b942da8619056e208441982291202051a042c11b130a0e74043824b088e120427f81d113da261c26980090c3e193c3408493015a120c13b84df069e0d3420b808506c21324167804f06e6042a08dc11b1312261c25781c68237111c2408987015a046c1b787268237046c4c58055051213fc4c381530496111c24081d1131600844f687e30696087c2c783a307220adc197861d007e284a144c12b07220b92095c153049613fc0e8876108de022c048812b0549046e27f898702a6262c22d80550496111c24081d1002a000415a83cf0716163c284897d0c3a27b4428834b00120e440718929015a0b9408d8289065e101401f840d0b0e051a08dc9870ec2046c23782f70b9d20562ea855900f62194152410187560402405c4fb08c51346268877d110212c2401c9810de2186433f47ff8db608ca3fcc7750f911a5e0508c9c87fb00241fe4085930a021434b47f7800202dc15244358d8e10d40578afd0e26153c5894079895e01e239ac4af0e690f3625783cc89a712bc269412b895e04aa355c4af0d55082e257820a866312bc19847f5895e218210fc4af043d022e257808a82ff12bc0bf4629895e18a22f7c4af0bdd1fb625788ae80fb12bc03e47e5895e17ba0f1c4af03c507a625781e883bf12bc0ef478f895e1e3a310c4af0c41081625782048fc712bc3fb898c8c3f12bc30f47d9895e218228ec4af0a3919862578660814312bc0504453895e114a230c4af08c118be257862f1319186e257861a8cf312bc33c46bb895e1aea1b1c4af06c51f5625787d48faf12bc424898c8beb12bc2fa47cf895e21bc4c644b9895e12e44c64025895e009208dc4af02350b4625782d089f712bc27d47cd895e205a0d8c4af0361179e25785e6844712bc11143b5895e0ed22f2c4af0bc9170e25785c28cb712bc32d45ab895e16aa104c4af0412263223ac4af08e91f1625785ee833312bc0cc459d895e16723dec4af102d1eae25789f88dcf12bc373898c801312bc00447a5895e205a2c6c4af0b19162625785888a5312bc29445c5895e1712155c4af0555193e257864e892712bc24943fd895e0ff23d1c4af0cb502c625780b0824312bc0904581895e160209ec4af0279138625784e08f4312bc4fc456d895e15b2328c4af0ca1094e2578253131915ae257856a8abb12bc2ae44a7895e129a2aac4af0aa9136e25784da8a7f12bc29f4521895e148228fc4af0a3d140e2578502871712bc1c544e5895e139226cc4af09b113fe25784fe890312bc2404797895e22ca239c4af08e511b6257846c88ab12bc22a4783895e258a232c4af08c9111e25784468e4312bc390476d9af60a820dec7b1139e33fc0de84e68427287c1094445813e1db4222409d813a0d323bac7710eae1c5a37ec98519d2177c362443d887a2612273ccff060511c66bd801f09ce29446b482a0846708cc36643ef97a225fc5f385450d59027604e83ee84f3070413c438592fa0e14238884a81a725f430c82f70e0214042fc84c9007e034a13cc97d11d218640e4827900be11c60708470872f0b040134321844e1f3c35442d78f962c4c19082d7072e2e1a181c30310ae1e020ddc08706360c7c41d87fb0375176650f8213904a084a0ecc7c30dda1bf411241a3935e017a08ec11d03b2176208ecafd16262e640d1811d0f7d0d5e65889831936119c3d886d0837b2f4401587b106ae06f436847538f361f3c07a46d9804e190e36c883f0c860892083c753108102ae05581068ee709c420683ee8ebb326c2fd84ed104a33ac02382c080a301442b444af895e262a3aac9ef12b61b16362898682071ea408184088dd70ee428687130dd62e1a39bc3a7019219222e8c3ab143104fe64d897d0bf627ac09f87a28a5f14bc4be448d970e0ee44be8b990d521c943cd85d115f90e96010801d095a02b41d5838980ae04ec20d853480830e941c4804081b700fc27c80da85d318645cc874905d21232322c983087219120e3c8510e6e071a36bcd290cde1b5c3e486e3044a21044f7895b19fe1e0203bc07704fd1d46454861912bd01e64c4849d0c4201e420145c98b9228b21bcc63906f11cd639084ff13c225fa362c61114cd049e38b86c5024d1c5e4c38cff0d71096e09c8239131e096a351c0810d451c560fc87b089d314cc4dd84e88bb32e640d185d913d5040e24e8102887b33a421e46fb810e0e7406f419d92fa04d40ce4011844e004457e46f99ad2256c25186e88c672f9c6088bd10d1e07e431980f50dd72bf42a78b128dd335e44c48d690ac60a8236ac98b095e2604390430f899e0c3c28587b510d11b4e11287af1081084e68482128da31b6c18146b98da61ae430886e88d271b8c34945778356148a0c1c57703051b366758cff0a651ade4be8b850c320daa0fcc97f17ce07e2356c7650d0d181e4c28323115917b60e58606817702ec14d85ec8d5708e40438983073a) (q (ReplayFast.packedGroup 6 0x26241df865100d601f44bf854517a2012c5cc8449170a0ee44be86390e4a0e6c5f38765150220ec2bd840d0d1209c465889cf024a123c2438ce914de0adc50e83ff01ce0c4c202860b042a033c57e83e70f6228342588a7505aa342450f81471a01049664e865112fe15145e8804b173211245c283b912fa18e4392839b17ce1d94540898b0af632c44e7806b072209c43448989081a20ec21c83bf0ee604cc092898b08720a0415b80f904dd04966748a6f09560adc50e83ff01ce101422b85d7019e2bf41f387b1141a33fc36283a88217125c212409b81362624085806b130e02140c8410b9316260c1ce82b7098610e4140848f077e042c0948773026609ba085c38106ee262c4c18439091e01f44bf8275073a0adc1cc810b03a1041e328856904fe17543ad810a82030afc05b82a4813735ec0258b990ca22f440058449170a0ee44be86390e4a0e6c035807d12fe15145f387651502129430c8ce9013607641bc81550d861df444084e90d8a14c204dc06b010a026c0c889868137074403e865100962e640aa804b00d61944042807d130e04dc67f8ce903de262c4c18085130e0adc080885100d60e4464e8cb11312194403e897f12fa186450f831b063e20ec3fd810708ae12ac04d80ad0956115c4bf883b0ff615a418f831b130e260c24383e30916127c06782350f2a091c1e38565098a26844038093093a192a04dc63701360b3c4da878d04aa058c548410780d601f44bf8c9d020232c450f883b0ca21fec2b4898b130602144c3885119fe10e44c483bf009625f430c8639170a2f445cc8631004a30441bc81d7149612ac1c084ad06ee0654083883b0ff615a418f831b131209fc0a883dd0916101420182350f2a1d3c24e81230ac9041e15282c90bc6033c3a78afd020e0c7c18d897f0a8a2f9c5e884870916049411a87950d3215942048b1283df03ac68481f082ab25f431c8bd118221adc1cf41478ca201ac03e8783009625f431c8bd1089608ec608839e826f2e141dc8b9912fa18e439283ee821702144be86190ca2041e31b809b07ca0b3a080c98b13120efc03e897f0ca211641618987020201ac04281908203260c21c83910d620e041be802504c2065415282f100ed03ae27681911939034632480270d3e1b9425b81070449021605a898a80d701ac3d2897e80d7261c03585e70fca120445183fc80d707444c58989010a261c19d898500d6126c255838d013e260c15b85d7130a0e34247855f07da0df4387409f905613ec1c5406b93162624085898500d61324088811304e610341c6881b01d60d7c305406b83a2262c4c483bf1af6042c02580850c72261c19d8bd1173201ac5898101170a29cc3de8be7147e1d24382871d0f0e0a8c25285450f960cc43618cff130a123c0438ceb013e10341ef83e1081616640f9852d047a15a43bd8c1113d61df44408717026e261c4c2898b01a21a9c13e413795fa032432484e71a1204dc2f584ad088904de3e58b1314ea14c40ec84b50d3e1c4434c409f930a021c247806b010a04042a2898700960cec5e88b13054618e419887bd17ce042c09b8447090207444c58989077e2e645c28a73147e1d24382871d0f0e12943618cff0c3233ac04f8985010e02140808987026e111c240898b01c204cc1f4814706ea155c1c582530ad9051e4c289830502156a04fc59903e6027c296823d043a1dec60889eb0efa220438b814713120efc14d835d0bee14043368403112a055430a41478f0207bc57e858301a2200c0a387030e1a224c330827d0aae13e4317829d0e5507be5898a73147e27ac3e580c903de192468441ef9af61f2c5898a750a62076425a869f0d321c4409d4147931603441de8229056e260a09bc985047e1bc444f410b8676261424780870ba60742080c985091e021c080833b04b504063d2897e810b262c018897c80d726141c68085131600c44be8619120219444c2838d091e021c13a827304da260c080806b130d02161be870e80d7262c018897d0ca2021402180d903a2025c03541018eb607444fb408590aa162c4e3876f0a39012e4c58987010a260c025803112fa13ec397838a815312d432683ac809713fc4bf898b009607440a3405383ea0c4411f8374809713fc4bf824b0096138c4c581a10216117c1028985010e123c0808053040a2614247822303f5014e4c4857b02a60efc2d18569059e014c20081370c6e125c24d828d03de0e5410180a9047a06dc513422389fe25fc271863703a107ee0858101040a012c167898504e6261c2698851071a1d340fd410180b613fc4bf824b011e0402102c10b1316011c018897c8217261c0428983131617a44c380851306119c67f8cb109fe2f9c2718bd112fe15142358c9b16261c4c05786c70d821b2c3538afd02ea1d9454089cf0d7221443b4824b0f96012c4c28ceb010e123c1c6825b170a18141f787b106ae28346848c1113d606cc50f85310d3e0a2411182510ad208144c3874d10a213fc0e8810a840b35e40ec84b50b0a0bdc102428989c62614247808709fe25fc125804b1316262422d8153077e07444228989130a09cc206881b01d61002027c5690119012e4c384ff12fe262c0e880851306012c2f48985009e02144c1898b006225f427d872f0715013e087804f015a02dc29a8373028e22b40a04085810a) (ReplayFast.packedGroup 6 0x30c06581130c3206640cd898b095612b42bd88b51172064c2948665032a22dc33a848b030e14920d2c1b10cb21d0c3f081e3114617920cdc0e3015a0eac02880670196030c32d88b68333038c0c880ad00ce032c06189a30332038c056806702260eac06a89a30e22168c243847f093a1884103814b059e261c14584d30c16262a0ccc98b033225f430c86f103261eac0ca4199811a1c820cac99101c5064e161864501c20ef2046c0e3075602b43888051011a0b3a0c8c98b0fd2038c05989850e2202b44d182c7031e1aec4c3418f81c626242bd807d059d062e0a184e90d8a062a036c0e3016e038c059897d13160e3424789810c32063c2ea82a500ee146c13f867f00da1c442b4800500bd01b6004898b130e01b43a580730b7616dc26a418f816625f44c08619005e001417f402f81c6015c1c6898105b2261c2698087005e038c059897d0cd207441c985d0805f07441c583930e961744017853d06ce1e32059c0b301c5058e4c084fe828f0dfc07141439a5200260048980824b287c092412983da1192092cceb141a182436c411d8336132208ac8f90bfd041e51e8a1f01a103964c2839d010e262c247843901ee0bb2071c97f130213fa05ac3d308e624f431840a997a22bf43e58b1303aa047204fc7b509ee07240e080870c32142c283867100be14ac11f8115113d01d635482cb044d01ae11f83ba809733fc38b86d1031500c64c4897f029613d44d040258c321332004c98b016a02a404f8c9d0e4200c4025897d0c7201d43e584ff12fe151458983310902111c4f680250012136c1c589870dde33ac5cc815509da2f9c5e88c11170a214441080e515fa11343508983015a0e4439d84490d8e0ee43af87651502129436187570e621b346b4806b09a2128c2aa82770c2e18243748643004e33fc3e584ff17ce1c845e8897f0a8a2bf422682e50d3e12d452585850b3a0c1c04540a999fe027c64e87210062012c4be863900ea1f2c27f897f0a8a2c4c1988481088e27b4012800909b60e2c4c386ef19d62e640aa84ed1a121cec5e884490d8e2f9c5c283b90ebe1d9454084a50d861d5c39886cd1ad2260c03584d10946304442880ad104219843a383911962148c14380e315fa0b9422681b30d3e02a432140e58012120426d866100620a74071c97d0c321bc42d688370c02212c386852680d701ac2fd4009930e1c8427f897f0a8a012c5cc8bd108921b1c5f3803112fa2e141dc875f0eca2a0431c80750f962c4c198809f193a1d5c39d84a50d86002465887b10b22120422389ed121e2bf429b866f046600946b489830c32038c07284a307221cfc0568d7b05ca28b414786e3044a21044f78a7519fe34244128c110611039627389868013164439084ff12fe15140258b9917a211243638be7006225f45c283b90ebe1d94540863900ea1f2c5898331013e32743ab8983088e120430b89ed121e2bf429b85fb0db60024273898680131c8427f897f0a8a012c5cc8bd108921b1c5f3803112fa2e141dc875f0eca2a0431c80750f962c4c198809f193a1d5c39d84a50d86260c30b85910902111c4f6890f15fa14dc2fd87ff0c32284c01f83910a22038c4c582af034a00946b484a3130e00243888105131235ec1478111022612b4072810719d2021c1e08193099208f404584970dbd041e5068cff1a1103966b48a7513de1bb411288410e2228b204fc03112fa027c4c3407580ea1204223803112fa02844c34075806225f430c890109fe111c24081d11316260c03a89850f060adc4c385ef0722262407287e30b0e00fc067c98312fe12b415881050ac2044407480f1098a086c2b480978b8e183a03ac72109fe25fc018897d1306033c10b80870c3224040e88075012e120c018897d0c32240427f844709020744467849d020e00fc23081b8820f0e74043854f08b9018e4c1839d13ca0b3c03180e105ea120c0cc82e30ab9033e4c1803112fa18644808447090227b442c8107007e00cc2c3854f019d041e018897d0a9e260c1ce8087006225f430c890108b9033e1ce808709fe25fc0e880ad133e1fdc44f85b501d203c44c387cf0e8e148410540318062262a04dcd6919fe139c4ad864313de02ec37686d2810b35ec4c484ff12fe006c00f808b14a21b8c3aa8340804b262c018802480fb11641df88150296103c41c406b83d20552027c48f010e151c021804f059d0096035802509c2261a012c06b010a00944c18191130d00960358025010a06444c3402583a2262c15b8125193a026c4c58989077e1944035807d12fe15145e8804b173211245c283b912fa18e4392839b17ce1d945408619019e04a422c86170d620de40aa80250eae17ec36d86c512b6292c156837704c2041a094c65100d601f44bf8c9d0a8a012c4be863917a232c409487b107ce0cc457e8b130b561f5a094cc9d0ca201f44bf854517a2012c5cc8449170a0ee44be86390e4a0e6c5f38765150232c44e7898b08720494067839101d61b6c04d8155193a287c2df898681d718dc30c87fb0ef60c5c2b481430cda157c0c7879e819f19442478ce907d6049464e898b0872026c035807d12fe15145e8804b173211245c283b912fa18e4392839b17ce1d945408085072228741cc8569019e2bf41f387571102261c67f86c502aa184407583a8824b32744c584390136))) (q (ReplayFast.packedGroup 6 0x256c0ec4005828635a444084e90f92261c0618d891b16168452887db105e032404d40019316261c0718009058600044de83ab015a1c44002856314a228b44c480810f1a043428380ab04721c1c30689850f061a0c03840058012050c071800118222c4c125879b17321c7405683ab05861fa45e8839b14a6184c123824f06d21c440028091005a0e340398323064e18342ea8cff09560bcc3d281f9018e25f428381550de218640d88803051e1df4046857f0b3615f426d800701c625f427c88e9077a131c4ca8989064a134c3a588990cd5001e2cb8983193a212c30b87750bf619b42ba84e7000e256c675853109da34244a480d5079204bc24284c2805b00140008369130a1e0c0168733107a0b442a1808d09f6188a06acd690c85031e06380e2819b08dc0c5402d81c60b0c00083690e22032c40184470059032e4c18391015a25f4396823904b200f409a856f059d0016071800118222c4c125879b17321c743f48bd10736294c30983690976001405b898519d21aec6bd808d05a232743b8867b088e07e401685df1006062c20a8d68800b12ec0008369088e032c00480e300023044589824b0f362e6438e80ad07561fa45e8839b14a6184c25d867b03f21b0c1b48447090207444de871100e60c8c39e8cff12fa141c37888030afe165c2ca859b0afa136c425866d000e33ac0028d690726123c06682f504320434036827f015604044c440cd81c60b3c0df857b077a229419240cb805a1f7440185af0b4e08244be408d8b4e165433f402d930a1e0c2ca859b1429001e26784b88003038c0048b130e261c440468d6900022614675898b00e60c8c1938c11130e33fc3d287e90d6a2f4405786c714a61294003887f0e7a14bc3618004800f002407180ad075600044c582c3130a261c0398323012218342ea80c70012038c000898b015a26141d582c3012218344d1897d000e038c004897d0002262c30c86f1015a0eac16189850fd201cc1c689a30e2211cc1928483005a00240718483015a261c2698473010e0b0c1d580e111320654162860d132a1d34335402d877a260c016860d0ad60b3c30183c1088618f2003c6f10c322624003899501c20ef2063c7070f1e2622048c0e3075602b402b8535018e195a003c00901c611641618073064e0c8c1c683ab015a1c444c1802d0c1a17544b3899510860514070863d0f6500160a1887f0e7a2e64283815503620a3c3be832d11021f243c0895b0c86252468484ed193a179c405400181c61c4405689a3011a294458987130756032c4c4898b0ea6116425687e90d92001c00282390002073403d80910b820354167828b095610b40208404800b002407180ad0756023406589871346262c0038b130e261d4c36486950fd22f441cd80f7054612945cc897d0de2189c6bd87830e2229446b4812107de1b0c0668073067e05543be80970e6606bc1de805f01c200140e880510abd03364c3878319d211a403380c2812f050c4c18c9d0c2e17ec0254067993a1d5a000c009015a0eac16187e917a20e6c6bd8d69058e05c439e860d000230446748a530c2604840fc86c301861d5c64e80618cb20e2a003c0e301962624056898b0756261c16184ad0f06048407f897d00c2001c0168552800f001c4b38475039a02dc048846901aa019c1068983018e0334089821b012d001e0718989051625f430c86f10a0e0eac16184ad08b2210c20285f90826056420c811702ae133c29f82f90956265c4d2841b046a001c33a85db007e0b82030c00901c602b41d589a3011a032c4c5898705861fa42a28b130ea61c4c3648bd1073626243c1812117ce1d945408695094a03dc07f879d148a1b0c2838b990e2229446b48051059e0bdc267853f13ba01840aa81b10efa04a416c84db0932022a094c009058626246bd83ab015a259c0e880c3028a183467440ff81c600240a18b130e2602b44d1808d0196262c3a986c90d2a0eac4c382c30fd22f441cd854513121e0c0908be70eca2a0425280f7173211643088cff1ad21c4416387070d06183436e8c1119d2201c0fc87bf0d860cb43e480ff061a04a430c86f10f061a0c36e877905a20db42cf85950cfe1c341874129859e00c423a80850cce1bca07fcd6919d230440908d7b14a22e1c539839f0efa030a07bc0e30012032c4c480ad1346262c1d58987058611643c1871105de016c02384a10a6a25f41d1825d02920334383883d12ce0a2c4ee84bf0412196427d84530251032e35d8986811b002407180ad13461c441d580ff1312262c16180cb130e038c07f8989015a06444d186bb0119032e29a884d00ae024c4c384d3019626141c68087091e18342b582cf04a20c12065c6bb130d030e440818a811b262c06684ad0222032c06180c712fa186425586f1130a123c13e84f90e4202340ca802304f609cc070834301ee206c1db844306b219d422840ff81c6064405689a301fe038c4c3897d0de21c4430c813b1316038c4c3857b02be021c35d898482bf038c4c382c30c8a15ec390802312fa1c441d580ad02be032c29a8515034a111a0afc0e3077e11640fe815f03fe080c315413b859e0bdc118898b0326038c1df87110b462274446864f060e04ea0c9c4f30bb600fc2d684f90b4a09f44c284cf0ae503fe071819112fa1bc405683ab0e72035407f80670a2a) (q (ReplayFast.packedGroup 6 0x2b43e5802705ae1e0c35d867907de11d46bd8be70eca1ee45408031094a1b0c02880e307561c446c48a5107e20864086808f119e02e42ea4051818633a4039860d067a109c16c82bd0902111c1a440278012050c071898b000a00b41e783d1095a116467f898700022bf40ba8b130e261b243908bd1073615140078d6905860eac05687cb130a33ac05b860d182212ac216828300ae195c51287a50c26294c4be8b85038614d430c803f1306326c5f3863914fa1b0c0888113021a23a406085df073e1c043e485fb09da139c684895b0c86009c05d8949089a008c0a5868d1732265c0db86ce805b00240a180e319fe261c0008afd02ea2c4c38986c90e422f441cd8545001e00141e9898b0f961c444c486bb18222614675861314a601cc05b832302c60c9421681d117ce07e424186c3080e2e14302803113d6220429986f909ce1e042fd85851936234c24a400f8e42038c4c5800505860eac056842d001e015c32b8535017e03140e883d4801f00244c58005077e26241e582c3075602b4306802d130900160028be709fd0016071800115fa262c007898505ae15143e58b1305761a1c071814316261c4c0008afd02ea1b2434a85450dee1f2c4c5800f130a0b5c15d8a81094a014402d898919d212b422c8d7b015a1b0c0028b85170e1e4411c89871822184467f832d0f4a020c24b87a317a21ee41cf84ab00622204362895b0a6207641d384ed193629fc2208667030a0472041c7a51316016c007898500022bf416b814301c6304467489851af61c44255809119361bf44ad853103b20e9c276839f17a221e2002c14301c61514589871300022bf40ba86c90dee1f2c4c5800f130a0b5c15d8a810d2a1294361805b131233a422c8d7b058602b4388898719fe18443d1832d17a21ee401888810d8a256c29881d9074e020c1638239182227ac2768c9d19361fbc4cf8b99031e0012041c14301c6003c4c2805b0a8a2c4c389800115fa05d436486f70f96262c16b82bb150233a44c387a317a21ee401888810d8a184434a84a50d8633fc196895b0a6235ec0ec83a71822020a04dc39f086102460718239131212b40568a7f133e1aba041c0e3001e26144c5897d008e2e6431c8ce90a8a000457e87cb162617cc32480c910f22f42028c4ff17ce262c007898500022bf43238083058e2e14608889716261c4c0ba86c905ae1e1c52987a300a1020e27f87a301c6016c4c4800f130a262c589871300022bf40ba86c90d2a0b5c32387870e5212945f38711003e29446748d7b0a8a1f2c5e883ef0f721b0c01880c31ad201f45c2805181c6050c0008afd0f962c4c323898b0586016c00789850e22007c5288ce91af61c4c0ba86c90d2a0b5c3c384a50d8615145e887b90062030c6b48201173218ec44086c519fe261c308832d12b614c43ec8c110e6d00c63be8c1113d5003e071800900b6262c1618001075602b438880730e42010402887a5001e00c4675849d06720cfc3c181d109021e34232855f059e136c09682d90c19003e00480e3028602b41d580011316016c020805118222bf40ba8b130e261b243908bd10736294c30984ab00e626241918087016e12b46bd85450f961c443d28be703f21b0c018849d092e07442408091003e191c1c9855914a235a45c28a7d073e1df404d800901c6050c5e883ab015a12ac608807306461f2c58982d9001e015c26d85350a760444062894d05b62e64041409b854a04ac2d48b99046a03244a6804a8123038c000898b00b6010405685d100ae002407181430e22016c4c489870b0a262c0568cff075630440008afd02ea2c4c38986c90e422f441cd8a5300e61e940fc8323016e0a94383897d0c722e1453e839f0efa22043c086130d860cb44ad8531006207444eb849717ce12ac1c684ad1af615143e580510ec20b3c09582470f1a0d6c5cc83350666032413f809b03c9020e064804a8083038c2558087131212b414586770836010411a889e8063002407183ab015a12ac0398323016e262422c808301c6262425683ab015a1c4400f83890061020e04182a50baa054448b8051119d020e0718989015a015c1d285d080b71eac4c58091130a03dc00480e30286262c608800115fa05d458987130d922f441cd8a530c2602444c2898709a60b0c2558cff00e612b419180b719d61c4431c85630f4a1f140fc848303a21b0c2038b8514fa0e7c3be88810d9a020c5cc824b0e72117c3a6887f01aa024c6b4854b04ae02ac07183ab015a016c29a811302a6106c367815d0492269424b84fc815735e437c80970f0209e414740838012050c071898b1822000457e817516261c4c3648bd10736294c03989870f4a07e431c80b706461f1424181d1080e2e1453e839f0efa22045f3861919fe021c2a287cb0e220324055864912b6342429880e10012038c0a18bd115fa1f2c03983230906101c5c286390192158c0568cff130e0b0c1c688a5113a0e4c19b8083059e03442268c9b08720c5431a843681c335a4070864281ef0024071898700e60c8c05b897d058e0a0c2ea878e81c3050c5c28949004e0a3c22682791939035600480e3130a123c056898709a601cc1918087016e0e3412587390e9a050443f82c50126013c128854a8157261c0008afd0f962c4c27380c90c522f9a048c6bb130d00b635d8986800f) (ReplayFast.packedGroup 6 0x32740448096813f011c0178041000200245c28b1300e2026c4a58be708d60ee405786c7097a02b44c384fb08ce184431c8c11010629f4040839f0dad02460008041008e2c4c04d8be708d62e141dc80af0d8e01c425e89870c2202540008981028600bc023804101c633fc589809b0f6202442838b8500e2273c5f3846b077202bc36384bd01ea12b40568391010e027c4c080e3010e1bc430c82b7072220ec18b877b0cda034c3c6884b08860d144a9409f8e2e1f2404f8143008200bc00c8a2d18221c54025409f80961b446c48d8b145a256c20f810f0c8616d42ec8235047a30444f5890b0d661e7204dc041170a03d460881f88123000402080470daa00bc5c28b1300e2273c5f3846b077202bc36384bd01ea02b41f787b10122074204bc001008200bc4c0870b170a0ee405786c70c3230440f0866914a61af40fc89cf0f6207440568090812b0004017814319d2273c67f822f0f621f2437e80c312b61ebc3218317087902460a186d501c612b404080c319d2012c41d877b0992023c3c680a7068e06ea040c98107220b9430c8a51145a020408686710fe216e4438408d89b21a12044c981130e186415b8391047200f4044870b0cd207442238077019d02260008041008e00bc5f3846b1822014452984bd0d0600f422082390f06261c15b8391015a15bc3bd8089036202344c084fb027a118a046cc9d0ef2273c26482cf0df619740018ce9100e29bc3fe818a8113010401780ad18220e4457e81cf05ca05d4674803703f20332041c9810362118a03ec98112ce0b642e24077930212040504073930213fa02ec0e3007a08e41c887e700ba0632038c0410e2602bc07a839b1822294a036c9811a2a345c0ee897d010e0e34474809f01a61542035c1d913de25242a6818280cf26040a1802f1ad225f431c8b85130a071404f8507193a29f43d8809b0249015e1dc80570a190146020805080b72c4c07a817500af21d45c340518d8e10d434d80ae809f1a440c540478a8a038a020cbd10da900be0008cb0805b12fc0e8858d0555009e0a18bd119d226146b482370d8a062c4ad85a1145a190c1cf81c5147a10f2000c9810001004608c80e2800b038c528811b121500060168b870772261c0178bd1015e1a544c5897d000a26143d286c71822294c25286bb1af61a0c3c18ce9004e35a405680010082038c2238481130a25f43418783170e0ee4000870b0642004457e85790dba19fc40388090c4a144c3c684db06920e8a020c1f90d86011c07186c3130e261435d8d7b13161a0c3c18ce9015a1b7440388090f1a1afc06180410eae02241688c9c808f037401b80c3008e019a01bc03701022942023c6c3088e12044c386bb1af6262c3418783018601043ab87f319361e143bb84fb06f501062238481130e1aec6bd86c30316177c64e8c9b1016026201bc0e3130a1e0c11c80ad006e26143c18239015a2024038853f0dba0f6c52840378f1a294435f803703d500b60718987005e2f4400080271ad2262c056802d047230442a7848115fa14340578005130a33a43c186bb0d060c843d280dd1af60e6c30981f914a61b0c22381c70316294404080710f1900b6004814301c618644c3802f17a20004013898b19fe2e141dc80af005a01cc0438c1103c212ac3d2861303f20e6c52986c30902111c027800901c60004016838d015a262c161808700e6261c3d28447170a07840178bd1182207e41dc80af0c260e6c52986c30a9e0c8c19386190e16009c6b484590082000424080a1130d01064c18c9d05ca1d5c02080e3075602b400085170b720a2c17e80ed05f501062c4867f03a216ec2db80471af601040718983095a0b0c255838d022203a408980f1098a086c0c385690b8e223a020c7f112ae00fc4b3884b008219c40958a2d1732055404b404f895a262435d84d30f8a11cc0ef8ceb09061e5c13181c703a214cc37c87811a2a345c2f5868d0666204c4068a910656068c18040058012038c1638073064e0c8c2ea8004808f1d2c26a403199fe049a016c0e302862e141dc8987005e2f440578695000215140138d69131633fc4c28ce90c22011c3d28b990ebe2f9c35287651502129431981550d861df419688810f921b144ad8643074e00b2017c98b0fd1009e0718987004e26144c586bb13121c84161871b00021c2c2bd878303a200bc0a180e313160b0c0138985130e1aec4c483bf04022e643908bd1001611243d286c70002304452984a5088e12040e8857b1af61e0c3088ce919fe0ba42a781f90d86071c19686c512b614c43ec83a7005a0554163868300fa1cd406e82ce805f25f420a82c70d0601f439a82cf01ba0234168402d888e120434b84ec804f1e84071848f131602b41c682c3130e0004059802712fa00b400480e3016625f44c58073010e0c8c19380ad07560b0c4c3800109a607442238031015a261c26986bb091e02cc4be8087071a000416c838b0b7a147c1288619005d00c630681410a3627dc38586190b1201ac036874b0b76048a016c9890af61c6c2a7804f047e13ec2c44027930610e4071800905860e341d580ad00ee0ae4306400f81c6021c1c680ad113e010c07480f101290016063828280030024071898b000a00b41e783d1130e000457e817516261c4c364872117a20e6c2a2800f1ad20f4c16186950756)))) (q (q (ReplayFast.packedGroup 6 0x3e02380410daa050c00080e30176262c608800f03f22f9c235805114a612f44c380ad130a021c1c68ceb004608e40598d69004a260c34884fb0d9a1f24125803b0ec6010c020800101c600244c580bb1822003c0fc802302da092c4c280b7004a260c0b78987015a0e343b1898908b61c1c4b384bf0c621d140c480fd0181010e4c48d7b1156037c0a9802101da0a1201dc98102ea2bf432c838a804b010405d8c11001e07e401180e30daa26044c280b71316015415b8987015a08e401e85670df6035c27d86590a120ed4021402392fa2e140f0400f828600bc07180bb131630440288a5319fe261c6758985046e003c4c48023056e00944ad83030f021ec464e80b700aa14240364025805e000402080470286038c4c08023008a003c6bd8d6901762f9c235898b1822014452984bd19d608dc36687c9054236244c48d8b08421ebc18b8cff03b2261c14d89491a1228343d88c9d0076294417a88dd056e116c0568985010e0e3405b8055021a259c28485b9004a017a01dc98101c6008c4c384fb1316003c4c48153015a2614043838d007600e430c8a8904960f1417283bd0be2020a011c02f0082011c00081430daa003c6bd80bb17ce11ac608805114a612f467582370d9a252c67f8987130a260c1ab84b312b6342429881d91292345468b893710261afc1508d69016601b2010c14319fe261c00e8023004216145288692808b003c4c4898b0c0e10bc03f887e805b1f4c3fa400f80020104023802f0286038c05d8be708d6262c608805114a612f467582370d9a33fc4c38985005a260c64e81610f6235a427387c912b6190c25684ab008a34244a485eb001e046c067400f805e000402080470286038c007898b005a260c02a8985016e058405d8be708d630440288a53097a33ac11b86cd130e32743d884e70df235a43e4895b0c8633fc0228d0912920adc2848067051d01160008041008e050c071802f130a02dc4c5802d130601540b080bb17ce11ac608805114a612f467582370d9a261c64e87b109ce1be40a9824b141a074412180e31316259c05d8985042e0fe408f85fd054900b647c802c8087030c153402d9302261c27d804311d211cc269874d015a2614043838d005a0aac241846d0f2e01144c3806310ba213c29340638002195428c40458c32179c06182a703a213c41c2402d931605b40228473130e134c0168984808b261c4c2838d131606ac0618981000213ec2f38539054d010e01780010082011c36a81430012038c007824b130a02dc05d8be708d6262c608805114a612f467582370d9a02b4043838d12fa08e4059816f01e605b406280430df2116c383896711f21bfc30684bf054a11e4132851502120522021c983056e032a007cc110176014452980e3005e050c0238041131630444c380bb17ce11ac67583af046e1b0c36680c9130632740b087b11ad2139c3e4895b0df2190c007823f046a08f402180e3130a262c0bc80ad130605dc25d84bf130e217c2698045090611842c44045814e21fc384809309ba1622021c04301c6050c11e82351316116c67f8985010e0e3467581cb07a2053c08f84ad0c62079c21189491a122834662894d0ef60b34282404380aa002407181531316260c15b898709a61d340568985010e0e341c184bf00de12b40ad80cf008610cc2e389a502f605941b285ed03a6152a021c0e31316116c0a98983056e02ec4c2838d06aa095c2b483cf07ee1754107824a801f00bc020804701c6050c064898b1306058460880bb17ce11ac1d786c319d608dc3668987193a1ec427386f9008a25f4021898b130605e44c28177085212fc1c682b706aa261405d81d10a9e003a021c02f0082011c0a180e30192262c4c18161182202ec5f3846b075e1b0c67582370d9a261c64e87b109ce1be4022897d015a2614043838d00c6153c0214063805e0104023814301c600040648983193a262c0b08c1101762f9c23583af0d8633ac11b86cd1ad21f244c387b109ce256c32186f9008a25f403180ad130a021c2a7883080c7116c0a9885f0e9a33fc4c2806502861b54071898b13060adc67f8987130a021c67581cb0b520f442c28631129234245068cc510760714169806280cb019425584ad01a6261c42f84d30e9a035417b81230c5903564c384d3022a0c5a069ca0d1a1225242f5868d0b0a0a3c0da81a911f20914126830b0b8e194a067c1431316260c15b8cff19d626143fd8a0d1a12252434684231176265a037c1431316261425684bf19fe0e346758d1506a2252424487d080cb00244c582b7015a26141c180fc808b038c0a9898b13060adc05d80ad130a021c1c6823902de1d643bc803d08820ec413480df05ce0fcc1fb804502d20b3c037806501f61752064c0010ec6261a062c02f000233ac11b894b19fe261c1ab8781033a1612061c9810fa9030607181530ecd02fe4c08580805701040a1898308ce326c1cd802b14a61fe405c40bb8f9a260205cc02f0002050c51e825f09a2256c1cb86428157294402540a7930a021c2a4409792fa262c04480470daa010400089810822261c5c283b9015e1b1c4be8c1103c218cc52986bd03a2111c03b802f02861b540718981193a1ec44a5898b0872261c30882b707220254247804b107603aa044c9870112025c09e8077013d025e0448c9d0122) (q (ReplayFast.packedGroup 6 0x262420683bf09561d6c05d82df00f60264052845b093a125c24d840505561154449888d09b61eec3f0837512fa08fc51086f109de016406c86410222044c445874101dd0266071807b130e13ec05380b7008e010401781430006000436a8981130e048432c8afd013a2e6400584490d8e2f9c35d898900ea1d9454084bd1af6184467f8ce9065a08dc3c0895b0a621fd41d384b304be02640aa40bb9302261c27d82a505b20e2a04ec003008e01045f386bb131201d43b2809c814f26042e2409d98221a3a03fc0e30082011c36a80011302050c00189870d76262420683bf1af6184467f85cd04ce02f41948323080a2f9c674844b08b611ac5cc84490d8e01fc3b585110cb21e2c57e87b700ea0aa43b288091502186c25e877f065a1a443c0895b07de14c425983a70fe901fe4c0898709f60e2a037c95b087a01b629887f480d7000c35d898680cf000c35d898680cb038c4be87070459018e3c1800280bf010402386ac808b30445298041077202bc3638502808701041dc80af1822294c36385028077011c020897d007500ae01780010056000a01dcb85077202bc3af839b15021d9405f8be6805b038c36a8b130f9618ea015c4bd0199009636a80e317321aa400b872515fa1a8c3c48793090619ca00bc02b1301000e00181d0801f11cc3b6400381c61b540a18001005e01044c080bb001e2e6422486c71822294c67f8987015a2614043838d19d6009411c85c101e61614001895b0f021a4411b803d03f222ac01540038daa038c0238143008200040018d6919d602ec5f3846b001e2e6422486c71822294c25e8cff130e26140438025047217041c680ad01e6161419687c90dd6005c6bd82a10c86168452889490e4a198c68481f9007a12ca015c2e9091900960a18001008e1b540178041130233ac007897d0c322e141bc80bb173211243638c1114a6055451e84d117ce11ac25e82370d9a256c2988cff04be342431c86b70046005c6bd80031ad20ebc4c380ad054200ac01d85070101005e07186d500062614043801700361564012897c802f000402386d5130201040178143000635a40218987001e23e426985ff0ac602ec5f3846b173211243638c1114a612f467f8ceb05360c5c19687c9002e32744e78a6f0f02256c016897d170a055430c8379020d010e023802f008200044c080e30daa050c4c3800f11f2134c2ff80bb17ce11ac5cc84490d8e304452984bd19fe26140438ceb1306326c3488763139e1b3458987c90e9207e41ab84b30172256c68481550c8608e42e087c6805b26044c589850ef21aaa00bc047008200bc0a180010daa26046b48ceb01762f9c235800f173211243638c1114a612f467f832d0f92261c0568985010e1d8c27d8b130e9207e411b878112b6190c4a48d0904be055404c86590715000e07186d5005e000402380411302050c4c58985016e000c37f80bb17ce11ac0078b9908921b1c6088a53097a33fc4c38ceb0c0e123c0598637045a0a94011815503f228f4268823712b61b34298801713060b04408806d01a1005e4c0800101c6005c47c89870e9a262c0568985071a00cc21c827511420bb407287630f6e06c422387e10a460f5c52f40178002011c01786d5008226040a18ceb0176304400789850166008c0fc8b9908921b1c5298155147a13445f3846b097a08dc366895b0a6233fc12f8d090c321adc4c58987015a021c1c68d7b005a00cc13a8a89114203943fa80db1292212c336829a8007000402386d513020104017814301c602ec5f3846b001e2e6422486c71822294c25e8985010e0e344c58ceb000612ac24780b30c6e0f2c13f81330046055435b821903f228f4268877b1296256c3ff8531002e038c36a8985091e09fc099898b07960bcc071804713021b540208143000200bc00788f9130e134c67580bb18222614059802303f22e6422486c714a6055451e84d112962f9c23584bd04321dec3ff895b0a62123c4c58cff015a021c1c688110bfe0a6c06882c1143e10e413a8c9d013a13ec04182e4802f35ec256802d056e10e413a822b13ce0272001c98b130e010c023804101c61b540178001028626046b480bb17ce11ac0078b9908921b1c6088a53097a262c67f898719d60ba40fc82370d9a1f2400b8003008a00bc020804701c6050c36a8981000235a405d8be708d6003c5cc84490d8e304452984bd19d60ba40fc82370d9a1f244c58cff130e134c47c85ff0aa21e044ad86f90c861c1c4a4815508f901164c48d7b0e0e055451e825f09a234244ad803a802f260401780010082011c0a186d501c635a405d8be708d6003c5cc84490d8e304452984bd19d60ba40fc82370d9a1f244c58985002e009411c8707026235e401085b2802f038c00b898b131235ec3838047005e050c02080010daa2604071800f01762e640aa8ceb19fe35a460882e903f2097c68484490d8e294c51e84d112b627bc5f3846b097a08dc36687c9107e17d434f82c10c32261405b80ad010e008415085170b920202021c0c712f900b600080470286010467f80bb17ce00b201dc1431ad201aa012c041008e1b5401780010286260400788f91ad202ec5f3846b173211243638c1114a612f467582e903f208dc36687c919fe261c0aa8a3d04be1344684895b0c86252468a8d17051e204c40784cb00cd) (ReplayFast.packedGroup 6 0x261c67f87170c221f2401182ab001e01cc0fc400f800600bc4c0814301c6261c3088cff095a02b40068d690f620a7c3c0895b0c86003c21e8d891b161784528838d0a8e10743c68235047a1f7a011c0411302038c0a1898908b6092c608849d0c42245c10381f9011e0a7c167878112b611c200ec0030d76261a00ac0e30006054c4c486bb130d001e0318041130200bc0018143003a154c57e800d027a326c6088057015e1a5423b873308ce35a403980dd130e33fc0288b8500461aec03b8a5303f235ec5898a7d139e1dd43d8829f070e1f243628213000d004e4c08003001a04f4397848109b60534153400d8006261c35d8989077e003422d843b0082000c071806313022e144be800d1822261c25586390242004c1cf80250002010401780e300c6000c0a1898119fe261c3088c11170a0ee405780230736294c4be812103f21af411786190d7635ec4c48811011a12040e8844700ee32743d8801500061b544c080e300c6260c21c82b70722261c35d8989001a116c0a981a10066021c247827d050212a42618393007e09bc4fa85dd047e0f643738306802b1bf44ad85310dc6005424e8341007211843e188051002162421e89af198a1f0466340399302018c00180e3130610e415b8391130e048435d8989001a054c255849d09360c1c18285d7016a024c0d38210804b29f412584ad0aa61bc40d8805907220adc2eb80b109b613ac3734013808226040018001028633fc4c38611001a30445c283b9015e008c1cd8a5312fa04840fc86bd045e087c3c0895b0a620094000802f0082000c0a189810daa038c4c3861119fe25f40068c110242008c0fc8b85077202bc1cd8a53043e1e044ad8a3d0d7a08bc30c86bb006635ec255846709f601341d3843d0eba021c2478275056e10e425681d10716004c2b48052804b00bc0008143000632744c18a3d130e1aec6bd8cff03a200944c080e30daa00bc0a18003130610e415b8391193a00cc4c386bb1af633fc24780eb04260762012c1d703b1005600180e30daa260c21c82b70722261c35d8989001a116c0a983bf119a0f641ef83dd1402157a006c981000600cc4c386bb131212ac0068025056e10e43a8804308ae00e400a81d08073011c020802f0286000c4c080011732002c224898702421b1c5f386bb1312003402c8afd00ea1d9454084bd013a35ec3088cff19d208dc196878112b601341d3825f0072261c0068025008608e409c8b9900ba01044c08c1109f6048431c839f00c2260432c80a680c31a2c03b844680bb10ac0cb4059930213ec030404d82860e843fa40258006010401781431302119c5cc8449130e0484363800b0d7635ec3088cff1936015c36086cb004a1b540008041008e00bc00181431302119c5cc800b0892261c09086c719361b04365873317ce1aec6bd8cff016625f4474855300762bf44e7809d1822055438b8357027e084c4ad806c804b33a4196804d047204e40128c1114a607e43d886fd00dd0136020800300c61b54000802f028626044c3861119fe119c5cc800b089204843638c9b0d821b2c674832d0d7635ec234847b15fa1a4404e87810f6201ba021c1d10006260407186d500c6000400689870d7626241df82b7087212b41d9875107221ccc01984ab002a00e411c870700860fac1ee8167080a1edc115874f0c5601ec3f9873d0eee02f42bb40438daa038c09c823905ba19f40fb826b0456296a01cc0010082000c36a802f028626044c3861119fe2e64005844902421b1c6088a53097a33a419684670d7635ec0aa8137147a1344037401581c61b544c084fb010e123c0598275002615a4029838a8027260436a80e312fa021c1c8803913ce013418c831d0dea26b41de8104801b0104000802f0286000c36a80e31302261c0908be7001a0bac0098b8507721d7c3b28c9d0c7200ec4e78b990016112436384bd13061d4421c82b7072200cc35d8d7b0c2233fc2558c110d6e05541bc84ad044228fc51e81d1037a256c29880428027260c21c82b700660acc39e805d03a1003607186d500f6003412d83eb09210036001800101c61b540068041005e000c00081430daa038c4c0898702422f9c4be8b8507721d7c3b28c9d0c7200ec4e78b990016112436384bd039a260c3a88439056e0e4401986bb1af626243088cff0956115c60883790d6e055411087b1147e06f44ad8531008500360e68015002600344c182b7072200cc4c386bb13120efc25583b302fa12b40c085d705260a4420283e107ba157a021c7d90426075c24780ea8067000c07186d5130e1aec4c483bf095620ec2068043130632743bc8391056e10e413885b10c1e03e41ff80330216039c1898405089e116c22b823500b2000c36a802f028626041e186cb12fa00ec4e78717130e04845c283b90ebe1aec6bd861119fe17f46748a6f07de1e043d8895b087a14c40ec40598baa016403d814680b3038c00180431306261c35d8989077e103421c82b704e20ffc0738405104610ac14a404381c600bc02380410002050c00189811076261c35d8d7b1312184467f84fb00fe0164179801303421c1c14a806517322e1460882e90976020c31c836b0892010c1bc86bd024201dc57e839f129608bc5f38b13147a19bc3e586990f021e644ad83a700d9016607180631302000c03f89870d76))) (q (q (ReplayFast.packedGroup 6 0x2b4006897d0022115427280130722261c000801b0006141c4c040038016362c3d78a2d110a221c4418019021e01fc01f801512aa129c00140158dc22602005c007162600144be80730136005464e8987004a01c402a8be7001601043ce400b80ce35ec5cc800b00ae1e6c023806d170a29cc31c800d1ad200c401c82a10066304436a802f037900060038b13000a25f4039809b002a3274034801300e201545f380671af62e6400580570f36011c0368639170a02b40068d6915fa02040168017000219ba00bc23300720a8401986c500050056009800712fa004422a807300ce35ec0068d69013e000a009c005000e2c4c038897d00e6026c02a8be71732002c02b879b008e01b431c8b85001a35a44c18c9b00c2119c0094011800a25f40338d7b1732002c02b800716261e6c023807100da18e45c2800d1ad201d45f3809b00aa0054233804300221f8400b809f0005005e00b82410005005e64d8012802b25f40338989009a01d46bd8007001a35a44c18c9d00f20222009cafd00d200b436d87ff00b600e43cc84b1006601ec3214007801a35a400a801300d626246bd8007009a005c009897d0056012c27d8986802f260c03c808a800f004c4be84e5000e00ac0114007802600140e88b990016015c00a86c7007601b40358d7b1312001c0068d69130632744c3808b00a6009442f801f134233fc24e8827002e1ea400140178072159436d8981028602140014013802a009c0028b9900ae1b1c6088a53001600346b48013000a119c5cc800b00ae00543638c1114a601b411c8007015a00346b486db0ffe00e400b8a0d19d20e3404387ad130e00844c0817e8043019402c83fb1af6008200bc00d1ad200540038467000a2e6400580570d8e3044529806d0ffe00e436d84b1006601ec3214013930632743bc8017002626043554027800a2e6402b86c71822294c0298055002e326a00ecc1114a608e405680051732002c0068d691306327415b803d0026007405b80e2803b1bec36a80d701c5001e002801d00ee25f45c38006803b260c64e8069002e25f45c2801d00820de200bc005130e0e440568239007a30442b7801700f9001e0028b990016015c363804500da30440038be7001a35a44c38cff004a019402c80631af62bf435485cb00be01a40138001045d009e64d8039039e00bc36a802680ef00340218077130d022e04b80028113024400140838daa02a2004c00900021b5a03fc3cd130101f602081f880f7000c0a183a680f3022c4c0407593021fb2038c6d50545018e03180dc80170104005406f8002010435e406d800212f2034c02f0f6100a6020802901c5019635d800280c3154c001405d80820e7a02dc0010581015e020844880ab00bc4a54053805e273a028c6830005013e03181da809b038c0318498809717144c0404780820e6a021c13d000500fe03187a68073050c3e440338286256a015c72f13010096308800280470e2c4c0401d8c32260200dc6f1130100662678002802b13fc4c0401189022602007c8070005001e3998002800b000c00286bb130d00160028989130e003c27d89830022018c0718005000e0f4c0e889890932054c051401192ce0152007c0e300c600141e989890932054c00381d100fa028a003c003000a0f4c33c8986800b01cc00180470daa001c4c182b7130e1aec4c483b112fa2e143198041008e00bc000800301c6001c4c182b7130e1aec4c483b112fa00140a9845b003a35ec64e8c1100a2294c4e78be708d612f40068d690f6202240018143130e1aec6bd82f70036007c31680aa800b01040018b130e2602bc34a800713060adc64e8c11001a35a4039805114a6261c35d89890762026c009802f000201040a180e3000600440068d69000e260c4c38c1100e601445298b130e2602bc34a84bd056e1aec4c483b1013632743d881531af6273c02a824b072202dc0d684bf054a06ac134865f0e9e005400180e3001202b4003898300aa004425f82970956261c35d8989095a054c039824b001e0064002401580961fec1b181d08027000400189870d7635ec30884bd19d2025434e802a8023000c0718007193a260c03982b7130e1aec4c483b112fa35ec0068d690396047c04840078006001c35d8986800f001c15b8989076225f40098007056e26241d88d7b00e6000c0068d6912fa04f404f400f81c6000c0568d891b16294420f896d0f1a023c1b8834500d218fc1fa8722800f000c0718009008200bc0a1873308ce30440068d691936015c057869508ee1b2c003897d170e05bc0b580151626016c056824b02da01c44e7800f131235ec0a9845b095a0f14318843f004612fc14b807303f21ec40258a510022242a011c0010006261c6748037009d00564c0800301c60104000802f02861ccc003800f002a13944be816f1312116c318844302a635ec5c384671936304402b80af0d2a11dc365800d1ad201cc0288a53139e0e2c260850f15fa261c00e822710be07e426b87b10f5e012a00ec0030a82040a00ac0e30daa018c4be816f1312116c318844304720034155819f11620e3c03c89b30fd60742007c0030d76261a003c003000e003409e8981130e02842e14007805e000c0a1806300820054003855315fa00342338c9b1822015c057869508ee1b2c6b481750736294c4e7801d1312) (ReplayFast.packedGroup 3 0x1f2c57e802900d21ffc01c8051004a019403980631af62f9c04180030171002e002800716261e6c5cc805700023044037804714a601443e5800d1ad2019c31c8d7b001600140338d7b0c72001c589879b1732015c0008c1100de014411c80ad001a35a41c88987007a009403988ab004e01f40078001182200140038b130f3601cc03e8391047200f44558987056e019c4c48b9900ae011c056805903621de400e82d902e6136c024804d03a22684167400f80c6073c3458037009e017400785650011002e4c18c9b00c2119c0298afd0d1600a4039806300d201743ff8039130e02e4012800399d2002414c8a508003)) (q (ReplayFast.packedGroup 2 0x1940398d7b17ce009c03e800f08ce016417281cf010600dc004400f80023044002800716261e6c039807d1732015c023801d0002000c01e8239072222ac22082b7001600d2001c983000601644c34003930e00346b4898308ce00145cc8057000e2c4c3cd8047000230445298c9b00a601bc0058b8714e6) (ReplayFast.packedGroup 1 0x262c0068d69000a2e6402b80ad000e2c4c3cd800100a23044037800b170e000c1c88987004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000420000480000008800000000000080000000840000004200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000420000480000008800000000000080000000840000004200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000420000480000008800000000000080000000840000004200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 58, 86, 91, 123, 175, 179, 207, 210, 229, 234, 250] 0x4000420000480000008800000000000080000000840000004200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
