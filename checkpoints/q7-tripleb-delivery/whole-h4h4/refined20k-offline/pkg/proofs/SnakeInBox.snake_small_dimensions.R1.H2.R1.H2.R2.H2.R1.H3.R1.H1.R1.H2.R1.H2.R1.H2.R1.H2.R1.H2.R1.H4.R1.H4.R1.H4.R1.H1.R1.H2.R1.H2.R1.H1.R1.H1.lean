import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0xc21742d81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd5da4346)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61b43584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6d66234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeedd63aa)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646a859)) (.fork (leaf 0xea19431845) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de39c578a7)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe2dbe37a)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc758723e)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f82e)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021fc3d86f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdcdb224a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b43582d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbfd782ee)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12d8aa)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19623c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe7dc8250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d239c64869)) (.fork (leaf 0x1021c428831) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca13422843) (leaf 0xced96242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1035ff260)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xba1542681d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x720d412815) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd9dac248)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61ec35863) (leaf 0x125643484))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbbd702de)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023fc60881)) (.fork (leaf 0x13625c49883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12c828)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be35c678c7)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1288a0)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10716f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1be17c2b81f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da3345688d)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac678af)) (.fork (leaf 0x2022043e879) (leaf 0x145683286))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc357f2fc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x610a212422843084)) (.fork (leaf 0x16e27c4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d21e434865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xeb5cf252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d638c5586b)) (.fork (leaf 0xea1942a835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd259d338)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x105e04406)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c698c3)) (.fork (leaf 0xba16c2681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd7da8248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x110a1f)) (.fork (leaf 0x1a228448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf0dda256)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xda1a432825) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac578ab)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x18624c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x120810)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023c440871)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12689c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43584d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x6704e)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf8dea25a)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21a432829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe95cb252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21d42a835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd0d9a244)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x131832)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1742681d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10317b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb024a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13b846))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbdd742e6)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x85)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf4de2258)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ca19422825) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac668cb)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13623445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe6dc6250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c437851) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x121892)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba1540e815)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1025fd260)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646a899)) (.fork (leaf 0xd619431843) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17e2dc4f897)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x2022043c841) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12781e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11f80e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xfbdf03de)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61b435863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb4d62234)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe214426849) (leaf 0xed5d3254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd45a1246)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10760740c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xba16c2a81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e434839) (leaf 0x141852))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124818)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61bc35863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb7d68236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16224447889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12b8a6)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xca18c22825) (leaf 0x114621440))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1622bc568ab)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe35bf37c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc7d8830e)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xbe16c2b81f) (leaf 0x134838))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdd5b324a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x5b036)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf7de825a)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x102139) (leaf 0x1de3ac738e3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x129822)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x103e00260)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1742a81d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xda19426845)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac5686d)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12589a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x126645274))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbcd722e2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x20238460881)) (.fork (leaf 0x1a625c49883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf3de0258)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ca1d432845) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c668cb)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1922a444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe65c5250)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0x10a16f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1308b0)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021842f851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be33c4f88f)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2022043c871) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe05b9370)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1da1b43284d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc4581300)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11a804)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12a8a4)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae12423843) (leaf 0x123816)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x154878))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x106e06262)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xc21742a81d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12e25449883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf1ddc256)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ca1d434865) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe45c1380)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10116f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc9d8c240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xffdf825e)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1be17c2b84f) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f44087d)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2022043f871) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d639c718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12e82c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21a432849) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19a2b44680d) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xea5cd252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1d432835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd1d9c244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf616c1d81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x105603262)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xc217c2b84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10817b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11d88a)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x87)) (.fork (leaf 0x1aa2644a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf5de4258)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13623c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe75c7250)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021c434851) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xcdd94242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x102dfe260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235464859)) (.fork (leaf 0xda19431845) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c4f89b)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x20220438841) (leaf 0x144858))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xe21bc3582f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc658523e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfcdf225c)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61b43584b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc214426811) (leaf 0xee5d5254)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd55a3246)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16629c51883) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x108e0a264)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0xba16c2a84d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021e43a869) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11b806)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x14224447889) (leaf 0x149862))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12b826)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b23544c859)) (.fork (leaf 0xea19431825) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c5b8a7)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc758730c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe17c2d857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb215c2a853)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b435865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc05792f0)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5602c)) (.fork (leaf 0x13e2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf75e725a)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15626c45883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe7dc838e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c54869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcf597242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xee15c1b817)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xba15426845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12581a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbc5712e0)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c470881)) (.fork (leaf 0x16625c49883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12c8a8)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ca1b432825) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de39c678c7)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe5dc4250)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x108a0f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcb58f240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x130830)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x10aa13) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x17e2bc4f88f)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2022043e871) (leaf 0x145683504))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe05b924c)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1942682d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xfb5ef25c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d21a432849) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb355f2bc)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12a824)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f899) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x106605262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1742d81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca29451825) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd85a9248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a22c448889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf15db256)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xea1a432845) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18628c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe45c124e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x120890)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xff5f73ec)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xbe15c2781f) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e440879)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac738af)) (.fork (leaf 0x2022043f879) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdedb624c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e88c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf95eb25a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb155b2b4)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19a2344580d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe9dcc252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1d432855) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd159b244)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1318b2)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xc217c2d857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668ad)) (.fork (leaf 0x104a07) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdbdb035e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11d80a)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf55e3258)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be36c678cb)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe6dc638a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a473869)) (.fork (leaf 0x1021c437831) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x10f19b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1025fd3f8)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23646a859)) (.fork (leaf 0xd619431823) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee35c5b897)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x20220438861) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12789e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3584f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11f88e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11620c05803)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1d61b435863) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb5563234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeddd4254)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd4da2246)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1328b4)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1742d84d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x124898)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16228448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf05d9256)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1101d9)) (.fork (leaf 0xea1b434865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac568ab)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc024e)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc8589310)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be35c63857)) (.fork (leaf 0xbe16c2781f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22c454889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021fc3783f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13c848))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf85e925a)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3cc738e3)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19a2444688b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1298a2)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21d432835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x122894)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x103e003fe)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x102a03) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61ec3584b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbd5732e4)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5)) (.fork (leaf 0x16626c49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf45e1258)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ca1d432825) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c668cb)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x11e23445883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe65c5388)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c43786d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121812)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x101dfc260)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23646b899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de33c5788f)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c678af)) (.fork (leaf 0x2022043c861) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe0dba24c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc4d82302)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xfbdf025c)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb4561234)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x148860))) (.fork (.fork (leaf 0xc214426849) (leaf 0xecdd2254)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x123896)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xea1941a825)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x107607262)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xc21742681d) (leaf 0x133836))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd95ab248)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61ac3184b) (leaf 0x125643274))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xba56d236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023fc70881)) (.fork (leaf 0x16625449883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf25dd256)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6985b)) (.fork (leaf 0xd219422825) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba354668c5)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15224444809) (leaf 0x14585a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x128820)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10416f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xca58d240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023fc4087f)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043f861) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdf5b736c)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21b43284d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc357f23c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12e8ac)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21a432829) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xb255d2b8)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e2444788b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeadce252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x140850))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd1d9c336)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x14227c1081f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x105e04262)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xc217c2b81f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdc5b1360)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b43584d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbf57723a)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14b866))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12d82a)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13783e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15623c45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe75c738c)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23a473869)) (.fork (leaf 0x1021c434831) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xce595242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be2844f88f) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x102dfe3fa)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23646a899)) (.fork (leaf 0xda19431825) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2dc578a7)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x20220430841) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe24e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc6d8623e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfcdf23e2)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e27c4780f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee5d53a8)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10a177) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd5da4246)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10960b264)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29543e243d98c9e194c18443d5934a1adc4bb86ce87772034148435986b226a21dcc6b713590ede1658506876b0aec14543b3934a25e436743b185621acc30286008747257c4a2439d8c360a421cdc6190cf50e4e15886050c6e18021c2c1f705150e0e1e783cb052d0e06004893312de26321bfc9ad12a625a41bd437d8f92294c3e6437b929226b21bcc8b3116a0a421bbc9ad0d66292c14888b312950dc63ec87d3053d0d9630c88b50c010d8e3428a410cfd0d860918125052d0d7e3f987f705210d763e589a8869f385c71342e585ca321a1a6c2e519090d2e1728c8286930b94640434785ca31fa088c11117390d160888b9a868704445cc434182222e5a19fc11117290b3e1678b8e867b0b3c5c6433b859e2e2a19cc2cf17110cde1678b8685a30b445b8432785a22dba192c2d116d90c8e1688b6a86430b445b4431f85fa2c3a18ec2fd16190c6e17e8b0a86330bf4584431782e62bb2175c2eb15b90c561758ada85db0bb4567430185da2b3216bcabf06020b5c558431386022ab2051c99b014501664cd80588623216c52d885e861f268404e830d88560452185c80510fe2162184c685146e1a0a183c5cf0e050c161c8828e8607131c17fc6130d050bee08c89a085df326464d82e78ebe0bec4d442e598f6000463e42df8dba1b7c37086e3053e1fac3f689b885ab1874368402b93420454015811a85a722dc45c8290814316c405089a485a32d941588b66859f2e0c30f8b8483232dcc4fa8b7482eb2e7c5d081910c66268a088cb91058a2e4a085cb3902162cea005c00b16962ce459d817500160b8417e8b4b02222bfc5878b2100162d345948b3282eb2c4c4f58b1482232cec59c8af513c22bda005c30302220bf458882e116060bbc57982eb15c605d416882d305aa0b7c167800b1c4a388c539400b80162a02167c2cf151d0b7e1728a9885ab0b7c55342d385aa2ada168c2d1158d05d61738ad482230bf4170817305d60bb45928b2716262c545878aff16022bd457b8aef15ba2b3c08882d705a62abc5588aab153e05d454e4111957e2ae455d811105fd0c0e5948b3686030c0454d82a715390c061698a9e85ff17844d042fd960a0adc58342e182e60bbc578417385fa0bfc17082d705a62b045618abb155e2ac45558a9f02e62a7217fc2ed15a10bf61758ade85df0bbc17682e715a50bbe1758ae085db2b240018aca85d72b5c1578ad885cf0b441708ac485a30b541688ab485ab0b7c16a8aa485bf0b9416f8a9685cb0b941738e231c4229c2173c00b14fd0b961678a8c85c30b4416b8ab285a30b541688aa285ab0b7c16a8a9485bf0b7c1708e211c3e29ba170c00b14f90b7e1678a8a85af0b441698aa085a30b541688a9285ab0b5416b8e1f1c3a29b216bc00b14f50b561678a8885a70b4454882d305aa386c70c8a6885ab002c53b42d3859e2a12168c2d105a6387470d8a6a85a7002c53c42d1950e0b3e4cd8a828017265c53a4009801228bc00542cd801228b400542cb801228ac00542c9801228a400542c7801228940054007801228440054005800a272400342c5800a271c00342b7800a27140034003800a270c00340018002270400142b1800226fc00142af800226f400142a7800226ec001429f933a26644da42979336265c4d94291933226744d8428f932e266c4d7427f801626440044275930e002a139c985001509c6449800a84db1dc400342678ede001a12ac767000d093e3b28006849b1d8c003423b8e76000a119c739000508c631480068453189c00342198c46001a10bc621000d08562ff8002842717f400142118b8a001a107c5c1000d08362df8006841716f400341e18b72001a0efc5b7000d07462da8006839b16cc00341cb8b2e000a0e0c595000506be2c98002835b164400141ab8b16001a0d4c589000d069e2c38006834b1614003419d8b06001a0bfc563000505f62b0800282f7157c00141798aba000a0bbc55b000505d62ac800282e7155c0014171800e1554002416f800e154c002416d800e153c002416b800e153400241638006152c000414b8006152400041498006151c00041478006151400041458006150c0004143800615040004141801214fc005413f801214c40054137801214bc005412f8a4a0022096c52100110486282800882271404004410f89be0022086c4db001103ee26b800881f30c3c00240f7861a0012079c30b000903c6184800481d70c1c00240e7860a0012072c30300090386180800481b70bfc00240d985fa001205ac2d5000102ce169800081630b4400040af859a0022056c2cb001102ae164800881530b1c00440a782fa001204bc17b000902360bc800480f705dc002407582ea0012039c173000901c60b7800480df05b4002406d82d60012035c147000101a60a2800080cf04fc0004065816a0012031c0b300090186058800480bf02bc002405d815a0012026c0ab0009011605480048083029c002403d80de001201dc06b000900e60338004806b0194002403380c20012015c05f000900a602e8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x6e60dc89a28c030ac4300423d847a269211cc239134908fe11f89a486a70d4c4d4462b8cc2268a314c7b1134d189e3d989a68c4b0b344c546238f6e269a1adc35b13510d461a889a88c4325244d6460d80122632305c9431359181e4a589ac8bdf251c4d645ed928a26b208bc1171341045608a89a08bd30abc2cd456d8bde2682192c5e913410c6e2f689a0807f00fc4d3856d13450bb6192831b16b22d6c5a88b4f1652267c09589a116722cfc59682ed0b872c4c2e88b1486370c6c59c85c3133e2ca459682ed1626030458a45ff83ee17f615a828c836706cc4d145f386560cc414740d5935a25dc35b854c81a30354068828e8be3216452b885e8bd72684161804f022917965e9869117a9178621d828e8a53002428785288237046c4d04565854e1dec2bd856485ff1a2417f45df907220fc4dc45dd9256175e47e8a5911e916562ca8abc86370c6c5a1443f887e37aa2e2c43f1bd1170e18d8b448b13162457445638ac62be22e0c7b5134d16fe11089f7044916f66e7892d1ba116ee0ae80a7044516e661286e5184d16de69e88331a7d16d63ca832d10b516ce34f81ef053e001414b45b198c20ae462f45ad986630d46128c271832283460845a199de1f6c67845998d9e26922cbc95912a626e220cc9310a7623d21e6c18f05260a221bac5690f650b0631b863d05210ae615c82c1134a1ccc4d0435785320a0a18ec61d0cf50c5e0c7828285fb181c30589a3054200c40d942e186ae26a2168c64b0c9a0a42167c2a70ac906463238641052105ce20c89a4823f1ff43fc82908223268417d89df023d042e1e683c9136d0426677837519e1037642e8a5d10b1002e0c8859702220b3c1758b8105a20c7418b800b02e60b8417e8b61169e2d8c5898b2902122c4c5a78ae501ba267a084caed1602042c58a8b1316a22d3c57a8af7021217744d0410b961e2bf45868b231666042c5a34317862e2c745948b30863b2ca418e8b331692002c5b1459782ea2eaa0c8cbbf177a165c5d68191175d165e1758b7d067a0d14193c17517510bae193859706362d24175831d1669165e5af831b16862ce459d8b5d16a227bc5a7431b85d62ca459842ed85ae2c62175c2d7062e2c7a16bc31b0b2e166417582ed0b2a0b5a2ccc58915d5165e2b18afa8b2b16544d08abb0afe2ae22cacab900ae2aea003cc6d000e31ba2c9cca7000a32a22c8ccb50f2a32da2c7c58f134235b42188d6a8b1f35ac2168d6c8b1b371c28e8dc8887f10fc4d6458b9c0e0b34704431f9c1e0024708431d862e2c8c18f856305c22bfa18bc31d0b16162418b458b8ac62bf22c4cae5133e022c5734237846e26922c3c3bb05221e1c42c4585934a187438f86d68b0726b420385818776250a2b1caf5013e2bda1eac9a50c3a1c7c1ea4561810201da2afc9ad1292252c40684068abb0adc14b455b935a257435689488ab30be419582d88aaf184c340446b9b5a11ac6d745558fb6269a107c9a5134216942f5820f0da9154e4d48931073615543ac85528aab14ec3e2455387360a420d5c67f042e06ac14f455183e226da10bc67b042e19fa2a7c095052d15364d6894314be2522182c38f0609090612089a48a9723dc52488fe8a9326842e787250bd1151e4d689751156250a2a2c3bd01c20f0a2a1c95b1136252a2a0c9db044514fe1228159044914f610181a10a260ad414041fb89d2092411041f983f601da0a7c24503f2053c112453b8f121e3c1484539894e10e422e45378186031c14744a1894212ac4db453593520d5c1ad89d3085a2682299c7e90fde0a7a0e8c9a10bda07442f4453185060a3450787028a5f20744d5452d846e08f4038852b848e0a5a293c08901f9149649b867a8a4736b446c8dae8a4320f4421829e843f087c4eb82228a3b244c4d3450990f622144dc405780ae16044d44507901e174c42c450580de0a5a1ddc80f077500be017899e8a071df414844e1901a1382280cded09f637ba276c619052113863be885a887f37946f3843f12c226aa26fc6ef137113761b887b689b722bc456829086ab0d544d444b7911212da26ccbd917dd135e612824b184d134e315839a89a31d04411411d823a2682264c8251355131e3ae893707b913064d2872b0b521aec20744bf9196294c46744b987d61ed225bc73513190c0e2628302896b375c1648dd88967282c14144af93420ad408f43d19a7a0f4469f44ad9b5a36bc47088e3053d12a608f89a0814302844d243e78f321f4208cc9a113ba0462050c61d07cd027e04f80a1134112966898d26893f35dc1638d78892724c4480447b9be211ea240c6d9134908ee3ac823b11990b2e1658dfa88f70b2c6fc444b889626aa216c891085a26a222cc62b0c320ec222bc96f12d226e222ac28514120a02229c96f0e522632228c8c914ce2332207c40f13491136357860088970eac50b83ac889324c447c44478c5a1c5c345868288831a2c34789b8887f37942798de6886b20dc4dc42cb9bea0b2c6fb44278c3a231a20cc72b081d104e35f86bd052110461bc8942881f25dc30e86ce88171e0442e43f790160fda204c9a70fae245c3da44078d761ae41484403915623fa1ffc63112010fde404829087db221c42e43eb8faa1f5c4dc43e7934a25dc49b86cf0d761ae41bc82910eb2231a1f2c461142e118a1eec9a90f8e)) (q (ReplayFast.packedGroup 6 0xeba373c1a103460c1209ec3710dd61b9a09dc13d027626da120c9370639059e4d2824502ce0902321c6430c7e0a420c5c18b051d1f6e04f809d06491f3e21280bf07f91f36159828c8357147c327824d03551f2e31c863505211e261b1868f0d16115a293c569059d0e460188526818b0e4406287888f93191449888f48f8f0a7c1b887550ca51f1644e889f05211eee3a186648dc31694370848114861a123dcc4fb0c151ede14a80cb03ee0a322d1c8d511ae0a7a2acc5a30ab109064d2823f13c60902279c4f30bd9178621c85e08a4f267c15085268f6b25dc4d247b3806203240c2802c8f63056c0dc47af8e4226923d6c2e305b11eae0ea81d907051e9e0b48632836306c44fd81b28f4707540ec82968f3f02241d3478f85660a640c1828c8f13026c03e81f88ee7268c150815303651dc64d6895b114217b220bc41710ee26aa3b7c333066a0a3a3b6c99f007e1d9c43580fd011226aa3b5c8a711520a42373c3eb0dce0dc23b4c79310b11d9e43989a68e9f1d3c4d347659a8e35241e88d311a2a347a39ec26104351bbe4cf810513b203fa36cc99f026a1b5e04281008dab36446d0434b9b0e358c1a546d39a823542368cd1b1a651b3e68d8d2c8d9b33d468545b39992337a2c8ccc919c90d1e1a385908b6330ac61f4595985631122c9c517182916365ff8c14867f2ffc60d433b867e2fba0bac17517950c665d98bca85df2ecc5e24007800e1bbc6974007800e1b6468e4007800e1b5c6864007800e16c467b4007800e164c670400785de0c6419d800719210bbe1778cca8633163418c86d518ad16362c586d31881162e28d86d11859146e28b86cf182d145e28b86cd1801145e19f859517e1133e00089a90eb21f3c3cc873c867f0cdc19f8bda866f05d419b8bc682eb0c840ba8bb480ef0abc061807f040a01da25ac69703ce16ca226c63f113e0ac430c8609089910ce4c48846814b10cc052405b8866016a189c51b099d099628b826483eb145c0fa42d785ae2cfc189858d16ad0c8616b83210b162d0221fc4b5087d1bce379843e8ec736a46dd47619b5636e23afcda91b711d4e6c68d9a8e9b356c2b1474b9a7635323a3cd391a991d1669d8d4a8e7734e46a547399a2634a239bcceb1a011cce6768d008e5f33b4681472986923352172cc4b05c91c4e6118c368e23308461b470f984630e2383cbf718150d165fc8c0c8017002c5f3433d80162f9216bc33d05ae2c6a19ecb17165d0c7e6ff831e864f37fc70142eb85d62f3a18ac2eb1799002e175800b17a10bb618a8bb685d71c1c1938345067a0bb41758b7e8e0f0c545dd46f5862a2ee218fce01063d0b2e6f982ca887f378c21f45c59bc2171225acdc509691bce6e184b48b1337042c4458f9b7e16222b1cd690ac50d366b3834c893f359424f858f1ae1127e24f8d7c8ddf346436ccd090daf33cc2d8ccdd0b270bbc6634349992e0d221a1cc9506850d0664983408b23323c19d42ef800e16442c98c8d05de32722c9c593195516462c88cb885cb3174172433998b60ce2191cc5906450d1e62a8318800f1b541a3800718a616c46314007800e31c236acc3d0da730a4368cc130d9f2ff4366cbed0b2b2f5c19fcbc3066f05d45d8432196aa0c4a0bac58d02ea0cfc19b8b7716a60c820bac1751745163659e858b962e2caa180caab06010d3e5548300863f0d3c18f858b1c190c7e18f8e14869f0d3c2c6858b1c15163618f8e12896b12d46ea858d1b9912d625a8ddc8b1316246e9858d1b95162625a8dda8ac7158c2c78d748ac7127c6c0434d869a163c6b9434d893e35fa1a5c34b0b1e35ba1a5c49f1af50d261a4834b05de32921a5c59319650d262c88cc086870d0c1a482ef19450d262c98cb08687164465f434186820d0c1778ca08687164c65743418b2232f219dc33b06820bbc64f43418b2632b219dc59119750b96172833b0b6231aa19dc00718f10ce61a683390b6231a219cc00718ed0c8e1a583230b62319a191c00718e90c661a483190b62319218cc00718e50c5618a834305da2dec19d431582ea2e9a189c31306820ce41918b78862705d45d243018632158c2c4831506020c4c2ca46c1807e267a218c8a90c121acc300442d885a10c44d0452d8a5a26920a6c2b1032e05a40a646af8526057c111459d80021e1c3ac873c8b37063c1ab4559855e16742cd45578d12155a2a0c0010ab11496027805100ae14944d4453f848a05642a0853e83f30abc0fc45438a8626b2352c2af00fe0e2c03b44b7801212da263c4c71351114e00484528d470a541c2469d935a2574453894486cb0ac41b24561819e0abc04c838b03fe158234cc3c713be0f0234ac85b147a218a08cc1190239116645a8458816f0adc05b46938dae2692342c6d5134919a636889a48cc7198c4d143a7874e26aa332c0010e79147e3e289a8859b0b3428f41018202267a330c81f13550e0644283808147027c05142d980020b6232fc8211355197616388968cb71eec4d346558f72269a1bec37d1351194e3e789a88c9f1f244d44633856205321d2c3a513550ea61d489aa87570eac4d543af875e26aa21bc2c7086d0eb61d689aa89c70abc03b4105820a267a07ec0fd133d03fe07f899e8207040c4cf402d854e00b2164c2c909c506ee0dd89a2836b06d44d141b18362268a0dbc1b71345) (q (ReplayFast.packedGroup 6 0x276208bc11513ca045a4fac76710d60eaa4f8c2e70d3127be1e18a19078114160dc80390a0927664d583af13b20ea242bc75b10ad234616389b891971d9c42d485f91a22904465411980960462045c08b133d14d642f83110a69000e00183db052d13464d5886b09a127b604f809d07a927ae0ab821c93cf000c14f48a78eb619922c3c30b10fe1e342c3477d914e1df24f0c15313bf0a8410e477d8efa1eea4eec92b13a9275e3c98791082527563c088d8939f244448047b58ece21ac1d3414d80ce05343da49cd85721a4a426c9a905c20d6c29a89d30be2173c4d045d18b9e21344cf45458baa0eea015c9c70056151414b40c1818217444d049c992ee182a4e3c9a10246024c08d49c581fa017407f49c38a26032c46649c1870e032c21083fc83cf2f4c5ea81e703de0a5a4dfc42b013a0ef24dec1b300e606d24ddc9ad12ee157a4dac21d00ea08824d9c57d063526c60938129136d260e39287e2927b1e2c39446a581361a9246ac18d036520be4d6897708210c8616b832111e62ce231cc5cb0c7215e4293474d935224dc1cd88d507b90e964d5874d074920964d58089130613c43a6ca23074d1ca644385cf10b11bd6412874c869724f4412834a893f209424f458b905e1bd21a3c823068d0d064118340860320bc180858b18890d0e41183428e0f208c3944315905e0c52176c82f05d905d6180882f02e90bae41782ea8b2720bc18085928a3720bc180851a800f0c04411882f000d0cee417830106750cde4178301066d0c86417830106410b5e417830105ad145e41783010a2e306a379c00b0e0d0d1600583448b7b16f4379443f8b7a10fa2c4c5bd0b11163e2de858e8ea724f43a9434d904a0d322b1c8251aba158a4d7c93d1b111d3e49e8d8a85e31d3c17889aa820b267c09280370209267615a86a2933717244078858807306cc01c81b8933306540cc828e932f0a244f6828a8a5f26ac148898b0e8214ba4cac1a103460a3a20cc6490831264e26b8c3293231e2c4d442fb934210ac08d82fb01320144147498f93460a640c781b2931b1c9432287028207040c4e58100907f1d6441f465f8cc2293c32f498b9002200c14849898706112a4c3c9a90afa24dc28f4985984a098461349839356022427883a492f326944bb861d0d2525c615a80bd050d25ae180882f066e179426c49679142181a4b2c299031e0a2a4b1c2a101f925863c6895390fe2192123c86b10b50896041824704492146278885092971ab435889a5040e2526159828a928f338c6618ccc92730b2c2e2847b1271250e16888f4902f244440b4941885a221c1a8492f921223fa19ec089133d002e417833d12822f0449f892f0015250618a800a927f07745d6493d9b0622c46c2482f96e605845ba43018602267a411c823105e26aa412c99f104a269a49cce05063d24be17682ea906702f415d8832925b26b44bb88ab06f5248e4d488870c29246e2e685770a4d24664cf80c7053200c407e4917934600c425387b182be06ca023c047005e00b22d2c40d082a26da1cec1d50f61083e4d089a50b4a083c2cc8579073924563b384050d29244e45186eb052d243e4bb88ab1299241e148819111f524162168883078d23ee2e68577059d23ce5a8812b169d095612a88ce87fb10141fe40cd819a032c42d48ef8b92173414843938522136c30d839291db014447248e991422532472c031005909b64d488ab125225dc3aa88d104da194a30ac9a9126215f40c881aa8463269445589771252185411888ce91b324441ff48d7935224c42be851e91ab1d6414846898d12184c33e4079811e01e212ac255118d233614c818f0509232604b82968c231a2430883088dbf26944bb86de903f207c32d48c586d60a5a24ec49d136d0a061598280846308c434948c38d120a7a460cdb71b3e368a39fc73f0cc921460448850876f13941db434f89d60b3216bcb2905ad0c061a7803f0601202e1b8880a917b333467148af9346060c44b48a9820200d407e48a3935602141e7844a83bb2f4c0ee8bd4913f34f41f08d3e912f268c14b87a3112b00dc3ee48938c26233c11486829123364c6d1488d9342027408a4821863a1874410487997a61a7c5ea4877983221ce5fd8c0290af0b9c1e3485182be0872426c1251341180e1608602909722dc41f4849984a1bc461345219a7a148469f41cd83c2073432f420b8422082c32f484782be118a420c91111ed0836264820d0a5d20fe3a08664907b0cbc194828e9077080c102828e907307f40ff828e906f26a43278a5106b920ce14c8183050920c65e9869717a920be64482f1191520966af84171ac1208e644874f1915180e30186009043069434146e3935210b4212837d0ae6268236ec6dd0dc5207e51886548fd715f44d046df934a1b7c3f5413996a22d3c09a8139052d207630082908dc71b8c4dc481b9a6a351a03cc07909c50a060cd82809033014c3d94817858223da40ac2b5134120464888631125623e2405c5c1149e188a404c57d098d1ff62b482908acf159c16742198462086434947f98c6219241ab89a28b5f269430e85af12fe16623fbc2b502291b8637089a48fdf1c243e587028fdb0a4432182ce8fd7185434947e9920623fa3f1c7090fc318b438147df933e00dc09c80fe8fbb268c0da89f303751bae4d582e90796) (ReplayFast.packedGroup 6 0x1f240a5816308322b7c119829315c62b644d24ae3856a2b860fb899695bf203445b859c95bb055422e43a780ae01441ae4061874e01841d743238e9e0c8a1a3c74f068d0ce63a7833885cb1d3c1724adb9236265a56cc97714e1285641e8a1487cf22dc2a583e695af032c53b43e78afa221c40688b712620f9c4d34ad59496181a1f3c59d0eb20f9a569c149117228ea568c6450e4a19fa567c389159b0bd416c4acb926206444804ac9915624a447f4ac787860f0421682e70ca501be037806d03712b164d4888703552b0e4d0809d03192b064cf80370ddd28ee4988a3a8fff0e343ff89aa809b0f1c02683bc957f0a4c3e64abd87760ac441f4abb93520df42ba87c6874726b43fd83a29573057c14988390102087255bc9ad100a182a452c163029215f453a4609914a182255ac5b71a5521ce61985ad0b7221ca559c9a100aa0442558c4f104392abe27a895d0439085e2be8725042d2ab626b8c2e946321ac3bb88628db71cac30e86da8bef36b46d788e30bed23166778cf102122312331c9fd0d7a27e2315c663146218aa555c86b134d2aa60a281430baa161a553c005053d2a9635889829547269415a823d00e208da550c245044529ae2bb8a6a953f0ad411b4a9d8492090c4db409181220882441c79311052a6e3c0886b0d292486481892112012a6635986b505211c5e38287170e052a5e677853319e12a564d080bd133d2a4e30d860095231e041234a8f8a3a274c47b4a8d8d5a243a441c5cd11052a2e4d68a6f0c152a2627a86208e2726b445087128e9f31441528c4e85d71d3c1758a0517910bae1758be0940b2f4c5ea8a051781279e6838d05071a1ffc4d545f79b5a279c6d745f58526035c0c785fe81e726a417b83c701e60d6210ac5f50bee0a7a0e5c1cb042a0a42543c4f50c412a1604482a1043a2a0e503821a8edb269c311876d0cb5232e20288ca950322ac48d47af85720a3422a81f70f5d293e4d6889b0ea5038606c80e10759172e3c088991256242448040bb832602ea2e3c5c70b960a42043c1db03ae26da02ec2970722021c020c05d149e010405b4a4791fe291c47a4a7f8a26066c1464a7d975e0c644d18bdd17be07745e082ee94f7032c14c84b389660a12442c72d110a25ee4bd860c91d325dc356895d11d129e614988390505047e3a0811f0cc929de06083bb10b129d60c8867a94e715f453547cd83ee1f3241acd431a8a16dc69586ce87ff24c41ff457f852a14dc1414435906a10d202bc57f00ae2682538c61d1256231a537c38d0ff626aa536c29501960a0a535c72b06391c4e3fd871291072014441885894d3309412e8c2693b726ac1d689db075d13be27782cc8f231e443c98406941b24ac1ff49e9850627a4144471392b61d4a387c7130e1e30946138c1d182228346074a4d871a0e1c2f8494990d61fec43248238f2623da269c93709a51d4e4d685ed149a181a2e1c19b1291158e4d08b390b860b5a1a0c5630ea50c8e1918340862b0c545f0474f85d62f8a24fc74f1b310d2624f8d411aa90d0e1a188230692335a4d7c34319a5259e1a18cd0893f127c4d7434d9ab20d32152c2a5133d1f1e3e389a892c7051c0a187931479236649588ab11b1246e4d68201139123b614a8839050d20fe2f9828f0bc228723cfc513052a032c0cd87cc829b26ac278879e80d301a40a6462f8c5e246a1cec39d134515ae4b389ac817702ec4764569933e15a42b5896313451dd63ba883e90971dfc42546e388421b8a3fcc6450ff125164d6895b113625120fcc38b0d6e07e404d89a483f31adc4d2808103f10e4e0b18392830b013c0c2477d901a1df2509c5691425279e23a89e68a8310e41c482e30a81197e32f89aa8633162c18c46d78dae267a530c7930f220a4252fc9750c0d29764af85ee94b71ac42f64a579aae0d320ccc19914ab014c0164a539142256c30346098c121802528c8ab13591d5e12a829e8c2b26a446b87570c290e4e0a481450d520e4a067c0cf01a60a3a060c0c1133d27464d0811b13a2047237ac6f50ea5274e3c089a6830b02ec0c288e486df0dbc1b989b689530cdc19d84d903ba2f02110c9a10236274c2544041808201141104a2b9a8626bc6a9849e8b6b28ac2da4a4f80c20194110405d80ba018c11048c38d1a230a524c7210e05291600f80170722025405b4a43803e007409c899e94431e2c443885886e733bc1b98cf086df33c4677836f0da726a42d089a68aab33bc5108cf086e715541b989a886971b4c1a545038f06140a520c5231b46363c6c9464f9352221c2be864e947f26844438324831b268415a811a831306240c6828e8207040c4cf4a3d925628ee0c888f4947303cc14b4a37843a017c1114a33934a303c2dc8a2f983230ba190c99f16520c82516c887134128ae43589a68a5700dc0ec81bc8723091429540c9933e10144cf80c9072128a62e78a24893b128c24e45ad986a16b46078c18840f081c3054a25900a220c2f84a1993520b8450c8354943b0be41c487ac9437269415a824909ee027411e4a1781a600b2123c7fb048d285614785370059284e31785649423033c50741ed93460a640da41e983d207b44db4a0f8132138a504c0b901760a3a4f3c473052e23844f349ff8e9e365a4fec4e110b61e0c20949fb88e60a5a4fcc5d50ba60a424f2c9ab05d2)))) (q (q (ReplayFast.packedGroup 6 0x22ac4bb8adb0a9a071435c86bb02be06e44d3851d0f0a23fa109cdad1b5e025c470847303e6084c14b422d99f22cc468f422b845608b41de40fb81f604340dc436b99de0dac6784543935a25dc45589a30526181c20184890a8613d428e815f0d5e06e422d8a37007202344fd4a8197a62f540f38213856e084a2a7cc05181e28cc60c8b1887870f1c1e182f70a9d2886621832293d300740108a6903ce30bc49cc4d9180a3062453c09d15451e464d688ab12ee1e442a645eb813a17aa119c78b0465016602b8058912726b427d822d0c0e13d44af86ae849307dc27382490d5d1fd617c82d88eaf226449746fb91261d5a366c47308ea0a5a308c71f0c211afe04989d08af3171c1488579059d122e455848a891b22b43ba448b8c761a5a244c95f1519121e04e811688ef02f414a85fe88c30d8411043bf90d61e0443241538b661b3208fc741114d03de06580bd018228844d040e5890e11dc4d688ab1272268c4f48201133e24e44d189ad1156122452d82a101aa26942438477091a24ac35f86bd023e26b449c84890d7a1afc45580d5134a296c4cf89a30542121c23b848b091a24ac4d38785164e118448b87f502be2bbc303803903722c8427d8097052e03dc07280f90c8a24044868903077e173c4a4842d110e21f448289a906b2115c18284c500ae1c640a943bf9342109404e83be823f2aac530869510c6216c4d0842d0baa1bec4fc8901023e26b4243847702be2c8208fc09d162a11843fa815f15de181c01c81b909f6269c04b811f052e0b9c07c83be93d32a044d644899346121c23b848904022a7c0fb89a48913268c4cf8299091a12241ab89e90196268454d89a6953f26b44bb87f50bdd2a063fa85ec927324e44d688ab0c7624ac54089a694b726b44af8a5a950324444e7c781120124e64d6893903ee2a044d24939933e0a54246848914da27a44d08a9b134d22964b486068ea307dc48d89a489a715f4269463382ae18ca39fca9f13491a7e3a8873e8d2f1de44e746178c2e180233fc2010d6e0a4c14146098c82185c30446158b1224e20a9c1530cf5148644f82971a7a0f6c69f43258a122192001cd3d1a7e227c001852084271a5c34f829e834f26844d481a7042622920d7cc2515fa309a0d3c9a11352222c2be8325035e14ec30a41538c3e054c319419d833a069c33f47f582be1d3a30ac9a90afa222c0e886148a5f1acc35a852e805f1fd43ad884a805b00bc0164ae982aa263a55dcd3d07ae34fa51ac161037127de1b88aba93cf26a41ae8a350ca525ae2e2847a8e9f13d44ad845c895327dc57484a88e7327dc574896a8d9b279c366430195d227dc18046f393ce1ce2252c9e7094905d657481748b272ba44fb85928a372ba44fb851a800f279c4fb8ae90e9e001a19dcae913ee0cea19bcae9066d0b5e57482d689b327dc26c451793ee2ba428b450193ee1bca005c9f700162fdc60642cb8a020b2a23dc50108f52cc64f38d0e965f27dc5fa4b2d93ee2fca595c9e71a212c9e49588a1121219144804b2589ea17b214ec29d03ae06e2591c645121222843bc8492964322ac4ba86070a8613d422e40438c36231a016c043005929d6392857714e92c7e0aa8632963b059431949398a0210fc49c4b1b89ae303a568c5710d3e2b4258ccc3117f61632557cb13155d2c5e1c189aa962b24244d34b1392b602244d541ab8afa07440d54b11910e1e2c42e456f915617722b3c56f0acd16562ca8322961f22ac06a4b0d935a257452d4b0b82ae2ac2584c7ff0ff60eb2583c5ef14c62a2a4d9c9a1110e26ca582c9a70f02152a581c1d1158929764d687fb14b92c060af8ab08aab33642aa8cda8a0314046f689811bdd140628089a4868b27dc5fa83448b5b307c2d64aff935a22ac31044f3935a13d42798a670bdd2bf6130825d052d2bee0aa87a693ef2fa41008bea932726946088c1d1325118623289f708c12be61c885be95ef105c4d3467180760a5a336c66d0ce20952509ca1308252bd64ff8da495e71e1c3c68290832719142ee40cf856a033c143418b8326062a367c5b1068d01de04d838b00ed0d2e367834a95e31d541ae49e3878a278c1e34aef82be0a841124aed96a22d3c2fd85f9137123ce57489a1167623cc19b4aeb931626aa190c32115d32c4c0608b14955b301460c8aac95cf15f444587d0953f027454f4ae592ce339a423c4a7108d1e163bf878505212b8e0af8a8495bf0a3c04d83bc8c5f1e0c31747cd83361f322d7c9a50e5616ba46ac9a30062235256bc03f0ca92b4e4cf8125158128ee455823289c30c8c6178c42846724c447a8647046613844d28ad312ee160a3d2c389051d13861198a3b101e24c447a8649148e268c3e4854b15a613844d088ef08321e9411984e11342221c569893111ea191c56b899e8f4b203c4d0888710ca15f44988293070a12cc15c83f507e228fc3ed81af0f720ef417387d10f36269a270c4e1017a267a270c7c9056a24c447a8649148e0e144d1441991de28821f3c7a5077908ce4988163029622dc2a587c9148e10644d183e7046613844d347a594460efa1c2c29307091e66360865489c3268440688b7000224c456f859d0eb226943d28799056a218c270842d0182027408a83a710760a4c1454ad595aa182a56fc8b70eb22b62119c3e7134222dc4988a471346) (ReplayFast.packedGroup 6 0x6c44b402f81ca00ba463c9a3094e22164d18293110922563fd89ac82ef05dc313488b9156103a410c89b081d1fd619487f4881f26944bb861d081e25e441081df043122160af81b8910321244c281f490c3268c253815f131d1836440897d0e5a18323d8c8ff11f2191c169425585421ec210cc8cf04aa086414f47eb93460a640c7891714f115fe41c857e89ab1fac51f431f817a1352165c2cb063d1b7e049811c8ae71b7c2b944ed93421c944d487771342173c443864f0afa13b2290c9a30a42281c44a484b806207b2404c9a9111620221edc57d03a1034619980d10edd07a61ed81e88ae71b844d483710f8e15cc1be48459a860d322fdc0bd0bf5069e15981a6905326a44d08725110e2c0a413c18f14f520764d78ce68f3f27dc4d4477b8c862072339cccf0ce6330a26ac0c1145a218218ec643052215ec38f831c8173268405c84d48eb7187412a4433886621120cec19d053d1c1e5198a208bf70a640c185fa8de70b5c17743e199ce0f5e67e862883d30f841eb81e889ab026408e433f97f6300c19f84d48d5334dc6a341eb97a607ac5ea46738b2207cc46b85a119b616ca0fac1f517a50d0e0a3814314e9004e009800d15710b961728342864f0b9438342cb85960c9a32acb2b0de518e65958d248c532cac6914315862a2cba175c2eb165d0ce662483388c132f7c59644fb930213ec4d2447b8eee11ea2fac9ef158d16c653089068b3f167c4d5448b9252122a14ec29d134516be58389ac8b57144c2fa458d8b9e2a922b6c93b110915760fb879e8a9f1aa4304454385b62b3a035c77b0c7101a60358068868f20044254207840e153a0e5c17f0395016e02d8346825b136c09644ed83a20dc2200c86b12a504664d081250231085603e821c82732d445a7821502710bce17982d887a7060c55f4323941e36b2180c8db1b5d08fe38f86a70e05016611b8045047d00be0178059125619144d68975115615344eb88f484df30bc2ca42078aba2ab209fc301064500be02c89a3005e060c4d3899f053204fc15989ad12ea22ac1378a9b01e6268410383b4827f00bc4d288e1133e269c01789a3153604fc41989a0877f195452c862884df265c100854c834f0a4c570413b8c3210c2096c785023e0a4207dc4d9067d035e2c68a8109b1016e2c984d70b6100be02c89a31256269c4d688ab133e03ec06b802f1156016a06bc9a501ae21ac3c0854281f722ac4d1892b13422a6c2d7875b125626842d789a31536032c14c802f115625d409686070a1a15342d582070bba13d44af82b904de191c0e586af034e09240af84ed084203ec54e8401077e19cc2b6813b0fbe0e441b383d2877f25d445588c7104e0efa3adca7b0c92175a21bc86b0f02218a1e9c3d3086d16be4d285af0c3a1cac32385770cf5035e06b82b50b5722ac2ee86490709016e2ee864700b513b641585ab09da231a2a1c8630d2a23d44148827134219245388543134916be4d285af080e25fc3ad88ad14e106de0dc89cb036d235e67d8b308abb157461748939352221c46b47d386e2193a3b2c781114224ba3afc46513e6117a32fc86710f6218a0f4c1e9052d167e2cf88430cbd17ee15d828c8303060457d45f996a22d3c2fc85fb08ad1d263a487d30ca91b162f6895f1359043608689a08abb16e460844758d8a0d1a239cdad1b5e12b423a84730ab908560028214822f045c4d04487890e268208bc09d0586045a3a5c49f1b491b1654f85b08b8b26a40c885bb8eb2261a2b1c2e707cd150e05e899c86af14dc1ab452f81960d5a28ccce303e5145615a838489ab153c26b8c2e899b021c3ee44cb90d61e0442d447b910e23bc4a443459a7a34fc1eb83df136d0c4e1c3810b078d0c1616982c78322175a132cc47067100f601e8a3884c72f745964213860a2b7a0fac4b517a907ce67c8b30838b26b44af86b50bd9016602c89ad115608ca02cc9ad115601640c989a6821b0b0c18740599346267c4958059134e26b445585d70ea21924536835701e70304548405b935a25dc203854c80b3267c4d3813f019626b4455875113460a8449585d70c920a2c28689a9084204b461d8cdb1bbe367c6958baf05da0bac59783451b7a1e041fc83f50eae100c6c7851d121a240c0af88d5007206e408681c501562f042658cc312c61354266805b03ea084c13189a51822135c56d88930e22158c02c80f305ca29f417783910e0e2cb46048993188e0ce44b38ce70e5e099427a84e709e2181c4db836f1a2a25bc4b482c719fa12944dc8b2b0d36348c0f98d3513d21d2c6218323199a338c67c8b311a3e1d9469883410ebe16f41658327063e11ec2e2858f1b6a36944ff834d1576350a132c15f10d626b415086af044e0e8c4af86c5011214ba131c9ad11561d444bb861d0a86233a09fc12d135a22ac4d182a112562a6c5488781134203043ab840311ea1d4428e864902be00e40dc828b076a267408680ab0996269426683130ea612244bb861d04ca146427a88cf0a2a1abc22d8a370b7611cc09f8afd04c52c5643589f906210fc621683f110c52c3e435869495df00fc3134adb817a2672503cd3d1a7e14841ef83d703d108e65038238941f1b346d740d181a2283a555c4d918092a8e0fb86ae953f13642c64a8d870e0f0e1c183c293f72c3c4d648e19346060c149892b135a)) (q (ReplayFast.packedGroup 6 0x56c0ea81b6844b07dc14a822489531ce425489a28423007400b8a6f0ff62c5c4f741e1842207843344577852215dc3f646f180ae15f440a8114862b0c545e982eb05da2ebc5d68a0317a913f64d2898109f9176606085d88dd3032c47945278a06149a36cc77914fd180e0a2877a840f0b44103433b8292180a09fc33b027d1b3e0078a2e8cfb051439e46138ff625c2084c109135109fe13f86e886ab1af41aa45eb913a1eea18fc0cb063d047e3f9811e869f18fc54e4093810a024a154c2a9069d173650f89a2835f24740d74549885a1b3a197c32f103114f6378892e897f20043ba40bb866202ea208ca5f13590fe600d801703cd0f76010801d03cd0b16444892708a50a0648f87e8842717ac4d04189807e03f20a7c87d077627dc43288690b2d03be3d181b681c313d44ae8b1313c1034627c84f7010d033e4cf80cf01de1c942e78189065a26a4443857d01c2062419983f901a2267a070c1d1136615244d68795134e25244d583ef07d20fcc1fd80770ede0a544d488870b9e25244d586d901c216344d189a9110e173c4a489ab0afa1f7c49b87d307ba0b14173882b0395038604488a9029e0a5c1c180e11012278a0e5c38313c503be4cf89a103120ccc1fc80d1818a2672067c9ad0312269c19689a9066a0ccc1f783f907e60fec3ca87f7019e15f4443898705ce1d6446482b901a220ec14089a9126e15f444389870eb2232415c82b501de13ec10985c90b9a21540e58410842707443cf86130cfa08a447884be81df26a44438ac5073623bc0e840d184260ef415888ef0fb5033e0c483fb07f20cd4199883b07de0fcc4d0853d013a0344067818d01de267a464c8ed133d1fde4d4887f1012131c4d08057013a1fda42fc463119206e2139c7d707d6115c42f827312991fc64d483eb0a120df20c4c9a707f20fec3ca8ac70fe2062445589ac8313152c48889a3031224c42eb864914f6267a0c4c9a906520cbc0c48a78959f228455647f1959e26b2200c7f108012b3e322856e958f03144cf49f3935a25dc2c141b18362268a41ac9f313590d3641a834c92a7254c4d64041933e22a40204abf92621a5a413c4f105c6294a30acdb11bbe1852277c513104d12ae25584ee9577057c2788a8316012ae6358895d0c41232601c88c88c1f048c36b46038c1e180a479c29511e528ce171845e9423173c4edc88701b923e651988f8875f01fc5084061885a10842f8403d80c200f41d7499994de1fec4ed41d3851e266402981d2908318ec42047a789ea188229fc1f7052614fa0cac1f7032a055c3d34ab7885a109442e4aad9212152a3e9c9a90eee1f4a553c93715cd107e4d686ad12ee0dea08dc9a10252107c08d43558c6a0d52552c92b1156275254ec6bd06c929fe169891107fd27c6044899e8ccb27c43324a7d91520e0a53ac87d137129c63fd89ab05d225c2504c9a114120a3c027811086cf0d9c54e4a65811227841b5490587960bdc482459d933e26f42ce4a598baa174c1ef464b927a192c32683ba8b3b0d8437743df86f20a441dd859c8207021408141e987be07a21b5c5f306d5287e0c38a1e91d30eec4744a55894e2b7236fc9a102461b7a391c72307011dee30c877a94a7057c29c4a398eee25221a7c415069d28ce53288f68fcf268c2538ae885bf1f9c3f282de945f266452a48739806264c60f887280cb187c30e823680bf019402f83a88a4f0a444778526945b066c0c188171345024e1e78093024602da50fc4a70739145e28e89110371081e29d8578827f0c842c58bc904c6301428b8207027d1afe4d081230d7d06de0db89a2941f01f43fa46e98dd204f21a9c9a906a6287c1ac47bb8eb21eea4fbc9ad077617b2040c08109c5079e0f385e5134527264d686b7139127ce35b860a93d31ffc1c386948ce31f744de86708a8f26b4402854693bf26b44ba8ab692e329bc1e589d8922f0e0c4ec425584aa268a38bc64512421c5c4dc451b93460a8448b44b18a36269a1a7c4b1069d1e1e2868511136d146e3bc851d094e2b2226cc29503ee25c219fc31110c61e1c4fc413f8642162c5e4826305de136419f8bfb0a3604fc58d8594933b265423b47e78dba1f9c16f481f933e277c40f89a1057601544ce49df935a269445580d48f8726b44ad87c2903f269c40f85cf135a1fec265481f933e207c2ae89a48083091402047f582be277a3e1c76b0bd90d7e43585030d2904b61af812c8e7b0de4549470d82ba097410d4355916a180206dc35501b60d4225cc9a70ef212e2367c2e70f860d42339c0830e790e3e1c787f48c4b129439d436d87220db454e436b81760a3a0d7c70d0c4904260f9867306d604240d786ce85930da416449d7935a1ac41d149cb935a1ac443ac95f12a501061c88041052d207e4d688ab01a9189643a89570c490dd64d3878306e90b8652989ac833f01ec10d4197833e065a12fc81f134d096e12f825b052d039e4d080550586267206cc0d901ce0b82020c083008125fe6018a2f144102464d0812301210916122897e933b2684215848686030c046d64197832e0a3a4bfc15d043d25f607883908dc71f64371477591661dd24a9c5ef14ce17b249dcc2f067124be3768aa715f90f864b383e0920f1c5434948f3907229fa470c9ad0d6e25dc57f48db933e2ca447948cf82c2263a072c019002e) (q (ReplayFast.packedGroup 6 0xb9c56c41d1852e1e8c01b81ec8353074418d81a9053d121e3fd894488db23bc281885c88cb267c4d18017003600dc3388ac088c31054255444d95ae196c28e81b0886b1a4c0ef8598874f26842e7888703a10e964d6889b16190e7627a84f113561fec4a943958ae21a341b1411f915a047a17ec78105f90d9607a80ed07490bf631d88f8859b022c0448aeb0bd10a6e35b8a48850b203440783bb0582208a139c631115624ac47e423b85360b320b2c2b5090d048e15c871f050904464d681110dfe22ac4ef4111873a044402786ff01821be4380818f0b9e174c2ea89a1133e0bf425389ad06f210d403b83a704f605942ea85d3135a0de437f899f05fa0e9c13d873d06fe173c4d087010df2013c21a82b513da129c14c8111018202ec01889a90dde24dc1c0812306ca27e42a28af30eea29643ac85ed09e60194178823b12b21b34139848f0ebd059614785e102520ac40b289f90a8a1dd41c184f315ba269c17883950a0619921d3c99f0e021be437f804f0ba617542e789a1086a063c23b43658c320d941d888ce84e726a449b803106f2063c4d388e500ae0e9c3a6836304e209cc220869b03d910d64d68379134a103c41789bb12ee24dc1dd84f5135201a405d801315790bf621a84f50ba617543e2899f0b9e26841ce86ff0df21c040c789ad0bda26ec2b083bb134a0ac430c8365051e0bf4018852508ee11f450b44358ba617543e28435089a15ec4d64435934e173c4d08561133e17542e9839d009e1bfc37c8701135a10d454281f702c229941a789a90a8a27e457985ea886b26b44d28821105e24dc1dd89a905620daa1cec5cf1342267c14c800113f217542e984350002044437f86f907960e0c2e985d513f2267c1ce8826886b0e2408886ff0df2209c3e2844d0c06058404489ad0af227b421a838909ea1e9c4dd84fb134a1a6415a81f705ea14b221ac9d904362a1416d8afd12f10e7614c87c5089a180c29f8161011226b44d2897912ee2bf43d3821a872b0ba41c6c39502050446060899f053217445604049809204421c2c335030907562178528837f12f426189b6831b29f41d54129851e178458f4069934a186c54986c90d25013e02789ad0dfe030437c85cf0ba617544d08379133e0a642fd8129094e1bfc2e989ad0baa0de42e789a1009e267c2fd86f90e02275c3a8899f053226844d6818f0ffe0eec034897703ee2692034c621151229c430c806882530f4c3a889a50ff60eec4bb861b13561e9c349815f15a6022410d8a7115f90456171853880d326ac30083b102c21b241ce88d5115e1a4c41d809305c6017a027c4a70a261bfc2e989ad0baa0de44cf85cf134209ec13b850f0a1609ac06086f90e02063c0ea81150ba626b42ea837913ae26ac4cf85cf134203040278111024604a40c687a3010e1eac034838d09ca2792034c9ab135a0de44a9882f161a182c27a89a500d21a9417489e508da0e24232828f091e06120c6c5d3135a17541bc89d71356013c30f899f0b9e11842a289f9105e26940738487135210b449b8a5915e61d6419f8493134d045608a873d133d04564d587fb01aa269404e80e71352063c1c2861f03ee129c0af89ad0526269c518842d022a063402b8435037e0de44e58b250fea03b40de41d5933e26b41bc89a1098e22544d58ad30e7a26ac4d683bb031e155c0ea861908c1155e1c189ad07760ac44d089ab071a0ebc4d6855714e227641b0856c8af715145864579935a1fec3e144c7935a0de441784c70c1515b61718a088aaf13d4544841f098f13ec39f44938f2e194a027c61f0ba626b42ea8379133e173c4d080c1009e06fc230854513f220bc3058001134a01a4352828e88c318041d88a34886b24c433d441193420ad423043b38cc2022c07e42418f16124a11cc8ab125223d211bc239046d08a60a38143115624a44a1417f8402182a05fc0bf134d05ee4ba84111496182a0bcc29510720a2a05fc929100a21fc0bd85790af6269426380bf0f1a1d744ba8143028a05fc2c3886302f221c443487d104521f5c3ae887f031e066c4d182410aae15b42cd4229845218344d2861d133e0ecc4d2887f100a19d43eb875d12ea1c6c4dc843506e22374228422990fe1d743e887d7100a218c4388975048215b430e871b0d0210d41b8822908a10ece4d280bd12ea0a541da82010d260ecc2d3813c8c9b080414c87ba8b371c6c1b884358b4e10d4416417f900a21fc0bd817f0ed115e64558769125215e22bdc17b10fe2014494857b133e02fc26c84c68af722ac3b4857982fe175a2b4c6a5107d131e0bd8883134110061c383fc82f702fc402887f02f610043c68147028a2194477817f133e2684494887f100a219406088ab0a261a5c4d184ef1386166c41982b90402103a200c78d115624a4432817f11e905ee3c6875d10fe05ec43f84c7065a1002263c513133e21ac4d5887f0af62704263417b959222ac494879b11ea05ec3e844018af6131a05fc78d100a17544b0899f080219342bc89a113561d9c0448aa9017e15a42b245798eba051c0a181450af21e7455347d384021ac439e47bb81821bfc14544d989b2280456d479f8afa24dc1cd40eb81d603e422d44539266114a3bdc8871471040e4cf836102060a5a229c88f08a51dd63dc83bb13591cf615088508e731afc14b46699346) (ReplayFast.packedGroup 6 0x259c30d47bb92ce33a219ccc3106711eb66188a20862b0c54604400b862a002a175c2eb180d162e1758c0889530bac00543218952301218cc32106310b5e190858a859f0b5c18c41d18306074209fc13f059d0b360a182cc8bf7058c2fd45778b8e15da301c1630c051b7e2538a8e8ce320143384661865a1b7a307c7fb091110c64028660854b0e1c2184219854a0862230cab913590afe307899e83ab0afc0ea416582ca2682151c2a308c1121e24389ac8677058c19d43af87160eba108c805042119f635c867c821304244d347498e9226b23bfcad5135905fe458817e823f1dfc08f414f829e26823d3c5cf0d620dfc3d382c514e91e9e4dc879f90d2102a283c7810a0d1e4e4d489310c9d088e38782228f1b1de43e4466585321992172c26505c9088e11182e48ed324443c088f68ebf10ac2d3475d934a304426b87108ea30b5c2c5474d934a304426b85948d4f269460785b90b29181635381490c6a181433e44598e121a9c1d984590a8a1adc4bb89f91166182a3a4c8ab13911bee45589628d0729844804345940e078c0f283448c7f13ec57f462b8c7e1c943cf439b8c56268a080c99f15ee04020d2c39b0c321a0c0d286fa81e303c423143bf877e269a39ac0a7043d0f2e1e589aa8c4719a41b043cb87962792226c25f089917064d386230b820bc43da47338e5e217a18ec937063904a60c5812888631014218410d9342015408645a7934a268404e82b50b4e00aa397c0f108b91ca600f8017052a0e4404181f70b7d02464d080bd056a024238ec87110b904664d080bd02311c662e7877a8e2f1bfc4fe45798d4e1c142bc436981122ac21adc9a906d20d6a38aca6f135917264d080bd06c212ba2d9c1f311ae15542d945759256222a26ac9a10b9216a426a43eb93520dc41be89370aea1f1a09ec9a5027a241c1f54703935a275c5338a5c8ddb0de44d646e98a2629b20fdc08903f51b7e28989c08d9f247c481890084971bb412589a48d9b186c66189668d8f07fc0fe86a58a6e0a3c2f980310d9d1a661b483668c2f0eec41742918c2e0a42349c089024a00dc083468d85761ba2340c8ab0ea119d6323879311f519863ff87fb0cc2278a338c7ff0ff60f141e789aa86a326a417c83508ccb063c259435186560d422ffc991112516065e085e50ba1088e4398264836b0a4c2ff4159910e266a03ac9770d5a22ac1c985808067268c0ac8075044500a60148033036919861e589aa8cb7191449589008a7313ec29c46538c8a172a30dc72f0e661554673460d82b6145a2f6c9ab05b617b22fdc9a9110e1d64579851e89bf24dc53942ef86420bba13fc749134d04f63eb87d504fe137c09e45ed8042006c48b89aa8bd71b7c14b45bb8b7626a22e8cbc904c516be4d5810b13b1169e45389a48b3713c41224431819e1f3a1d9c71f0fc10ec64d584c910de0eca08ac2b1076210c4300828f1346058408a44e380fe138a263c95d1136131a2ccc8ab03250a2610086b7051107c60f88691134503fe07f89c50ce1165660e8c328b271c7439a89b88b0f1e045564519935233642d085188af72f4c5ea869b0d4226e2181c303053d0f2620e83c913c515e638a87028ae329bc2d741cb870e072a2b6c86d10ce11022b3c6b70c41155e48489ce8a7325dc39f452d85f20f9a25ec7050979131e27d862080eb01d404681b882f705ec4d642f385b60bca22dc4f5146d0cf63c28ace85fb26a466d88c50e6d0b3e2c984d70b2909f60af803884f30574550426988422a32114c4fb150d089e0ad845a82af1e2c11c4027933e009c45880c7018617840c989a6804f009c4d3414f935215f44144027829e0fec013406f89ea254a013c14f0f2a01bc4d481570ffe009c4cf41578e522a52013c06f1352030405e89a1110e0fb43b380bd1342030c13c82cf135626b403789a9029e009c3ca827d04d20224278882505c60a3c158863302ae29dc113822900d601c44d18861006e244a167c14f0f2a030412389ac80df1914296899f067a26ac0a782fd065609e413485370a520cf44d589ad0d62053c17e82cf10fa22243ca80c1098e01bc384898c80df0cac29b87e701d201ba296c9a1017a267a294c0891615131e45586b113d20dfc4388716867b053c3ca80c1048e26b217ec56f13590b3e0a780270f2a03042f8885d01ba1ffc3b3899f017a030c4d082cf040e1e5406e89ab0be226b43178abc859f26b4283880d00de0b442b7406f9346030c4d5802704fa09e4134832b107e129c09487e700de038c01b898884331c2419e8b0a840f244417e414f829e268405e899e829f26b44cf814f135203040658b11127a192c3c58a6f101e203445589291202269c4d4878b059e26ac3d4879b040e279c15882e70f5a14da0a7c2cf135609f413c8269133e031c06189a70f0222ac2638a1d051e1e0429480c1163e053c4d280c10c8a1c8435889770c3e1a4c37082b111561e0414d86c7121e0eec2b3892b043114a646c89a2829f2c7c30f82b10d620b14455878103020dfc322898d12562484382870b0686053c4dc44c78e7a02244d18b0b107e21021c7c2e3071d0fb63bb83ec85bb0b7456642cf933e0b3a261c089161620fa25ec719060d0b3e06580c1134e2a444d6415182a22c7210bc793059d067610b819c8957027c04e849393421c942e784d48637))))) (q (q (q (ReplayFast.packedGroup 6 0x1914224437186e22bc414f4193832626b21c8c095079e27ba1aec37d06ba10b42b14367885e169211fc645047d064e4558193134d03f607e815286cb1ac425e424b90fa1e7a0b6cc27049630920b5c021003e02ba07ec16b02da03f20b7c16f02e203f200bc017003202ba143c9ad12ee0a1a1a5c9ab1a2e0f441a543638ba61fa21a9c3bb10b50d0e2d98d1e861f2f241fb4221982208844d24307885a221c446404380862172181c92909b62402128c81d04a1012e666804a84432aac11042cd98061f6a164c7fb0911012e3e2804a84cf2a7c133417d86f20352021c17d0f820c443df880f12ee0eec1bc8042850f26b444d846084fb268c147818b0a3509e628e84a70a9509de3fd894c84df269460786ad10ed094e4d28c1109ae11d2128c9470c5108f626b897e8443306426b84e0843310b42128a30841b16dc6958d30840b268c253866883f71e5421683ef10b107e666687ba83df268415d8ab2837b201c4d541b3881226e20cfc62d0c2106566678590824f25dc213412187161e92053c0a7033d0466493897a821f0a2c5008286821b268c253803881fb2a5c4d340af918a1b4a040c3190b022eba033cbc10f91012e1eb8629005f1554671402393460a4c13e400d934e26b4033899f001a26b401189ab112a272c017886b0e2e0e7413d826b1402129c0af87f5009600e4295803702321c9431681bd0b9e1a5418381ef0be2195c1b1834f0bc60b34281404b801a008c4d58895139626b4017886b0e2e0e74551899f04f6283c4a982770a16143c013839105ee1a640258485091e178429a85cf0369019e55289a28097057c25383b70e9d008e006827b04ee009c01181b500ce012c4d34067810220fa02ec10b09ee0942025c05d001a2804135827b0046268404e8277004e0c3c02580af0e0610ec0a88383044226b4087800d140209ec01189a108560274013805d087605444d6899f08220bdc033843109e5019e0068a0104f610ec0a880270046268404e89ad04ee09ac02e80af0c5a267c20882e90442049c08d84590432142c2878a71074a295407e816100ce0e6c39f869109ee26c424e84bb08ce0b2207ec10d09ee131c07e410d821a08f2087c9a3094e05540d9899f13420274208810f01ea03b41748b0909e5043e4d0809d08220ba41b2410d88ba117c090849c81fb127422e40af93e22c2a02ec023001a09dc013830f00ae04340da8541135a09ec50086f70dfa07e414785e10c66187c495867a8047269c011802f0b9e00344d6827b04ee09ac500850b0a1e009c514805d01fa01842f8887d111206540fd82b1133e14a435883a509e6254c057800d135a09ac13d8027004607ec4cf85290d62173c4c140af92b2268c3f384a702aa2c7c01f87810372217c1f2861f10b60254042810f020202bc09989b709ee094c23883e7139225dc17388b308a215dc49285a90dba1b6a0fdc569133d065604085e081fb2034407854101020a3c55e862f0562140c4d184a702aa06cc32186c111f5017601789ad0f0213c417485cf048e267c53888cb1049008e4cf800d04f6065401383310c1209ac278827900ba0bdc002802f0b9e26b4500850b0a1e07ec538851b011216fc121802305ee0cc42e784c5103e014c1e58941149a269a011c7250c5a083402b805100460d8c4d388c300c20e9c10280890976169407e4205840a2132106c3310a16143c4d380610be2221c4a0835309760d9a102c35b06cd06564cf800d135a28042c6851a801b009c017820d001a08041018a0b040a26b438189ab107e06d42e788ab032a269a0dac9a100a20c3a0d0c16111a906563c082c50d6219144c686cf0e0a1c2c3d3400d841a26b43588303004e0834006826f0876065432281a1125618cc30f82b1135a1ac40da8aa5134d06d64d188ab052606d408889a1068627dc365853086071c0c4d5426f935a1ac438189ab010220fa006c26f041a26b4006899e84df068c28d899e801b003c006899d0b1a2682106c02f135a267c1068aa5134d099e13788bc823326842158118841b07dc01389a30e7a06d44d589a1134e1fec54d41b5831e06d2040c09b07160202017c02f0cc2267a017c5130fc2268c0c789ab133e0834017886b134d083623b89a0805f1f844d1899f053226b42378027065a144c4d587fb1156063c3d681f7110a0f4c0af851b10c203143d780390bc200fc495849b0c8a296c568802f0e520bc41db84c9077e083413384b5060511be3f089a309de267a129c09509ee094c11e43b789ea256c357897d108d0946128846f076d1f864d68aa5134d1eb625389a3134e2a944d646098346011a024c9a1024a012218cc31904c6182450282ee84e7244413940fb81f613843d684d70fc1201e202814c87ef098c49f82ce83970fdc0bd401b8842006c17b81ca88af165c22b862086b726a417b835a8fff060c0d347f789e22a123f9c9ab070e244a3f6c4d913490db6013828c86cf0d9c1b645df8bbe230a186c05506191fa643f880710b11f866078a9e8fbf10b421285f08fb7306449d44378ff610da0a7c9a10b9e053a167c2cf04c6182450286f28f931d445e486090b022ebc37942238a02088a172c4a90b161c3c4c982e4822b1acc08a41758ea205d2314ccff0c5118e667f86388cab33fc32a47c799fa18e230dc9af0c351f164d78ce88f87) (ReplayFast.packedGroup 6 0x27cc0d8851d02ee1b7a00ec9a5008626b445582771356269c18c8387010a1ab44bb8a8b0c4213d41e789f513b20bc403a82e3079600741c9877f101a203c1ba84c50232085c24b8ad90e5607240c8854900d211b210bc2c90fd504661cb84a7008626944d688ab04ee26ac4d38319070e021435689771516188427a83cf13ea27641788075079600741c981190f021dfc406880f12b20a640c187dd036e00fc56b8aef02c20b7c475809913e623bc23682170cee0c321bac9a5135a22ac4d389770f021dfc406880f147901d6488837500e90e1e1cb89ad1156269413b89a70f021ab44bb8a8b0c4213d41e5829903060e1c4d689a70f0223621c3c8af04f219a218cc9ad134a22ac4bb8277008626ac3bf866110a6203c4068a3c850f1b944e641dd9356021448a81dd114508de28b854a83bb24640904043935a269430789a9134a269c3bc85a1198626b44bb88ab19b21ab42dc8c0f05920e5c14c818303ba30ec4d58d170c42156c3bf8a8b09ea363c258817b14e234ac1e88387175e039433482ed052e244c1c18237056e1d9c20289d9064e353c18c87370b161294353873b04ca1bd41f0881b14ae010c4d689a9125226944d38779070e0a1c4d489a50d5a221c3958572850f2ebc46d404395561c1c0218d1f1a6228ac6c9828711820ed417889a71b5a12b422783ee876b0eb46cf8da2875b09ec30a4387935a22ac488838684ef257c356897704ed0e9e174882487330b0434b4397935a22ac4d189dd134d0b46406880f157a05141684393934202f41b081ee870f01d41c98929028618f434142858c6e0a120bdc9ad100a22ac0bd436583a20b2a1aec4410d0d0466398888902310d264d5810b0b4a0eb2190c0bd07690c362f185e709010b161628318860736f42c742d18cf2149a027c04f13450b2600489ad0d62151a162c93f0ba10126167893f00910afe1cc839715b90aee6cf876284d7364c13542a99a860d2214dc6d51b650a1e24f8da684f727fc3b0426b93fe369a131cd371a91092e69a8746847734d46a4423789521c42005c00b0e21084e005870e840b140438741fb9bbe16f20eacddf087d07466ef896a8397022c2f4418d831a26aa0dfc83706b905f60be89ac8327072c4d6407580ea26b2010c631157d006e010801a830b052c2fd41758292180a07ac50b037d03be198860881a308dc4d24099829219f2047c319064101e603c828e809f0ba4077404982ea098a021c9a719860fda004c9ad0d62002438189aa8013269c4d68193008600344d4848b0011010e4d68009134a18140248193004e1c2435888b11392203c40683bb0a8a1f2c3f782a705360ae42f089a101320c344d3848b135100264d686b10092064c381899f0012010c03b89a30532013c0cd8a27040a003407285e1134e26a446a88870812110c52689128087267c0048077135a064c4d1804f0092268405e82b313460a640cd8a27087210ec2f08a09030a084c46a862303f6110c53840099346267c14c89ad0d621c0c0c9804f009222c40cd89a5083e25dc4e484f512b22a2c407880d0796009c513820501ca225c1c18913010a269c4ec840d080a1054222898f036e235407a81db03ae178404780b7008607bc1088113136e00240684049832607444d68049113600344d482d1134d07464d282870093269c0c982bb001a26a43bb8049009e268c2ea85d3060506064438a391356102452688a28093269c0c982bb001a26a44d6848b133e26b40c982bb001a26a40248887147226ac2048a4d1146060421384530d62009c0cd89a3040a129c0e886eb09ca13cc407880d03aa268c3c784a7037e066c1c380cf0846106c16e8087109620ea0eac71d01a1060615d8193135a012400689a908a6144c44389a70eee17c438e8159101a034632288ab06ca092a024c9ad0d62012438189aa8093267c0c082bb084e26b402480d1134d06fe25184eb082a08ea068c193057600344d4848b135901260c986b10e0626840cd807705660274013811b0092268c10284a70f1e0a64154838304060afc4d388af058a29c453784f509ca09ac06881d7010e06fc0ea426b934607b4018828f05ea18fc1e04181934e26b40c081930576003424589a88303267c0c982bb13420acc013809d0236143c28589ad0d621c0c13d826b00ee00344d4819b134608142538181134e1ddc15f88af05d20b14537861309ca021c0f68031051e125c16e42c585d2268427987df0796084c1e942bb857626b422c89a48577269c4d689a50592064c4d189d3009e0aec1d382c48577064c01389ad1346268415d83b7059226940278042876f26844f6830c858b1ac432288ab11c20b141b286cf12b2115a15fc9a10d7e0edc15f404393521ddc39186b10c8a22ac47085790d9e0dfc4ac83bf0b2e142443480428593064c16489a5133e066c10289a3053203941f342c9934a0b244d644278f02269a1c3c387019e0ff2168c9290c8a155a125c6b10f020b4412586cf08ad1046005875c88131d9c20283ec87c3330c4d389a919b216841f043e7935610141f387f287ef333428c43ef8fb211321f3c4f511c10c0e31d891106050f4e537812109e610ec52a43bf93521ddc4d6837f083e25643f8437186e226a21dbc767156d0e9e43e886910b903be222843d01dd0e96495875a805f1f1c01786388737)) (q (ReplayFast.packedGroup 6 0x1bd454083e1127208442708a57117a2bd41168d311456224420f80e912b22b4c0ea4287935226944d0828709be221c35585c4850f26a449889a513421cac370857d030a135449141c98fc627542e985d505a504c64d38781134a0a1c1b289ad154a22ac4d1827903862694356897711562a243078a8b0796268c14c801d0c3a24ac21580bd0a82063c148877f0262203c0e4840f0572048c248885f02b605541b082fa86cb269c4d289ad0377153c0dd4291934a1ab449588ab12ee0c5c260892d0efe0724364880d14d60a42143c9a5003a268439589ad0d5a13040e48574826700fc3f3883e826326940498287138d02166d68daf08d617dc2388085079e04cc05b8131136d0d7e4ca8282826702141f181328697268444383da826704cc05b41ef934202f40f74349817a03044ed89a0841b1aa41068262817f02fc1bc4343819e269219cc0890b5e13a41a443378ff62c3a18cc9ad06021ad41af4317934a1cac4bc4301935a1fec43a40af817a2594101836a80bb0dcc1b7805d015d07763cb87d083ab26a43bb89a503ba36b46d783010646237c47182b703aa0faa18ac293031e0db41e642cb91560e920e4c6410c8e0722164c9ad02861ad44fb41d184d6367c0e841dd8e5a0e020eac87b0d5a142436e871b12f10746164876303aa074416541bf8de206fa07ec89103ba03f407442df92de12da133c267135a22ac54c855306fe164a09dc9ad1156257409d829b935a2a644fb41d183a20b7c6d8829b0a46363a109c31504250b161628314861b0c3418a42679352190429d85c48477206c11d8d3d1a7e227c698884303ea099c116430f856a034a181c2f9107507ee6cf81fa85a322ac4d642bb91562034407885314790ace455823283f71d2c3b181fb059607441688a41060506060c089ac84f706541a1424b85662ad4125413f95ea09ec0fd82d106c9012611686f51a6208ec52b8a2b04d60aec0fd82cb03a20c0c6cf889080130cdc60889a50092088409f8c3b00122f020bbc9ad028a05da040c14702960202162c2d7058a0162186c0670ea20c3a0eacdb703a90c0e6db830285bf36dc2c442d19b6a0c0a164cd951b4507ee6de81fa8497195412542c1894a092a159c6550e89023e04785ac850b2aac2d641898312267a12fc99f04be1e643b6851d0ee5060e0c189a282db05b44d64169894e05a211bcbd317aa07ac2a841c58d161a3c2ef418190060712024c04900b1034e06989a0807726b44558180806b00ec01a421782b6217a108cd2b07a2206a0f9c8a10b0d0776695834a82d726b40b5860a81cb03944d6416b94c617ba00bc16b002d024628980908393185c4d641c3935a1bec4bb856f115619041dd877e8327069c59c4181935a15bc3208647032504ee320813a823f047c0c881808377172c32388e8836b06442e540db8386036a0b3c9a5056607dc0b34017802e096c1b74035806a1f720c1c293030606ea0d8c053107106ae48882850ed103f607e847281a7034c0da40e3801a269206bc9a50d6e269438f840e805f2fec16b82eb00b221cc6078c03183226944d18bc1175e0bbc0718cdb15ca01846668ce301ae00ba0d3c6490c8a14520c0c4db0bb905de0a486b9105d05be2b0883e82db254445241698a3a2c12084c6410775000e1e88003135501865fd805918062f044d18baf05de018206bc10901ae07ca001c16d14d2000a06bc16b02de035a093c4fb0a99046649b868881f7242c1ff40f7934a130407b8147010103de4d284df09820642074cdb50759038e49d898501c5039644d89c881c724ec19c884903ea2a7a061c9a903562682040c75901010246149831681030de403ac937024d01866078c19134a138444080fa80b30b5c040404f935a203434e404395ea28ac08c401d935a22ac02189ad003a0e5c14c81830746252c07989a6803b26b445580f7003a0b240278091072e26ac4d382b30532060c4d68077012a018414580c700b229bc10881a7114613e427b840d082a03a4266405980c2007407b8397134e013c0488781056626b40ee877f02d213ec4bb805880c3007402789ab01ee0e5c4d3809100ee1e044d6820303ba05dc407880d1479013e4d688ab008603dc1cb89ab134e1e0400e8299030626b40c080bd018e030c06089a1144a013c407880d034e01842e68a3c80c3039453780c1134e225c1c182f705d229c421883c909ca13ac21684290816021c3b387dd01c62c22027c01d01ee010c0c080c1072e26ac4d389ad017a268451280c3018e1e0414c81830efe245403085f109f62774072807502d2080c58f804f104901d63c08183024220fc48283c30f4601d20d3c80d101e1e04488881705820b444804181872e0b2400e818305661a8a0bbc5410d4903de1cb8299030626b44d488ab02ee1fec07b83a282ef269c0bb89a9135a069c05e80c1030226820d3c01d05920acc1cb81830d4503de07b894a82ef269c4d58397135a26a4258892911560a640c18177017a030407b89a10812203c406839901ca19a444b838305d226620bbc2c9003a0e5c15981830d4504666da8d931b460eb203ac15b046d01a60c8856e8087007416483970306069a00ec9a5135a25dc45586ad072e0a6413b86210efe2a2c4d584f5134e20343c08387010a0f3c45189f513b20bc41718075003a03a429b82b102aa) (q (ReplayFast.packedGroup 6 0x26c11a8b1f107a0a3c0188047137a07b413481e90761025e4d6851304e6268c14c856f0c9222ac49589ab080a006c3c08757080614741c788a3012e00d414b40d3801602144d688ab0a26269c01d82331351025e0ad83e5012e145a03fc9ad0a26060416388010d8900d64d18037080a0a6406582790bae192401a80390052041c0aa807f142902be13d8cc2812b147448888d4810b26b404289a50d5a025418089aa812b002c04a8085134a269c33081c2811f22dc45c81890b6102164d6808f13561fec042808f139626aa042c00b010a29ec32480cb0cca26b42b789a6811f0254047800a812b26a44d6809501a619144d38779015e26ac06f878d073622dc45c8903121a26b43568a5d10d61fec4fc896d0af20c9206fc0d3012a02bc4d489a7135626b432289310e3e1ab40e483a314ba21ac45b88b911ce25cc4b689f9047e15e438584b9007e2182057c01d01a619144d680950e3e1ab400580af054a15d2069c0d3012a269c0e18647135a19041dd800b01961fe4478891a81a7025406989ab135a1ab418040d381a626b404a86ad003a002c1528575010a269c00580cb012a0ae446681c281a726a400e89ad134202bc00580cb010a0a6432484b301ed02be04a89a91342007426f4095934a07dc4d6800b019626a43c587f9134a021414c80af1352025400e89310016032c3fc878b029d02be2fe818f0471025600580cb010a26a44d689a50ff21e2c3328238811f033c4e04085934626b455289a6809326944d08049061e0c0c4df4063813a046a02ec3af06bd012e4d488870afa16ec4c3875511de012a027c777066d012e4d4837d023206a2021c7811021002e02189ad0d62002c4d587fb12be254a021c00b135626b43fd8043134e012c00589ab135a1fec02189a710d60c0410086b30d6a0c6428189a1019a0ad44b28aa51345012e2658a9b13420ad43c089ad0ade0c0440886490c9a268a024c9a1017a1d7c4d04043801626ac4d289ad0d5a0c02015c4a702be1ccc423400b82f6007402189a70016013c4d68599001a01244d0804b031e26a4258811105320ad425589370eee1ac4013807705a22a94322865b00c6017415881750c32058408688d5036e178408a812107ca08a404b8383005617d43cd8ab680c71ddc03b82a70aca00fc3d487e70b3a0c4455b828f05ea10c202ec9a9095624dc3bb877507760d4c3ef879b037d012e4d38aa5134501264d489370eee173c2be862b07da056432781850f3a15da021c0430016268402489a9135a136415940498086002c4d082b5134e034c4d6842b013a0ad405e82d1154a268c14c80490ade1bec324864107760a2c3bf883b09f614b2024c2b500ee15040574043935a30ec0278d8f07a2330c4d3801d0f020b44024808500160b444d38781135a2a944d1827900ee1504098804313460a6415886410d66186430081a1107d010e1dd877f09f6018c6618c3b003a2f040338213064e269c4d68aa5175e1bcc186800b00ee013c09885411346063c168878104f20a6419b8d1712560b7c6c783d11a56353c1dd805d16521dfc34a89151446023c4bb896910d221c41328c110af61f0c110862500961bd41088a57012a13d402186811359010e021878107761a540ac81330831010e66d8043018e14dc2f081550fce0afc0a88a55021a037c1748a45052d02566a78cc3135a269c3c083371a2e30ec00e8bc1061a2a945d786f300ce2ca404782650016013c16883bb0efe25dc49582df12d21a5443888690af60884025821114ae363c1e88d2b04260c9c3e186250dea304448a89a3031e09e414c82c913ee0a6c100813319b6010c29b81550fce367c08680df15ea2d3c02d827b1a6228ac07e81d080bb002c1c8804f0a82269c4d68aa51346063c168878104f20a6419b80770776245402e84f5079603fc094866508ca124410b891280bb353c66189ad134e1e0419b8d17187600745e0830d154a2ebc37980671652023c132800b009e0b441dd877f12ee24ac16f89690d2a21c4434857b0442012c1088a571b1e0f446958213064e1f0c31286f50722268c13c8077059227dc14d8201025201740748cda810b26a42ff87930afa221c0ac87590fae1f54565890d0f4219d41334049935a1e0419b8d17154a2ebc49582df1a56353c5e081c30ade0acc37d854b0822190466d83bb121a0c9c3bf869500b20b14177896910d21e6c4c9857b19e209941108737009622f4312804880c72ce415a80ae808703d468b8baf134630ec6c78d2b0cca01742878b2905320f4415b8a43012a1b5c02d806304f60214021413392561e0407440439a62367c0214131854e04cc33a40ff93460a64101883b0a6e00c407f40e98afa221c1ef875903b9017645e89a3031e03d414c8d171b1e0f446958665021e119428782ab064601741168d31145609ac0748d9f112104a62a089a3031e0a64063853714ee04a40aa89050a09013e4d389090b9622643208647135a04ec4ae83bb0efa013c3a1856b117e1b0c45d408f850a023c1ee88310271002e4d2801d00161ab44d6400b8016191438f85751359002e4d381311352168466c8cc3003a2f044d285b9181e002c61d83270e6e1e0414380bd1b3e0f446958d4f135a06ec552860f115625dc1628d8f13462ebc68b83a515162a2402c86a705320bbc31283cb04ca) (ReplayFast.packedGroup 6 0x152c48689ad0ff621ac06681f70ade05b40d387f9134203a40a788d10f0d007e4d38781135a26944bb80990ff62f545e985e51346007c25a804d00ce022c04488ab0a9a1aec2b78a3d0c3a199c0f084d080cf26b404c87fb134a25dc2f289a31156018e004812f0c0e13d43fa401f935a00242f289a302be08944d28977003e0b2c540404f825e116c303404d809a144c04c88950a1e142c4d68129021226a42f289a3031e00245ea8bd303e220c443c804f021226a43c5804d00c601342898099021226a44d68067134d018e4d080630e260262031c0631349013e28d89a7009e1ddc43589a101ba22c42f08a0f097e0e7427a86630ea61fb2031c513013204244d483490a1e142c09485e51346063c56d82b514362844031823681bb0d244d1818f05260504430803f134e013c4358115134209fc216829f056e00ac27a84e7039a082c4d88ac3134a25dc01a82d4809b04242f289a3031e26b402680f7025226844d4809901ba1ba438c89a681ef02f423b867f134903764d1818f0526268444381070f160372026c9a7026a26b40948109135217944d1818f00120264149813b009a17944d18109135204ec49881350252063c00488310dd203dc4d2847709d90136027804d13420a0c14682b5134a03de4d1815f135a063c14980fd022622c427a80f6827704d43b88098826b26b43fd8098825304244d485e5106202644d687fb135a07dc4d28977025e22c410089a3031e0a4c09985ef09ea057c43084a70056269c3a7803f056e1de417888e709b9042604c8109025e22ac4d64109826a17944d1818f00120a4c0948099021204d4170412982be146c09d84f5141e28dc094413b8212181c09bc8ab135904d604c87fb135904264d681090132269c06580f2821325dc4d281350a26042209ac977134a17944d1818f052612cc4bb800d134904a62f0802a821302643fd89a70bca268c0c7800d15b62a6c4d040b7825226b204cc99f135617944d68151134e04244d589ad02a208040fb89a512ee13c4044813b07f20f741c183ab080a269c20b861d001217944d1829317aa2f4c34d86a1106221e4099889b101e20341bd8955129e02644d68151040226ac0fb89a512ee13c409d889b06f6253c4aa8137134e18740ff81fd0bca268c5ea8bd30d361a844188879016e226c1fc89a512ee2f5443c800503ce024c29e866d12f102de14f8a81086a17b4396866f06d626a43bb87f081332684395831702e6053c21a853d013e26e40fa829f0b46086c05b887d0fca058409a846d0cba0264127866b11a504260a0856f0df604243404151935600242f2873d1345053e49a82de827704ec4d54133826626b20a0c0890012268c149882709e200ec009827c82771c5400485e5134626b4340873c82731dac2af413783e6269a099c20103ee04a40b541318d0226b2097c9ad040207dc2a6812992ee269208dc3a7135504662da89a8822b21ac3bb886282271adc4bb85ee82230a5419040798a6e048403c410d828204dc19c404b89a6012a085c4a1036d041e06085cf0505000e68a89ab1036000c11d40ff8ffa15da054c0a9022604bc4db40fd935a25dc41a4095852a025207bca37005503d607a89ac81c705f40714097934a135c6088bfb0ea20bac3a6809681eb25dc2b340e98ff62a6a06fc9ad0d6e25dc3fd816a81a72bcc02540bf80120a544bb815d06d20804455860b101a203c03489a680e301c4004899e80e301c405f8089133d02fe2788977136a1adc0fb858504ba057410d4071852a267a036c06d00f601c4278821a80f700244cf407380e601ea04dc009052a1e0454d809b13560b8c41c8368815f20e44f5828e80bb02f402e409b8d2a0cdc20b8824812f0b3c1664037806e07640c1407f801201fa042c009135606f403fc73d05c620e203cc83900f101ee046821a80cf1ddc19b405b8812269a026c7770ff621ac18f40498a160a8a01ec1f70b8500ee0fe8b0a8073268c2538254806b0ae438f810e8053268c413827c803b01ec39a401b85720ad44bc401984a215541eb400b93be0d8c05f40098016021428989ad115600244d2897705761dfa004c00b010a0fd400e8bc10016032c04289ad0a26269c2b782731346034c5d782ed0532190432386490b3230ec01d8d2b115624ac288850d01be108400c895f04ee060403f898b182201a419e878504020ddc00084bf068e363c2018281132e13ec66d82e710ae22fc48682b5055608ac024804d1b3e36bc59c8c250bf2019c2ca82e504ca1b3400489a304f2108400d803506260e841cf829708d2089a004cd150b3e2ca40fa800900b6094405782c11a62098c1a0813f0136211200cc00b010a144c4d3803b01be10844d6827313460a642b78649012e22ac49589ab080a1e0413c823301d2006401a8037007200a419482f905c61f74221803d06b103a600580850a2614344d6892b134e09cc01d856f0c92037c4d584050f02100c4d185110532228c00d829702b6145c0f181e50216022422540df810a002c28989a7135226b4455803b0465034e0c9830c812f002c04283f5012d026e1a2860d0a41025e0058085135a22ac49585110a1a144c06589a704e600ec2cc856f1346192432386410532034c210809712be060403f898b060a1e14100837700020d1c3a08279132e13ec1738857077a)))) (q (q (ReplayFast.packedGroup 6 0x17542e983790f72019422383090cf61a3c2b6844100ae142432f85c9095e1ef4002812b038a1972037c06b1342267c0138295103e15743e689a9013a269c04089370c5a01ac3fd8027035e21ac01a84bf0eee0c441f88953162a197c37c86f112a218641ae406b93f6269201ac4bf00dd002e3fd8087006a1e5400586ff048e269a005c99f00d6268401a87950ff6197c013829512a6255c00581630296051c459817d07be182c4d28813056a0c4419f83070e021be402b8789092e1f32005c035073a01ac01389a70f2a002c3fd89a1133e002414a8b15048e08641588635116a05dc37c812f0c16269427d853902ca169c30f8525016a0d5414781610429021e4d485b50baa174c071403580d626840138795133e0a541968333066a26a44d388390d1a12fc316806f006a26a425f8513133e05140a1831d134a03144ce4035810a26941ea89770c3a05f40d68035033e0ecc18483d9086a194440540858a2603144ce406f8dfe284a035c099065a26a44d384bf00d6104c04c832d1352269c25f8795133e028c3ca80d5116622d42e3808701aa22d445985c7133e002414a832d06660cd44d489a700d605f44c5806f0109021e5088086814726942ae862b0c5a24dc392857d01fe1fec2e3839505fe15641b840998f2a28442e780878ff60462042c2af0b52072c05740818e4e0e02015c99f13460a8401540798012267a039c9a91342134c06940538072268c4d68aa5134d0136368834c8093109420040398072267c0c786e903fa07fc3b789ad09de26944bb8513019619fc4e182b90d021c5442987fb101a203c4d5840507fa19843e789a7085a26a44d2826d0462083c371829e8073269c4d6899f009201b44d0804d116a22cc02981430f06063c01c4053935a0de400684c0809b013402480fd001a2692024c06d13421c942e789a900e601e403689a1009226a439285cf069626cc0b8805280f31e2c4d089a90afa221c327851f049a06a2039c931135101b64d6804d0b5626944bb88ab106901364d6899f00da1c5402687fb1356101428987ce80db01b40e0885310aa213c024899f13421c944d687fb101a26ac3218661135224c4061406d80e601b4249800d135101ce1ea89ac80db16ac1ea89ac80a71c944988645033901364d6804d019e0f52026c04d135a1adc06789a4809b267c0048049019e269438f832d135224dc03989ad055e1dbc199818b0382052c0a18149133e0a8406789a50c3a1c7c02989a1065a26a41fd83e907e61e544bc872312ee03944a9858309ea09d44588a5505e201344d28977134e21ac4ab806c809b26ac349804c80e726b44bc808112ee077c18e8643116a0692036c13d04bd014e196804900a626a444387950c5616ec18e834280a716a41a14049935a01244d2855d133d01364d58089054203f42f7816b116213d442380a7122501264cf8053009a012404240538ff622ac07e404d933e0e1419a804d1342173c3d98057065e26a415389770d6e1c8451f85a900a60b4c2a64053819226aa026c55d134901264cf8715135a22ac07e855d134900de253815f0e5e211a008c805135200dc0fe80cd03fe00443fd89ab133e0a54044820100da07dc03d804d09ea086c039825d009101364d48037019a00440b389770ff626ac4cf829501120804407807b01ba1882024c4c50a82074c15c8978806f1fec4d5807b133e0a541b4401180f61fec4d5899f01120a54051805300f61fec4d5899f134600dc1c180cd009205040cd880f101a022414a89a914de00443fd89ab134600dc1c18049135213140cd808914de07f40ff82090d8e17cc1d582f90bda0364206825b04ae0114043867080230874274804d0022226c03c822504ae01144d280f706360f12026c9ab133e0a5403d8089043a13a40a08aaf134600dc1c1819b1352013414b80a5055a090c0eb829d015a096418a89a5030611f40f7847912ee00c4179828f0a6e02642718179013e1adc34240a59352267c4d18037052e0bdc4d5829500f6022410e84e902822abc1c18049098a066c07b89e3078e269427d8139014a0cac2a182db06b622c4086833901ea02a428783cc814b267c4d289a9033626ac4d18049052a01ec044821d09d203dc01b829702822abc15380a5113603d2052c99f0a6e066c4d1817906ae26a4262847f092e036c0db40a389e2086a03cc9ab133e050444d829500f6022410e84e9155e268c01b83830092066c14b82f700f203dc4f183c5078e269411480f50222028c05284ff09fa143c15e828880f3268c0cd82ad053a11fc18a404d933e268c0248141033601ec1128257008a269407b83c505f2226c02682a700f103de4d1841d010f10a4043810a81b326ac04489a907060a5c1d485ed03620362029c07b1352267c14a87fb1356022440780cd01ba13144068a6f0a820da4278803b14e214dc10081f703fe20e44d389a50be60a9c077805303321e0404a89770b060a5c50c803f06760adc29985c081bb1fec4d582d309e20a9c10e85411071033645580cd0f02269a066c80f101a267c14a87fb135629bc2a584f1134e06ac51680950a2e268c03f87ab13b1026615c872102f1019e15c871f02f101364bb84070c4100e607f8577007e00e200fc99f134e007c4d6809917aa2f4c2f289a3009a07ac34d81f10d4222ac00482490f02) (ReplayFast.packedGroup 6 0x269409e8033002e267c4d184f115c6269409e8115054202243868584802f00c4082871502b200a40bf80168063267c4d584f113460024571803100670304008402993560e2c0ac8028802f005c1c68a548063267c1508007134226ac56989a5027a045427883cb052e024c1308584805f00ec0b74021933e00844d289a7005e00c44d5806510d6001c4d080e7058602744d48a310622037405a85d50ba603143768127039e0342018c99f0042269401889a9000e039a018c99f00f600844d2808909e2000c4d180cf134d00be00080528043267c01780211352000440f89ab00e213c400389a1085600443a480c101e61ce2017c99f000200844d4881f1356001c4d0842b098a01541a881250172065c0088749018217540178331008d00864d38031004e0082018c0310ca6269a018c99f00f6268c15080110b9e2684060803313562b4c0448001030e04f42e684a702be13c439e829d043606e4018825b03b6225c1b08103008a0d9c4e840338022174c2ea817c8063267c000803701e605fa00dc01b135900be55e89ac804723644d6401f814226b200cc031133d005e2538a5502aa03c2001c15f05422a0c3fa40018002269400b81f70005005e14a899e800f173c0084003800604d44d34003800603dc4d34003801200044d28013133e18c432486410c8e268c56d80ad1342000c49580d9134d000e39e8149134e3454074852f132e143428882ab06de00044d2899f15b6004c66189a1134e363c528816d0006336c06e80d2800700245fd8c3b175e0bb41758001134a267c56d8b39059e088c04b80350c36004c0fc8019003e268c4d080e90ffe2f043798253032a092c13d820d0682057c26b8a51182224ac0a986d1009a07ec3c0813b02d223fc14081b9121a2bb41a282a91652001a000c9a7002627ec0048bfb00d2267c00080cb028e081414a8c3b027a2944495854d0bae01bc03586310c92191c3fc81090f0a0b1c06d812d13462ebc4cb80ad0a1a14446c7848d0a3a34ac39e815f0ea6336c4428023068a345402784f5198602ac0e38323029e00cc1938bc1045e005c17e805900c20bbc0178c0f0252189445e8003045a0d0469888451b3e04fa000c06d00d2004c4fd8009133e0a5409e8a510c3a24ac032871302221e440a8854d02da02a447a88ff148e13d403580010d3e192428e89a30fea269c12a803300461cf40af808b010603a408c80c301aa21ac08f8741006203b456b84d1052e176413880671586078407584330bb501b6009842d134e04644958a51002610b44d3813d0a9a175c037806b0c8e1e1416380ad01b610842674069802629440974029935600a4009405f93560504009404380e6268a01ac9a5182208f2009c9a70026010c4d14027814e00d404740139356009c4d5899f0012057c278809500da022400982a1015e01fc4ec8abb134a04f405b814d0002269c3c0821b00be0a5c034899f06c202f45604069934224540438068816f1cf407980f9013205fc5194095934e267c0af80950f0229442a540b5885a221c08b40998e7a02241508201157602dc0b5408f93f20042036c99f1356002439e87150255009e0a580bf1349004600880270072268c08689a6804f04d44d340118022268c08689a68023023c036802702be0042047c9a70186267c4d5807b01120a843a48abb134901b64d381350c8a294449580d7004e00344d44027934e267c06789a3004e26ac04789a502be00243fb40278f1602d401380cf134601b404c8138811f03340678645011e27ec4d5408f8282041a013c02701321e2c06440279342042c4d580cf004e24240a040279342033c4d18039021626ac4cf805b01120a844d08887022603941208027011d026604c89a3019e269a04cc78b013200e432280fe80bb0a5402e404f82860024027415b94a22832057c009015d00a6014899e82b315c44d64157873a26b20a8c13d0abd05060a0899e817f267c05f89ac8077002401d40138012004a0a7c0090d5d052e004853e82930024124414780122fec16b82ea801300244cf4005800a26b20a2c0051359020604089ac82871fec4d64011802226b2038c0711359026e04d89ac81d303a44d6413d92ee26b2047c08f135904ee0a789ac82730acc4d641358b3226b206bc0d7135901d603a89ac80d301a44d6412b8d0226b2094c26f1359046621b89ac822b1f4c4d641138a0e26b2088c6fb1359043655289ac82171c644d64109867a26b2083c157135903fe11c89ac81c303844d640f78ade26b207ac34f135903ce53889ac81cb192c4d640e38db226b206ec4bf1359036e3d889ac81b31d944d640d581e626b2069c47b1359033e24589ac819b2c8c4d640c9947626b2062c6631359030e54889ac816b091c4d640ad931626b2054c4071359029e45b89ac814b20344d640a3916626b204cc30b1359021e40789ac810b255c4d6406f8d7226b2035c6bb135901963fd89ac80af22844d64035917226b2005c6bd135900160028207134d00160358005001a26a2002c0050b9e1dec4d3400580d607dc00587fb004e267c00489a1056a269c00689a9006a08641ce8ac3048a0d8400285130f6e0214373843905b900164d3806b001a26a401a886b0ff60c443fd895312ae254403581f7133e00241ce824513420274040893700de18b415a80270df2)) (q (ReplayFast.packedGroup 5 0x164d38007133e002c0048005134e268407480171356268c04c805e801700040294005933e002400589ab0112001400b8295001e13d409589b4801f269400b8a510ea5002e4cf8005002e00244d2871302ba2944095875309ea087c00e808d0002002c241849508c5002e463810d134d00160008005134a1c4c4cf80050016020c4d3899f002e269409e8007026e018c4d1400b8016063c4d18007134d002e4cf8003134e02f400b82950262002c24882828017005c4d2810d14a200ac27a8752800f24443c0815a800b004c0038497134e006c4cf89ab017a003c005829501120d844d38101134a01bc03585030022005431387430046001200dc10d00bd00564d38909134e244402f4011933e00fc3774005933e26ac04482951352004c05e800b000e280400b8361134e04044d2800f00de01ac28180050a261a54017899f005a01442f5400f802e269409e816b00be00444d34007933e004c4d580bd0006001c1c4805d0402269414a8561132a048c22a801502420084044800b06c20404007899f02420a9c2b080bd002e1e542f98025000a1a544d4811d013e007a007c02d052e024c130801a800f004c4d38017134a04f4003802702d6004402f4007805226ac00a8013134a003c278800702de10e44d482d905ce294403a4029933e26ac05e8561002a004c001800b132a15fc02e8455005a080414b809304c2006a013c99f000602f414a820109320a0a010c99f002626ac3b78048802b267c00989ab000600540fe805c8017269c01389a70042267c4d28017027a05ac037806b0a0626ac00480990016268a010c021021a268a013c10d00bd00864cf8017026626ac2b08013001226944d480bb149e13d40708a65024217b200bc017134e019404380a50041008e02b81911262155a010c9ab002606d40a04017934e00463c08022801b267c4d389ab052a022401d84f10ece1ed40c682e30a6d002e02b80fa800f267c14a80890ac20b8c0574005885a10944314003800e003400180dd134d000e4cf800700ca009c0b68017001a008404089370002001401c80790016121c4a98b2513be1534042800309f601f425580110b9e27e44d082b101ea18644d3886b04321ddc32f8029088e19640d9402984fa294c05880b30779002e002800d000e0194000803900162c544d34017801a00140008039000e01944d280fd02ee028c58a89a6801b267c03c800502be0a8400084a7000e019400689a5027a0ee407e80df0b0a055c4588673006e063c0a2885e801b000400689a8800b268c0028007800e04344d34007933e001c4d589a3022a0a844d084f101120004004873d15c6) (q (ReplayFast.packedGroup 3 0x144cf800903ee0a5403b800f00ca004c00380c7098600144cf8003000e032c060800f00ca004c26c89a113522c4402d800d134d001e4cf8005000e003c0328013000607dc14a810f057200f40438005133e000c26c8077001202240fb82951602130c0214007801e267c00280650026068c1538009010e02240fb829509e2146c07989a715f2001c07189a8801f0004002899f0006002c26c89a1122a003c34a89a7001b00144cf800903ee166c14a8089007613c4435800d023604840638040801f002c002899f000613644d081f7052a157406580910cc2043c4d189a90572012a005c781134d001e4cf80c701dd) (ReplayFast.packedGroup 1 0x200144cf800309b2268400389ab00ca002c0048911134d002e4d1886102be13bc00c809b134d0026005815a800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008000000000080001000000000040060008010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008000000000080001000000000040060008010000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000000000080001000000000040060008010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 87, 101, 102, 114, 156, 175, 219, 231, 235, 250] 0x400088008000000000080001000000000040060008010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
