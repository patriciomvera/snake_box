import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15369f28e)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe619431843) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1857032aa)) (leaf 0x5b036)) (.fork (leaf 0x1ea1d432855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcdd94242)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1696cb594)) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x11d88a)) (.fork (leaf 0x15e2b45582b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xda19416825)) (.fork (leaf 0x15a2744680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdc5b124a)) (.fork (leaf 0x1822f45689d) (leaf 0x14267d284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 46 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 60 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 52 7 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15e6b5568)) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1a433827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb5d64234)) (.fork (leaf 0x1c629451883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2bd)) (leaf 0x1322240c809)) (.fork (leaf 0x2022043c871) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd55a3246)) (.fork (leaf 0x1822e45b839) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1776e75cc)) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc658523e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x20238440861)) (.fork (leaf 0x13e2744d81b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12781e)) (.fork (leaf 0x1d232463889) (leaf 0x14968b288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 49 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(start h 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 56 7 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 100 [99, 116, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x149862)) (leaf 0x1c23646b859)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x760d419823) (leaf 0xb1d5c2b6)) (.fork (leaf 0x14227c4e891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x18bf102ae)) (leaf 0x640a813024043084)) (.fork (leaf 0xfa1ec3983b) (leaf 0x131832))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd1d9c244)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1706d929e)) (leaf 0x1e23b4758ad)) (.fork (leaf 0xda1942682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xc2d7e23c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2744a815) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdf5b724c)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x145e84286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 62 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 54 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14c868)) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb9d6c236)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd8daa248)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e6f52a6)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21d439865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc9d8c240)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe3dc037e)) (.fork (leaf 0x1b633c658c3) (leaf 0x14d693524))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 58 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,⟨(up h 101 [103, 97, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1488e0)) (leaf 0x1b635c69893)) (.fork (leaf 0xe619c31823) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1378be)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1887092ac)) (leaf 0x79072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x122814)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x16ced229c)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21b43284d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1d62b45588b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdd5b324a)) (.fork (leaf 0x1822fc5d8af) (leaf 0x143856))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(inc h 61 6 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 53 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 7 (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x161ebc296)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb7d68236)) (.fork (leaf 0x16a2b4528a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xda1341680d)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x124818)) (.fork (leaf 0x1f22e45b839) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17aeee2a4)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc7d8830e)) (.fork (leaf 0x1de2c45788f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1762744d81b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe2dbe37a)) (.fork (leaf 0x1d6334658c3) (leaf 0x14585a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 57 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 4 (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15b6af292)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x11a804)) (.fork (leaf 0x1422744c821) (leaf 0x11de34270)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2b5)) (leaf 0x12620c09803)) (.fork (leaf 0x1021f43d85d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x123816)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x173ee02a0)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc4581300)) (.fork (leaf 0x1d62ec5588b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xda19426845)) (.fork (leaf 0x1422644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe05b924c)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x144858))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 48 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(start h 2 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x165ec4586)) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbcd722e2)) (.fork (leaf 0x16e2bc53827) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12589a)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x181efc2a8)) (leaf 0x7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xcbd9031e)) (.fork (leaf 0x1622bc56831) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1288a0)) (.fork (leaf 0x1d633c6588b) (leaf 0x15069928c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 51 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 59 7 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(up h 101 [103, 117, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1546a128e)) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac33863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x15687c)) (leaf 0x6a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xced96242)) (.fork (leaf 0x1622b448831) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14e8ec)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbfd782ee)) (.fork (leaf 0x1d62ec568ab) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xea1941a825)) (.fork (leaf 0x15e27c4788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdcdb224a)) (.fork (leaf 0x1fa2f45689d) (leaf 0x142e7e284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15eeb656a)) (leaf 0x1ba3544e85d)) (.fork (leaf 0xce18c23827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb6d66234)) (.fork (leaf 0x1c62cc51883) (leaf 0x1398c2)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x63e)) (leaf 0x19222424809)) (.fork (leaf 0x14622c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd5da4346)) (.fork (leaf 0x1722dc54839) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1528f4)) (leaf 0x1de3ac678af)) (.fork (leaf 0xf61cc31853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc758723e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1b62744d88b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe25bd24e)) (.fork (leaf 0x1d633c668cb) (leaf 0x149e8c288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(finish h)⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15a6ad292)) (leaf 0x1f23646b859)) (.fork (leaf 0x390360680ca18822024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1c22844f89d) (leaf 0x138840)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x18ff1862e)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfe1ec3983b) (leaf 0x105603262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd259d338)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1508f0)) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1b42682d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc357f2fc)) (.fork (leaf 0x1d62bc5582b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x20230440841)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xdfdb824c)) (.fork (leaf 0x17e2dc5789f) (leaf 0x146685286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 48 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 63 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 9 6 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1656c3298)) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbbd702de)) (.fork (leaf 0x1ca2b452825) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x11e23445883) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd9dac248)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1548f8)) (leaf 0x5)) (.fork (leaf 0xea1cc32855) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xcad8e240)) (.fork (leaf 0x1622bc568a9) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x115623444))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe45c1380)) (.fork (leaf 0x1d636c678cb) (leaf 0x1468dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 7 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 59 1 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 7 (by decide))⟩,⟨(up h 101 [103, 109, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1576a7290)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ca1a432825) (leaf 0x129822))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x15787e)) (leaf 0x610a212422843084)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd0d9a244)) (.fork (leaf 0x1762dc59893) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x14f8ee)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21b42682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x11e80c)) (.fork (leaf 0x1d62bc558a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12681c)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x145683286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 47 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1626bd296)) (leaf 0x1be36c6b89f)) (.fork (leaf 0xd219c32849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb8d6a236)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x13a2540e815)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd7da8248)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1538f6)) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x120810)) (.fork (leaf 0x1de2bc5588f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe35bf37c)) (.fork (leaf 0x1b63346588b) (leaf 0x14ce9228a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 50 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩,⟨(up h 101 [102, 109, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15deb4294)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1bc34867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb4d62234)) (.fork (leaf 0x15629451883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2b9)) (leaf 0x18620c21803)) (.fork (leaf 0x2022043f879) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd45a1246)) (.fork (leaf 0x1722dc5a839) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x176ee62a2)) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11f80e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4e89b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x148e8a288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(start h 4 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x168eca29a)) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbdd742e6)) (.fork (leaf 0x15e2b45588b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdbdb024a)) (.fork (leaf 0x17a2ec5683d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1558fa)) (leaf 0x4f01e)) (.fork (leaf 0xf21d432835) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x121892)) (.fork (leaf 0x1622bc48831) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da394568a5)) (.fork (leaf 0x14227c4d897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe65c5250)) (.fork (leaf 0x1d636c6588b) (leaf 0x14785e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 52 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 15 4 (by decide))⟩,⟨(up h 101 [109, 117, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x153ea028e)) (leaf 0x1ae35469893)) (.fork (leaf 0xe619431823) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11862926c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x185703604)) (leaf 0x5d03a)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xce595242)) (.fork (leaf 0x1622b454831) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14e86c)) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbf57723a)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b1360)) (.fork (leaf 0x17a2d45689d) (leaf 0x14267d4f8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 46 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 60 7 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15eeb6294)) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde19c31827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb6565234)) (.fork (leaf 0x1c629c51883) (leaf 0x139842)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2bf)) (leaf 0x15222414809)) (.fork (leaf 0x12622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd5da4246)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x152874)) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc6d8623e)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd219c32863)) (.fork (leaf 0x1b62744d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12789e)) (.fork (leaf 0x1b633c668cb) (leaf 0x14968b514))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 49 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(start h 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 101 [102, 103, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1498e2)) (leaf 0x1b235c64859)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x760d419813) (leaf 0xb255d2b8)) (.fork (leaf 0x1822844f89d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x18c7112ae)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd1d9c336)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x150870)) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1da1b43284d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc357f23c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619430))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdf5b736c)) (.fork (leaf 0x17e2ec5783f) (leaf 0x145e84506))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 62 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 9 5 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14c8e8)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21a433849) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba56d236)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13e25c0f817)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd95ab248)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x154878)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfa1d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xca58d240)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1422744d895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe45c124e)) (.fork (leaf 0x1d633c658c3) (leaf 0x14685c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 4 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 7 (by decide))⟩,⟨(up h 101 [103, 97, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x156ea6290)) (leaf 0x1b635c69853)) (.fork (leaf 0x1c61cc33863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac728e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x188f0a2ac)) (leaf 0x2102202402803004)) (.fork (leaf 0x1021e42c839) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x122894)) (.fork (leaf 0x1762dc598a3) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x14f86e)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xe21b43282d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc157b2f4)) (.fork (leaf 0x1762bc558a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1622b41882d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x134838))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdd5b3364)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x144e82286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(inc h 61 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x161ebc576)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21a433865) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb8569236)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124898)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x153876)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc8589310)) (.fork (leaf 0x1de2c45782f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e440879)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe35bf24e)) (.fork (leaf 0x1d636c668cb) (leaf 0x14c69128a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 50 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14a8e4)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb4561234)) (.fork (leaf 0x14227448821) (leaf 0x11e635270)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2b7)) (leaf 0x14620c11803)) (.fork (leaf 0x1021fc3d85f) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x123896)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1518f2)) (leaf 0x1da3ac668ad)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc4d82302)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xea1942a845)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x1448d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(start h 3 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x14d86a)) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbd5732e4)) (.fork (leaf 0x1762bc568ab) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1422741081d)) (.fork (leaf 0x15a2744688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdb5af24a)) (.fork (leaf 0x17a2ec5689d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x15587a)) (leaf 0x87)) (.fork (leaf 0xea1cc2a835) (leaf 0x130830))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x121812)) (.fork (leaf 0x1622bc54831) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe5dc4250)) (.fork (leaf 0x1d636c658c3) (leaf 0x150e9a28c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 60 0 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 3 (by decide))⟩,⟨(up h 101 [97, 109, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x148860)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe619c31843) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13783e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1568fc)) (leaf 0x6b056)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcf597242)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16c6d129c)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xda1ac2682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc05792f0)) (.fork (leaf 0x1762b45582b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb2362)) (.fork (leaf 0x17a2b44e83d) (leaf 0x142e7e4fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(pinD h 61 1 (by decide))⟩,(filled h 42 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 53 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 6 (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14b8e6)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11b806)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13a2340e80d)) (.fork (leaf 0x18622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd65a5348)) (.fork (leaf 0x1722dc4c839) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a6ed2a4)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xc758730c)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xf61cc35863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe2dbe24e)) (.fork (leaf 0x1b6334658c3) (leaf 0x149e8c516))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 57 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 6 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15aeae292)) (leaf 0x1b235c4c859)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb355f2bc)) (.fork (leaf 0x14227c4e821) (leaf 0x1388c0)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2b3)) (leaf 0x11620c05803)) (.fork (leaf 0xf61cc3583b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd2d9e33a)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1736df2a0)) (leaf 0x1da3ac728ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xc3d802fe)) (.fork (leaf 0x1d62ec558a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba15426845)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdfdb836e)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x146685508))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(start h 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 55 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x165ec4298)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbc5712e0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13623445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12581a)) (.fork (leaf 0x1822f45d89d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1816fb2a8)) (leaf 0x85)) (.fork (leaf 0xea1cc32835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcb58f240)) (.fork (leaf 0x1622bc56891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x128820)) (.fork (leaf 0x1b633c6588b) (leaf 0x14fe9828c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 59 6 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(up h 101 [103, 109, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x157ea8290)) (leaf 0x1b235c6a859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb155b2b4)) (.fork (leaf 0x14227c4e899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1578fe)) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd159b244)) (.fork (leaf 0x1762dc59833) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x16fed829e)) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1b43284d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11e88c)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14224447889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdedb624c)) (.fork (leaf 0x17e2ec5789f) (leaf 0x145683504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 62 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 54 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1626bd578)) (leaf 0x1be36c6b85f)) (.fork (leaf 0xd219c32829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb956b236)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xea1541a815)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd85a9248)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17def42a6)) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x120890)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe3dc024e)) (.fork (leaf 0x1d63346588b) (leaf 0x14d69328a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 50 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 58 6 (by decide))⟩,(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 6 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15e6b5294)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1a433847) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xb5563234)) (.fork (leaf 0x16629451883) (leaf 0x11f637270)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2bb)) (leaf 0x12222408809)) (.fork (leaf 0x2022043e879) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd4da2246)) (.fork (leaf 0x1822e45b8a9) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1776e72a2)) (leaf 0x1e23bc758af)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11f88e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba372)) (.fork (leaf 0x1c634c61883) (leaf 0x148e8a512))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 49 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(start h 5 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1696cb29a)) (leaf 0x1da39471865)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11d80a)) (.fork (leaf 0x1d62bc568ab) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7a0d416825)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdbdb035e)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x184f022aa)) (leaf 0x5602c)) (.fork (leaf 0xea1942a835) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (.fork (leaf 0x1822c4568a9) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac578ab)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe65c5388)) (.fork (leaf 0x1d636c6584b) (leaf 0x1478de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 52 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 4 (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 60 6 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 4 (by decide))⟩,⟨(up h 101 [109, 117, 37] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x13fc2264a0584d61222501c999122e00c44d94a01887210ec48a48d586be11fa49fc93f068e120a480c47d060a240446cc311123122fe0da88bf0432084446c88d5122d27fe1de816f08fd27f6257812693f704d4052812893f3042c02349f787e60fe448a49f5845a08bc48b49f380e201cc489490188fa0c14480830093e326640d748d1825604bc46889ef826e245a4f6c1fd088927ae22a83e9088d26f605389bc93d308bc053821693cf120c0bb80c71341272e14b89cb0776120a4f2c38d0716278e1f38914938b218c43289c508ce12124f0c3a3073e12524efc42f090d2776203848693b7105c209891893b309fc0ed49d78d021a5a4eac6cb02761b324e9c15f0905274623f836906da0d7a49ec853125e21524d7c9af127a11f24e7c7b30f8924b6403892d1011241e4378906939b0e6c24049cb852e120c16e833b136d24c64988878920f24c443b49bb83ee26ea486c90d120d27264e483069373120c0b084cf1371272627983089377122414389ba938f20c41188832938b218c1408864926321cc49888749383270423e49c388fa0bd417c830693830c0427c8302937f0cfc24183bb079e0b741d74907920e24524dec21509b6085a4ddc489021a09dc13649b982ba120a4dbc3cf075d26d622d833f08ca0f9422449b3837a13740dc49b192620a324d7c05b09020b5c24349ad890605dc0b249ab82ca120a4d4c2690911269e0ce819912252696108821911aa08b448b499f8342267a4d1c10702c926860b284d102c1267e0cf8912933b120414380590255266e0e981d1122526660e081c7122d265e44a88a492c7258c397499592c61cb24c9c9630e5526464b18728931f258c393493b927619124c6c93b0c85262e49d8640931324ec31f4987927618f249cc9390c6d261649c8634930724e43194981927218c24bfc9390c5d24de49b861892fb24dc30b497b926e18524bcc9370c2525de49b861092eb25743044973928a16ca4b8c9450b6125be4a285ae92db25142d6496b92a216424a5c94b0b0125a64a5857e929b25342b94941929a15c24abc56312ae25042aa496792ae15424b2c375065e0d8a4b1c72312421c9245fc1ad117e06d24b0c47f06c613c41b0495f8b12162c1688053090924f616a8486926f183448f860e927318ac3168339017612024a3c61b098618724a1c6470c9224fe067834108fd24ee31c89270c75252617480790905256e2fc85f7097617324aac5e10102178a4aec95d0be617842f1894f12ba254c4a285f312aa168c2d985c512ba25144a885f312aa17d42ec85db0b9a17042d8895b0b41253e2db84b90b7125562f185e10b3212cc2cd495d92ba25544a285b512a6169c4a785971296161c4a4893b127e250c4a38939126e228c4508516926f24dc2924939927214ca4a3c9470a79250e4a1854a927f24fc2ad493b927615aa4a4c9490af125564a2895312a2252c4a685c90b9616dc2dc85b30b4616942cc859b0b2616042b98955128224f42a985550a9e150c47e854092ab158c2ae855f010625524aec94512a625442ee85df0b9a25642e285b30b4a256e2c88589095a162a4acc5cd0b6e12d42dc495792ae14fc48d854092af24f42a1495585fe11f24a2c5a9124a16aa4a9c951129e16524a8c95112a625144a0893d0aca159c2af85530aaa153c2a188fb0a81254e4a6857492a3252c2c1494f929e25344a48576929f252c2c2494d8ada248c2b7494b8af624742be4949927625142b4493b927e24ec2ac493f928624fc2a44943928e250c29d4947928e2524450889f0a29252649b8522928f24e42984945927625042ab493b927e24ec2a3493f928624fc29c49439286251444f889d0a25251649b8520928724e42974941927624f42a2493b927e24ec29b493f927e250444e889b0a21250649b851e927f24e4296493d927614d449e893f1132225c286493f926e146a49ec9390a5124ee49d893d11362264287493d926e147249dc52b127311e4293493788ea146249ac00909de002a499c00909da002a498c00909d6002a497c00909d2002a496c00909c2002a495c00909aa002a494c005094a001a493c0050946001a492c0050942001a491c005093e001a490c001093a000a48fc0010936000a48ec0010932000a48dc001092e000a48cc47b08ee124248bc47908ea123a48ac47708f61232489c47508f2122a488c46f0015243e1f08006921b0f7c001490b864a000a484c3230005241e1908002920b0c7c0014903863a000a480c2d9000d23fe167800691fb0adc00148fb856a000a47cc0070566001247bc0070562001247ac007055e0012479c007055a0012478c00305560002477c00305520002476c003054e0002475c003054a0002474c00305460002473c0090542002a472c009053e002a471c009053a002a470c29b0011237e14c800891bb0a2c00448db83e6002246cc1970009235e061800491ab030400248d3817e0012468c0bd0009233e0348004919b019c00248cb80ca0012464c0630009231e0308004918b017c00248c380ba0012460c045000122fe0208004917b00fc00248bb807a001245cc01f000122de002801d000d22d6002801b000d22ce0028019000d22c60028017000d22be0028015000d22b60008013000522ae0008011000522a6000800f0005229e000800d0005) (q (ReplayFast.packedGroup 6 0x269c0104a2f86f603fc517497d92fa25ba4d7c97d0bce26bc50d85fe930f25f44c3896b0bd124f649e89c4953b24f454e49df93be2a72566c82f10712b2e4168838959320bc41b4ac7905a20da562c81910492b0e40c882295831fbc4b44abf8fae1f9a55ec7d50fcd2aee3eb87e495731f543f24ab78f661f1a55ac78f0f452ace3c887a295631e443d24aaf92f21dea4b1c6f312c52ab637a896295571b2436e4aa98d8e1b72553c6c90dbd2a9634f86b0944b28943474aa3944a1a324b7c5e7130d25f64be896f0b7d25f62dd85d2932f21f44cb497b90f6265a4c2c87d1101263643d888095432a8433b494d954219d2512caa1144a19e24c4c9890cbd2a86550894d131a26144bd897d0c4d2a864c48662953f2624330499790fe265a498c8711261271643089c4953b217c4e24a3f90ba28fa49ec8411279277e41f893c928320f44a049698ff625a24afc7f912bd24b63fb892d13be2002496c92d10152a6e3d48a998f2e28ae3c08a17943a1db24bcc73f12f1260639e898093071cec4c14a1f8e6e262a50ec98f143a287c39a8a170e89287e50f8752943b28743b049638e0a258a4cac7031329264e380899294431bf44c8498f952e263c51086fb14561c2a510ca210e312a5e3728a958d9e2a4e35c8a918d46288e34a89678cfe25de335897f928619624c3c5fd135d250e50d8943130e25fc30f85fb12ed250e4a1864a943717944b5c5bb0b9d25b62a7896c943315344b64997932e28644b5888a943328644494997932e286c4b5888894372864448493d927a214450d8848927b24f442c49419282213c50d8846928324f442b496992d2277c4024969925a203a4afc95f13be200a4afc92d101925e64bc895f142e1d324afca1f0eb525e650e8768930326044bc8a170e9525e650f8758930328743b349839306260450b87489303287c3ab4983943a1d924c5c98b1306285c3a34983943e1d524c5ca1d0ec5258e4b1898b14561c4a4c5ca210e4126564ca898b14561c424c5ca210e3d264e4c9898b14561c3a4c5ca210e3926464c8898b14561c324c5ca210e3526264c4898b12f6188c4c149899286193a4d7c9af131226044bc8620935f250c326496d92da26bc4af89691282259c5114a8f8fea1fcc54787f303de1fd2547c41f09092346468848093f3247402c89f8951b05ac0558126941b11fc1bb8a0c93f711fc22b833506c527f609a80a513fa27ea505c91b141526f611789bc9517247c06880b5013525964b2847e951311fc07384bf01d12a1e244826f09a209a2492c92500d52a161cc848095070e5c2404a81872a120253fc36508fd29f60ed848494f70ec42414a79875a120a53bc40d090d2486490818094eb247c04d4a7383ba1212538c1df090929be0f0848494db24740234a6b92360082497c92f04c529a6076847e94cf039c23f4a659246010a531c0e308fd2986075847e94bf247c1934a5d825a120252dc12f09012966495817e94af04c42404a5586c611fa529c35d08fd24ce4998470926b24d42394a518766120a527c267091129360b18482934326842414a4b860e11f2524c30b08f9291e180847c929f0ebc2414a278756120a51ec233046a124a4bdc97b147a18044ad85f70bf2180c18b847d0bc6179c2e88a270b6e25242dc494b8b6e0bbc2dc4a3d947a252c2f185e1129e252c2f08a3d148e289c2e985bb12da26bc4af89691282288c4b3854d094e153a4a7c5cd0ba2253c5134a478b6e01bc2dc4a458fb2276c3ed4a4381ca11fa520c67b06f219f2511ca230ac1252e4a585ea938b27144344a3f938a219a51ec94b0bd9257e4af858c935f26bc2ce4a3b909609844264a3984ba095c2494a378f2607243ca4a358d960e743664a338fb2103c3ed4a318d960e843664a2f86fa041448c8a2d9252245a515c70912a21c1a514c6d90db61b2c36686bf09a61ada4abc393090125d617683aa92ab063413f821092b306241168214928b063413a821092a70d0c1a4891492a30f4c241817502f612041ed847c92bb0b4c1804971819a274a4b9c1e5081e121249bc35706b2245249cc91b057124ee1a9834d1229251e2838418944b28944a3893b127225f4314893712e625c44ae895112a6251430485f70c1616dc4ac89550b7217e4179858a92ab16442d289550b7216dc2fc85f70b32166c03f82fd08f925562d985a10b62171c2ec89550bdd25c64b885c112ea256c2ea497392ea256c4b985d90be2257430549479286194a512c6670cca289432a89470cad28964be8625130a26344a6c9430ca125f64be894d129617c451289730bb52536303894b0bd617842f186050bf212f42fb494b944a175c2ea8959144f25bc2de4a2592de25c42e1496f92de2894513894b129a288c4ab4a2792be163a512c9af0b3d288e511847d0abe0b342ae4a238aba00ec2af4a218e2a24ac38b4a1f8e9e24a43a84a1d8eba0ffc3af49df8ffe277c3fe4a1b9086094c42249c5938a219413c8862938b2714244496b910a24cc4434a19911a24d4447497392e2171c4b989af12a6168a4b8c9711432257c4b54a19935e16824a1c6471286120c1ad8648942f1d0c0ca8740942b04ac2404a1383ea2692508c6cb02961b324d7c599135e166a507c5f70bf20c6c18c8918941b0af41b24a0b85b60aec15c4a09839e073448b4a07888e) (ReplayFast.packedGroup 6 0x124a5c9c91713de013c46388cd11862492583c657145611fc3428687160e19a454d4b9192760dca52ac47f06ea0cc452a4b8f824e2d5c46b899892f30b3401d847c941723b450549f793ee2d3a4e0c47d086a2702553c4af0251282e4a98a0a93a7120c4e984b714992aae5558aa70d961b3436186b709a61ad24c1c0a315152cee23e85e1129625f24b4c9691675264e4c98982929b25343444a1995421a2a59dcb3b14312bce59d88209303260457989790ef92e364c08778971726043bb4b8992920b8423e4b87890e11b41448480970b05bc1e3847e96f728045bd4acf890a09fc567490191e6240256dc0c515b52d461038b5096930b145a44a2b92da28aa5bbc25316ed2c96592848097070ff41fd89149703093c124849296ff122414b8a4e92bf1fb44af4b7d806e29aa5bdc91512760cdc1c48b7496f3092c5bbc22904312dd61968a5e966b0b1459a4b7388da11a454381f709112dc603a807712252b0e5008a06951f2a3c5614b6f92fe25dc4eb8b070cd12d965b2848714661212462c09f1335230e46188c502492db61f883f716cd24b63ee8b3d967a1fac49648d1890622d4457894f14f2254428288d100ae12025b5c3bb16c1296e45a88af090227bc02b8a5a919b232c4678124918f231c4668124961f0ddc5874b69868a0eec1da8b67871a0e2c48a4b658fb207a43ed4b638bf217dc0478b2f08f927fe24189ff16c3253c2828a7895eb1f4457a895e96bf1e4c26f879496bb102c24349e387da278a534c47f14d212a45304a518906289c27d8a5096b70324065891296b324ec2224b57824223240934aef89021ad451a86bf0da92cb623f82bf16592c7e55786ef156a26544e7898115721ddc547878b15861e7c56387b113be1f0449887d1163e1f8448387ed147e257c4a08b3b15dd2d5607b80ee93df04d44f74b53880a102448a4a318d961b3451883a909292d460e88921830606644904a298db628a435a86be9393272423e4b4f85922d3619e82bb12712d2e4ad8b0312312d2619e8a0a936f26dc2414b478362135c0d74b458202040c2494a5d9676207a538c4d714e127c60cd89f094af120452b84b114b92d0e05182109683029c117821a967f19ec33e80ff020a245a46cc30f11b12a4e1f18a9f88421062560c187036926360c4820e936f0bb44db4a3b94762632547ca8f158124b6547892c92db25b454f4a2195e628824c1caf313052c864b68b2115261bb24c0caf313012abe5798aae929b25b44a6498992da26224a1cb2112da250a550c96d154128765908af312da28743e5498b92da2c844c54a9192da2c845484a99964225b454c4ac5964225b454986e692ef25b4590897692ff25b4590897e930f25b4590898692fb25b4590897c92cf25b459089670d812a965518aa493bf28ec4ef493d947624f254eca3b1539250651d8940943328645624ac394322b0a4afca8f12bd25a654787f112d12cf650c88149677286440b48bd816e29d2521ca43117a298259cc0d101aa244a59bc91713ea06241094b3585b60d4c49c4b3393aa1b6246ac44f08a61252480c47d11ea0b0c4804a0d88fe283415e837711a929fe23f8a7f11ab13f446a4b318d9605243664b2f8bf20c5c2fb4b2d8786294a595cb2112da25fc52089d69653070c0e28492964f26640c881be944b28dc3ce4b1d926228fc4838b1e964b2a042808956954725b45518b250cd22c8c58e8a24964b25345124b23960e195250cc81115ba204a4b6c61b015a1872590cb2112da0b0450c4b2188fe2864014896c963f220c4cb4b1d93122a8258dca410cad2ba6241806d15d12c6648a893b11f70bac162893891fb23f447d8a4691ff292c47f8a46962f008c0168a6a962b120c06b817713712c4e0c2892183262482588c1ef084a12124e0c47d05a62702587c375123126be4e3883492b71b2c1d286cc92fb25f44ad89ae961b1e74585c7730f0d2c2633d83830cf92c1e33d80fb0cf92c1635086a896071b2c1d386cc960302ac10b4aff82e205e45754afd8222044c4894afb8cf60dec33e4aeb84562baa57cc0fd125d2bde3e887e095eb1f843f64af38e62063c3994af188a2116424a4aef903e25ee414883492e725cc48b498d93be25044988a3f131a241c4bd4ae995d2120a576c46312692bae114849295d305b44f34ae788fa10d423e82d30596291a572c489022a09ec5274ae387762b8a52dca5d098e296a571c33b07692b861a7834b12292b7e0fd81f912252b7621e820b09112b6e04f80b514e92b660d784d903652a2623f80f7004e2a2256bc0ab04a206344aa84e3041d2b56242827b009a29f2569c209040e244a568c0f301ee245a567c05114f9271620f81ef090925ae241834f05e2289a50dc7b90f9d25be3dc87ca94471e643d54a978ede1e0a50fc76f0f1128865108a1e93231b44373498f8da21bb24c5c9670d752a5635286ba942f1a94360497792ee1a5a4a1c9430ce528ae32d86729533250c3364a9b8cb619b250eca1d15361eea50eca1d15321eb250eca1d14561e6a50eca1d142e1e1250eca1d152a262c4c78738943b28743b84a95952a264454b86fe952b2a4c54a86e895272a4454986d29523259c54886bc92cf259c51186a692cf25dc4b3869892ef25fc4bb868292ff250c4bf866e9287261c4a1865c923722a4453891b006a))) (q (q (ReplayFast.packedGroup 6 0x19a432b85cd130e2a6c6064bbb97760482606cc0d152a2b324b8c483019a25c425b8a4c986b2bec46c4aef95de2fda619c4e5149d2b365e1895b16622b342fc85f7141e02544948bcc986325f454d4ab78f1626063cf8be695fb1f244b74a9d97d22f0c50f49c188fa0b2c1ea89c094d729ac4894c178d421aa450b8c16949311ac5244bd98d422a445e188d71589267608d899c972f0e1c5cb4bb3976604f4594499d890205f44ce4a118d961b345088bd8959b195c23f8bc3158a2c0c517ca2f0cf5302e0648c0a95e72bcc41489c7106a2b3454e4a8b823a22ac54548ad915a229c57e498383f604444c14aad955a26024b1c96313012abe5568aae930b258c5574931926226125f1cbe3156d30be5f187c297cf2f8c3e0494d929a2f9a50cca1917cd2656378899497cb1a1c5f24bcf95462f3a510ca2109112c665c18b1898170424605497592ea120a4fbc8eb13ed282e4748a0a96eb0e245ba4aed87ba2bb25cdc2531735308e6118bdc97472e8c5ee491b8196246a510c27b13362a1a4fcc04d13f12fd602a8bf4985730ac59e4ac5958a2882616c6d5131d308e6118ba298571f744c9c7c90f99240623e88f512012c865908992985327f413d8b92984f0b8c1728914949b120c0b58115149930964eb8a16960f2c1c5f24bd195d62f425f5c35117d5308e60e86d497230f545c84bd197a2307a610c5f9012a17da5bdc3fd07f62dea60fc2190982084a48dc0771235288e2fb80971445307651a86b6932326445104bd3804e2f4a60dc025036130661fa8c1092eb0f344ba4bcb95e620a24c8cc01132130362e68657181a275c4948bca95d31dac3bf8a37152d2cee59d898715d217324d1c17313452f7e608844904a62f7a60bcbdd13aa1b525c8c337172126ae0b889aa982b1bbc4ca4be183ee27d45f04c138d0a2f92608c4490a161112607ca011276112a606c5cd0cae11fc4eb894b15f6283a5efc1f717bd302e04f88bc951b09445464a2f945e19f2604c25117c12fa63ce8be8980f2a6c4eb4c05824612fc0924c0393ae1aaa5d3cba7089130064eb8a9497ff1e745f487bc944b28945f44b4b979a24a45a54bdd8d562f725fecbc9021a04542408bfb89062e5e1e58b9697f324a45074bf194ba216c5f84bdd8d6a2bbc35f8bdc97ef1bac4c94bf5809229b25f9c027038e06c25f8c829106a2a764a08a9c944702642494b0d961a2fa251dc1b5095206ca4bdcac714ba25ec51d4b4384ee2d0a54bca97144529d60518a7494f3045453c4bef88fe0cfc22b8a5497db12541e48b1c93ef23a44fb4beb87960ed250ec483068a29e2483c669120d2dbe5d08a56961b1dfc3b58a3716192dd61a6833716e9241e54c8906963f0b2449c490793ae2c6c4a54a258efe1dd43c38a24949310dc49a4bcd8d962f34366490191b2240416184f5149129ae0118a6a947f28fc4834bd184e209cc2494bbb970a05ac53c4bcb97962eea5e7cbcf17a22c7a4a5cbcb12962dba595cbcb12962caa51dcbd11475288e5e78a229643252c5e58b20956f2f3c55b49cf979e273a4a1c94b12852a865e7894b17962a8450e498b92962f2c4c54a9192962f2c5484a9992962a62562c94b17962b124bbc94b179625da4bfc94b12fd25f64a5897c93af2f2c4eb49679796252c4b34aa597962a92551cbcb15461a7c359493197a224c2483cbd1120d2fa65e787ae97cf2f2c34e4be597961a6a5f1cbcf0f612f860558277043529ae0158a6a9237009448d4bdf815609dc1084b1d85ce0ed254ecbd1153a2c7246bc9d50d6929a623f80a514d2235c093492b9256124a5eec6d70d422a525edc43107ea10625ecc1410925263e4c7899297af094c2234bd5815e027453a4bd384a206aa5d4c0ab17512d7e5af877e97a321ac5c3886c979f2d743d34a298d8a28a25e6c149028a245a5e5c69117921a4a599c4810d6e1b0c5994bc9822e120c1c7810f09012f1e01381c7168d27c601389f0978b297441449ef93fa27ba5e1c99114412f060118b46977b06345de4bbf858200a423f4bbd84ea08625a7c2e507ee2d3a4f7c9ef122e013c0944bbb9296290423f8b3f16c62dba5dcc1ff04ee2c02576c43315d92ec61738bb09293252c23e85e1165e25fa4c3c987129716dc2dc894b129211f25d1c6ab0d7e2e8a5dbcb8b0f152c061228b00976b0fa41f789149767266409f8b28930f261c4be8b2f0bc52ec61dd894e931b009423f82c114fd2a2e5698a8a94bf0d5c52f4971890605ac241811512e125660c48959098a0862504c79314121e52530c9930daa1baa4d1c48302d6268a4a2c1f712892a3623f816b01562a345218a6116ae235c4fa898d122d29be0508210919729f44658a6e93272a844c94a21954228824cacaa113292ab65508aac92c72a844b14baf84ea07dc10c4b5988ca2d624f2c3ed13c92c7e55086af15561b0c4b18b05163d2eb605c822695fb02ac0b58afd009a04825c8c8f111de0b2c5c84b7588762dd25d5c0a9045e085a582c6d9145228d45824ba984fe04825d3c253087e2b741084ba58cf60e1433e4ba393aa1b52573cae707aa11f248cc92912312e8609c813309252e7e24081350166295a5cec1bf095606ea5cdc261046e112a550c6f9170a1bda50cca1915422e643384aa195421a225ccc67b0cfa13343344b9786a229425cac0f901ea) (ReplayFast.packedGroup 6 0x1aa43508c6f1746178c59a82c507aa0b4c460c2f7061928f6640840917052e8e551898712da19a43388c230d5e2aac3618b05182a2ab43bf8a37156a1dac5c5878b0f3e2f8c4e2841d0f6e24845868bf71746241c2fc85f716c6308404c8097122e061c51e8c0892432f9c3e88abf0f7a1f3462c8bd312be25cc4b4892d15e523fe5c48509153d2b9e1f58c8093ef120c576848904f6121c104891f022a2e2423283f516ba2dfc5a9835313ee30444aa847e95db2bb42434c5787d6315a576c48309122bb45a88b7095db12240fb8b5d171211f42168a9f0ed610043db87e918d217344c3896d0bc22cbc4a18c23091209ec2418115104e253442d86e3150e31545bf8a4f170e120435a883b029a2bb43e483d515ce0b4c4ae88ff14961dfc4e482c5146e0c4c490891d11822d4c53888f1069a0cdc5928a8112ae049448283a50752291446c89db14ee243c4198bcf10362ea446a896106d2303a490c47d08021edc244894d154631a42e6898712da1784597894318461abc55586e3171210b454f876b130a09ec241811518aa1204573877f146e2ad44e786b50d862c1460a8b8b0f161e7c5f38a870f921f4455f82d313920c5c490895d058a25e41ea88ff149e0a440a8814d16fe20ec1418285170e1fa442d89a7122622e44ec81eb16a60cdc5928a810d421aa435f89f3130e25b44a18c23182e1b5459589070d962d2c32a8b95189a29924f9cbf7161a1ef43e68c5912be25a45798b3d0fba1f6452281d913e52766244848304f62a1c08a8a4f052231542408283050a27640278ad913322ca46268c5314b231bc4698b8e99172dd45a94c89880a24ea4f9c3a5024931a6244827b090601cc03e807b090e1004634848300e6122413d8071090e01b456981151712247c4f9847d085a25741628b5293e712045ae8c5498d3266c63489f298df121c23e842d12ba0b145ba8b5292bb11f41ea895c954f02b45538c6e92b70ffc0cd8c1092571f643ed81e31256256a58ec3bb068a2c72529c0ad013e294a643c41d08062e0c6404c8588021212492cb6717d5317e62f847e964f1f640f187da97af2b7411c8bd6989f266412f8c4f164d23261e68b68919b1214466804f11922492641c45f089e112a525c47d062a109c5254c818a12106263dc33306cd31de63b8c7b03ee122263fc95b0fb531f60e081c7172531ee2038486948702ac5214c7798ee12140ad815518f6122413a8b5d149d31ee203848698f3090c12d824096ab009c5aa4c778802121a4a3c3f5128d24e61fe893898eb028c45e4b3b848e066c5e34bd3831a2f4a4b8c483052e25c24c4c8b5116e066c4cc819104b22e724a6ca19129a26244b6866916761952583c47d05a610b41e682ed1495248e522892312e529b6025805514d931ae4de8c6a96032d5c5804a85891209d40fb8c54964f2c9c48b4afd967a2bf43ef48fd85a623f2619c4891866281253ac1f718d7245c4fa8c6a95bf2b7c53a494b82fa00e40784b17962e244a483c987120d2cae595894b08fd314e5d584d918a5259e4ea8b030901272623e82df085a27224a6c94d0cf628644c486570caa132c33e4c1d983a275a481c905120525de4bb896698cf23c46334c5185ba3142621c209188524061c38900972f2e5c24149cd890227345424b6196c2120a524c3d914912a2e4548a8a92e725cc3ec4c45988a2c1a639c8cd009e29c2638c8b3115e2cfa4aac0ab04a2255262fc3bb18bd31a66348484924f249c5224907920e301a499c3c512652766242818d13b131be056832d024d31b6026810b0241319e23f895308b6319a635c18b183d25ce3ed8b6512e52b3e242818d159d31a60c18a7c98cf0ca45964c65848e2d1a4a3c2ed0862251a631c94f0a06289a630c47f07760cec5064c5f88fe0cec52a4c5d9332313462dc04f180931664c987e298af11545034c23982629045834c078cd211fc32a8a41180d256e208841509292f4e0e38bd29317262c4ad8bc2934b245c0c489a494e71f7c59e4bc1933e2f0448948cf880e121a5ddcb9f122e26640c88b9c93e3091c45788b113e1240e05689031775232646488ce917f232c45f4c5598aa12225bec913134e2ce45be4a71890a29c453948cf890a233c5388c22931f1aa459986c516092a7e1f58a9e9847233c4648a7292cf261c4b6867118261aac4b38c2313ad235e22b84469643122413b81f7149d30765488c1c958b1adc5624b0183ea27d4580492f839624ba59fcb3f148211fa579c82715e5275e4c3896d0ce2304c54d89d7182e1a845488b2111ae263a62ac2871351314e054822f042526c613e89b098a30f3c5714a79979229e2626c1c1038e31325d9c1f1174131366268bb2989f00cc0dc4c4d828e050c48b4c4b890205f46234adb82322b6a624c0b101e1291e4bc8039148d311e2408287017228525d6c287175931165158a411825310e0698119016a29d2620c6d513292ade5c58ab69873261c61c4c3f926e306261ec79f17c530ee5e18a3517b1262e5ec898b146a2f0a61cca2b18252e9e5d38444986f2dec6084a4d9606265e5988a2e9837067460d490187960d444804935885611ac1eb8934981b11f42f18c0c926324c44cb490187722c72511ca230bf130764c78c1d164123ce479890092b7256c5074acd971a1e2a4e6c4f71399303635a84810d42)) (q (ReplayFast.packedGroup 6 0x2a8c55549df90b6277a51fc85b147d232e4658484944f289c24148e591ca238a461c8c3118e23325d8cbb1090523a647488eb11d92cae5158b2a98eb07ec63a4a2b930e28aa609ca4f1245250e4a18c129577273c55d4add948a0dfc56e499d890202e44ce491986ae0d645a94ba5952a30b2584cb09174a24624f5c43913d52d7e5588b5f185d26962fc831b0bed2eae13b8bab134923860fb818d04a209d45a04bab84ee2eaa527c6cd149e1b2a59fc8af1162282248cc919167d25ee4af885b12f5295e6128ac094072fa46174b9d81222992635c3eb1589232e4658c6a926f281449b4add95ba29125cdcacd178d2f5e3ec81e70fb52f9e3b98be695bb0e0463f4be7983a2f9a5f2c45d08a21122537c20314dd30fe3348c3f15322f924c8c4810d6e27544c84bc7946e2602560c9d514c131f63508c7293fb0a14141849293db03dc0198a64926f2e4c350898e91cf1dcc4734c67952a30045b18a2e97eb01d40898bf497c730f45af8be29167261c459865698b704dc62d4c3f8cd230fa5f3c98117ce2d7e5af8786948711fc0b58a4297332d745024be598062c6c5154987930e304c5f28b99153527a64f489a498e730945308bf71853275461449e393c62b12467c287021a233a631ca9b180130a635a8c009863120435b89d50d7e31024bec97d18262f945cc8c30987f30fc3388be51166195c6184c3988fe19545208c38954b2a9461449639546285c5558b9312c5289e2428a27129e318c5e48b8518e5250e61f894297cf1e845f34c2f8f4230ba5f1c7a117c52ac63cf8c2e971b2e345584c1d971a1e325c5cb8b1561239e5c5878c932b1b5c4ca4bf78dae2fda50cca190d59285e50c86ae954728645514b2b9656285a54acb2b152928ae59586aa930f261c515496d930e25b24bec97d1455238e47188e692ef25dc60e4ba19742120a553c32d154d31d60848c7492671164211893291df23bc6334c29955630a24b1cc1512c530a6614896294170fe45054c3f92fa25b2505c2c7141522d624086b713aa23fa5c9c4810d6a28d447f4c3b85ce321a548ca9118752b1621082e71901296e52d8c4e9687080c5a14c3b98762b12516cb63184228b45074ae58912266c5724b25964a1202502c48904ee07dc0868c54919f09ec4678a04959f12140f68ace92bb11f4216895c928f244c0128b7c91f7120c1a28b6a98f3066c06b8c7896d7120c1738b6a93f301d44fc4a4f874a04ec240496188fe115c4b049b19362293c47d8947090923ee4d8848709f623ec24089b1149e11942438b93116a0ffc2048405187e24dc4f68954916b09444d884fb149e12041dc88b5091204345c2827b13fa31f456048b596222f6a5c9c489021a0a1c5c94a4f890226c41dc84870912043427d8b85149e1004242827b13fa22d463e828715ae23ec5ae84050812315449b8209178e2b742408255049a2f5c5cd83ff173a06441128a0314ae23845d94bc7978e269c4ad805913f20984044808b010e06dc1128a14978f1204143810d04f627f463e88b515822f1c0f588df17760974111825716dd293e243840b090226c41dc8487080212245c2848509f623ec527810d13fa09ec63e80ab04a20634100820318da306c48948fb885a2a7a642c77f146e2ad24d8c487080212144d88b51091126c62448481080212142418173170a26c464282fb11f6247c5a949b196e226845ad8b5d13f13216244848105be120c48d8c8108122d74200848515da27e458c4a4f89120434527827b190a121a5d0c0c7135923ee1a983fd11f522ce3348a41116530a64c78c1497271004205848504f6281650284e71351297e1c58a5e916b22bc45a8b92920f241c54a4a75876e0efc24a4927924e25ca63fcc7f0fb12ace203848695ab12140e98ad495b7082456d4ab195622acc5af878a9537261c54d48b38ce2304a45bc8b5116e22cc13a8a7495832d1c56080271851239e4738ba1136129ee24183cd14f523f623283f508912c665c1891f16a2244a476c8ed08fa0f5458c842d11f9301e2118c80988b0dc45a64bd588ca3062592c3d505a62c9247fc6c30db127de22b837512c131a66108b4a95db120c244827b022a2bb40ab8b5d18652bb65768487123e31a41fe8b5298d32bb46348983090531a663485cd130e2e242418aed13ee122424388ff17aa19546228209022a1b8c603894d161a2fdc63a8bdc929b27dc2418aed0912121c47f8a370efe1dac371894d154631a42e6898717122f5432a8c450d5e2aac4c28ab5190210743db89cf180e1aac5148c1517161e2c3cf842308fe0cfc3f48b5d17ce22ac244827b11521f243e88abf0f7a31644af89690f9a0454104848710b62a1c5bf8a4f050a0a0c41d829115e6028c56f818d174e2cf4110846308be1f7410d82491255280650088d697ab28dc3b5877f0906122413d87c9090e082448f87e9130e25b408a894d1546216c3718c0b02d6027c56d80c917aa120435a86690ce2308c3578aab0d862c1460a8aad12aa2e2c55a878b0f3e2f8c4e28489090605ac3f48115129a216c371842d08fa178c4b889d310760a4414a8ba3190210245c149c588021edc51e89c50836108c49d8a3d138a0ffc1fe8c8b16ae26640c68a3a92772d745438b7f149e10142048b53050a20ec148893b12423044586846308be2fdc51886d50d7e) (ReplayFast.packedGroup 6 0x2d4c2434a258bc611f4512876b0b9a25b435089e3143222cc4c78aaf08fe2904334865515361aa46128c291716279424481f7138e269451b881b09061b8c14b8c73067e1dcc47e8c1d04a630f447a8bd9143e2fa4617848710761fa420087b70f7a209c4a14a0f941e2b5c2428401090d283e4d289e509122894507876b0b9a25b435089e3143222cc4c78aaf146e1dfc55a86a90cd211fc32a8a41153630946148bb7187a275c4c58c730dc631441c5838d17062d245a9848693171dfc3b58bb7161a2ac424387e91076271c40d84010f6e1ef43e4882717e1275e4f2848917fa09dc0fb89d70d6a2d7462a49d7890e289451b877f0ed61a842e6896d143222cc4c7847f148219a432a8a9b0d5230946148bb71802275c4c589e3155e2ad461e89a513ca122450787c91076271c40d87e917d61edc4138ac8931728944d289e50912283c5fe883b13161ad455084869317289451b877f0ed61a842e6896d143222cc4c7847f148219a432a8a9b0d5230946148bb70dc631cc5868ab113ca12244d287e913c62abc55a8c3d141e20ec13b81f718a6262c3df84870efe1f246094aa195422794244828704ee07dc62a8a25146e1dfc3b586a10b9a25b450c88b3131e11fc52086690caa2a6c3548c2518522edc3718c73161a2ac44d284830fd20a542f1847d13c62abc55a8c3d10361f2455e8a8f152e1edc51981d715ee257c471881d125a1f343df8ae917b217e42fb8b63184223d404c809713ea23945c04aa18f6a1f2454bc81b13ca1fa45128a370ed617344b686a113c62864459898f155e1dfc55a847f148219a432a8a9b0d5230946148bb7187a1b8c6398b0d15622af454785e308fa1ef43e68aa912be238c40e892d14e6249c54b896e9827178c23e881b157a1f345478aa912be238c40e892d18262a82507c2770336090c14b8293051e120c1a882e7141e0f2c4ff847f14a202ac5dc8bc904562c044f881c7004e298c5a288bb11b626ca4ebc5e308fa17346168c6913ad2796203848693c728645554a25890e28946358482958b120c1e58ac513c6279447b4b0181562c02512ca25153e10b42434a25944a2a345ae8a04951b121c5468355190e289424483eb04ee25ec23f890708ca10045ef8485030a319a483c9a5144a321c4bd847f151a1f2424085e308fa1ad44838afb0b9a25b43508a191166263c5558aad171a05643718c0d0eea30745f187e91076265c5af8a9114662c0a548c7c9138e206c3db87bd104e2fc2633c8ad16b52a364bd8a250912045413b8a8c944b101c2434a8d951a11fa5e3c35506a2268a581c5cd12da1a8450c88b3154a263c60a8c850efe178c23e881b15322b345818ab9151e29744af8af717362b5c3da497b92f61004243497b890a2b5c3db8c87136a1dfc52085e308fa20ec4e3881b0d42173445986a912da28644c78aab0cd2195454d8c2518522ab464289cf12f6121c3e487e918d61b8c4138c73159a2f1c55e8bf1151e1ef452e8a2512be2f644938af692f7101c2434c87890e269414b84070911262e2f1898b08f92a6635085cd11661aa435a86bf15321202550c5cd125a29cc4938aa097d70eec1738beb0716321a54bcbd915d1262e4c58a37152d2a665fb8a9918c5265e3bf8787132d26964d2848904ee2ff45ae8c32956f2adc4bd49bb93761222631c66918c52c6e33485cd08fe195c54d8b1a932f28dc5f449a5880e121a56bc27f15ad293635088b30d5219a423f865715362932581ca371879262e35085cd153630044c54afb8d42178c23f86b50cd2173432b8a9b163611f445986a90d7e12046168afb160626944cb4afb8d42195c23f86690b9a2a6c57d88b30d521afc6168b3118cd2c6e6008b1b15f52a6635085cd11661aa435a86bf0cd22a62483c6a10b9a22cc35486bf12da28644c78c41132a31a44834c29988230a44ca4ac18bc631cc56085f90bee2d8c18c8a2e98c711fc32a8a4118c52a6654c8a4c9347268c2414a9995322984634c9a518d123d65b18c211755262e4c588f5152125ae1e5896b08520b9c5b6838d071610642028b5315c22c7c17d8b6092d725ac528834b16a5283e19d8b6a91ef0d2c5284afb8b9a2bec6004c678d42173445986a90d7e319c47b88f912ce283a633c6a111661aa435f8669153628bc6338976941f283c5d2497792ee31a461648cd988226545818a2f1801295e24089d50d6e1a842e6899117862bee57d8a9518ce23e450749978d4219a4616899712ed2b765228add06622582493cc21134a249a560ca4d1582295c58d8b2a933f115c19f844a917f283c54a4b43890a06341218b4303fe09fc6408b5d162222fc56a899e95832b045264a0798422f32548c6a1178631a45484a4d8d6a1afc2408a61149a31ca459c96d11652ed622d8bb5140d299e1268a66927b20ec4a04ac98ed62f9c5644a9f85be2a7a4d7c40716ba2a12524c4611491238e40d88e295eb2bd452e4c4995ee2a3c4af8a5d9036209c4e38a5c93d309444f44ac9961a2b22568cad11892245a471c8e3135e250451f893d1261231e51f893095931ef45f84b1383462c4a4a1c7c917e32af43e68a8f15522fc2591c97d1646250a5f8cac712be2fc24bdcab915ee2a3c4bd4a5d94ba2fc249ec93d138e297652e8ac891c729744154aa98fa61f8a55ec7d115792a8e5518aa89557)))) (q (q (ReplayFast.packedGroup 6 0x17e42fb8b63063228ba57ec42107d62bf46404aa995ee1f344af8969125b24b45e58acb13be24c451f8941138e20d257ec2e31585286e50d8afc9327264c5544a0f8f922af25fccbf908fe121c2008ad709092fe65fc8489141e045424183bb17920b9c50e4a0f890e283c59b8bf9140a1ad45ac8b55091209dc0fb8c53103617344b686a113c61fa42148b2105be0b4c5128a9316ba2f6c24287b714160fd4524840911f61dac5a18b73080a106c2118ad716a6232447f8aaf10761f244a986551212242c3718be5130e2a0c60a8a310d5227845c586bf1246273c5308ab917ce3122590cb3717f22d642028b210dc60eec1738b4f12492c865fc8489141e2d6423e8b210802121413b81f711f6209c50286b5140e17344b686a113c62b5c32a897d155a0a5c41d87b70f92178c3f48c53138e206c45f8b8d139e2fc459b8bf916b2122459088fb052e26d25f8c76b0ee62f9c55e8bf1151e1ef452e895f15ee2d94493892314122a545278a9c96432fe45ae8b2096b31204502cb5d14092d562438b3717f20fd42448b55081223ec202829716b12d565ae8b2091ff25b43508a19131e23fc4c38655015609440b580c716a923fe4b686a11432263c47f898716622f3432a89f504a225625fcc407090d281e2f1847d0b9a25b43508a19131e23fc5038b23149e2fe259bcb370802121a5b3c481122a2d9c19b89cc966f2cdc2e6896d0d4228642428ad70caa261c4c786a908fe310c59f8c710f6e1dfc40d87e9116224fc4dd88b10fd2283c12f8c43038e2be459b848903ee00cc4ee85cd12da1a8450c848515ae19544c3898f0d52063459f87b70efe260c06b80d516721f2441d8ae514422b54148829502b20a1c0f58a110dc61ad45528c150d7e2ad453089cf138e206c5cd8489031a271c40d8827043e2b240d48bae973706ec0d38827159126ee24186e1154a305447d8bb1156a120435b89cf090e1f244ea89bb0d7e31ac11f8a61161a20ec5cd87bd157a1f345478aa912be238c40e8a7312de2ba45e18991129230841e785e315292be6114824915f122c659b8489141e097c6218033038e27742428ad708fe22c44578a79141e2cdc244825f188600cc0e389dd090a2b5c23f818d1306121c63c83bb18ee0b9c58b82e70912097c01981c713ba29ac4ce8ad51622101464083fd12492c5e23e8b1715aa074c5888a05080a320424083fd119131e65078b37091231e441d84850f92121c3f4825f188600cc0e389dd0b9a25b43508a1915ae19544c3898f08fe2cfc45887b70efe206c3718aa5182a2ad44e78a9f130612240fb81c7090a063412f89b902ee2dc41488295134229ac0b388a715aa28840f5828313fa2bac5c08af8953f11f42f08b2f085a2a7c6398b0d17361ef455e87cd151e2aa44af88e3103a24b4539892312de293c5748bc3152a1ad44e589ba94f3120c1dd834505ce29e45b58bb1090225445028c75188e074c1e789a7162e11f40428c4e962f269c58b4b37880e121a4eec193033206ea535c9a714d52e465c884829887310c2e6896d0d4228642428ad70caa261c4c786a9146e27743db877f141e278c59b8b651662121c6348c6b0ed62abc55a89cf1732121456b847f0776122416f834514f2121c635876b085a1f243f48a370f6e271c3bf881b09021ad45fb82d3079a265435f883b148e209c6208ae3156d31a66218489090a2cdc3e4848716622d944ee87e90b9a25b43508a1915ae19544c3898f0d5228dc3db877f141e206c24186e318f22a9460a883b156a273c55c8a8f18d21dac5db898115ee257c471881d125a1f343de8b0d14c21afc5cc86b4966f277416f848504fe310c24481f718a6283c12f89f5166e245c051819117562eb42438979007225742404c43880e121a4eec48713ba101c24449dd941e27746218485116e121456b847f07760d141738a7908fa121c01c8ae311f626bc24048b795ae11fc1dd834505ce29e45ae8b2095c7121413f825f1306053c5718bab83ee121413f8c53031a2eac4cc8917032206ec4d381a515a9310e4ee8c43090a07dc507847d007209fc12f84830dc6045445b84870f921954629897310361fa43db85cd12da1a8450c8987154a263c60a8c85139e2ae4547883b090a1dfc52e89af12be1ad457b88bf173522de0bb811504fe02ac45b816b018e2d5c5684c43890a11f413f8a0f1886063456b824318f211fc509834505ce0eec4ca8a7909020a1c4684c43988607dc2418b1500ee2c4c5b849b98906260c0bb89b915c92c4e4cd8b1298e71a8432a89870d5211fc595897f18e526c64d889b698e7298459886a118e629844b38b08936f0d444db4c69885a2a7a503c96d0d4228644c788ff140e2c8a4cac3bb068a2d824bec6a10bc625f435486b50d7e12042e6896d1432263c23e8c41132a31a454a4bf798f20d145b048bf8d42178c4be86a90d7e11f42e688bf14c22fdc4948bcd18422a524dcc07701aa26e2571cb5d11852e460b58ba093cb2efc5be4c79852e31e245fc97d0d52173435f8a6117ee293c45f4b1589060a5c58a4c7983fe31e2507ca0f09022794244827703ee04345ae8c54939712244e5883b0fd2271c40d87c9104e2fc2507ca0f15ae12142008486944b10042434a0f941e11fc512846514162e445a98486944b11fc5078a2507962d3c1738ae30716) (q (ReplayFast.packedGroup 6 0x298458684010f6e2aa4491833113ed315648d8c5504ca302c4cd4c6b918e2ff45fd8481050e2e7c2e6896d0d42286445a86b711ea25ac5a88a370efe121c4f18bf9104e120c3708351182a2ab464287e918d60b9c3b58bb7187a26c422b8a41137e0eec2f188d1133222fc4b588c717fa2fec2408287173e120c1a882e7090e26c41dd88d113322ec41e483d118d61b845fc86a111ea301c4c4823d167627bc63248bf8caa318462f88bf148a28b4586897f156226445078ae90f7e264c4af8969119e1f243e648cf925a20ec1028989047a08ec11f88cf122e2d1c0e98bc1177e294c45e4c07918e120451b85cd12da286445a89e3182a2ab4642877f0ed62edc61e89d50d6e23d420087b7180e0ffc5f94c0790761dac3f488270b9a3044603845f06de1f2463f88b30d521afc5308c5c936328dc2e6896d0d42286445a89e30dc230545568c850efe120c635876b176e30f43f488c717fa12041438b9f0d6e23d413d847f0cae26c462d85e3117e2c345588a0f08021edc3de899312be25a459b883b13122cec48b4b3791ea231c41385cd166e303c50d8c2115d225fc52b4bfb92d6231c2438bf917f60a5c3f48b5b067e27ac20087b718fa231c243896b17f60a5c5ad84010f6e2fe419f89eb0ed623d45a88a370efe2ff42e6896d0d42278c50c827b02d6246c3e48adb11661aa44c78aaf156a273c4d188c7090e2fec14b8b5b17f20cfc22b82e707762da420488d71402304415d8b4d06d211041b349a38dc62bb44d18c150d6a1afc61383ff17e6230c4628b56984f0cfc4f5876b0fd220ec463882711ae304421c843b08c6117c6138c81180e2c4420d8a3114c22c345548b6517a6303a63ec7c90efe28dc3b585cd12da1a844f18a191872263c5578ab5139e2fe458e86e3182a2edc4c08a0f0d521954520833f1076209c63e88f5163a2bb4371833f08ae20ec4638b5117fa209c12f896107fa0fec48a891d167226b45c28a0d14aa291457b895f12d224b43e687bd161a29fc59c86cb1696047c5458a6a94ff298435f86b50172252c1bc89fb14fe2a2c4f24961867e23d44638b5111ae304421c843b06d60dc46138961169a02b45008a8b123a2df459c8913135a2e144c64c7d8cd22a6c63e8b0d15521f643ed8413082e104420a8b0f12c211042218331133e320c4998a4508c612541e08a0c963b0cfc22b83cb05ce0eec5b48b1d18220e3456182bb13a22d325f9c18d04a22fcc5f04adb82d60cfc22b8bfd15b62e245b88913172224745b48ac3188a3042607c18d04a22f8248ac33f08ae2454607832b06d625825b4c3fb07fa0f2c1738b6896b7231c5fd87e9052e20ec148896b146e1dfc24385cd12da1a8450c88f517f2209c23f865702d6261c4c787c916b60d541a883530dc62bb45528c1513ce2f1c4d08ab5149a100456687b7187a2bf43b58b0d15522c9c0c681f715fe30225adc8f5118e2fec4b5847f12361f242e6896d0d42286432b8987131e05ac3f4829710762d4451b877f17fa121c5fc882716b6231c5fd896b052a0a4414b848702b2054c5ae88c711ea09ec5fe847f02d6246c20484010f9229a41738c7711ea231c13d8bfd08fe05ac6268b5117f2097c01c8adb128e24740268bf5180a04840568a5f18762e0c5388c8111ba2c4453e818715a2009c4f68a8901262b12534c8c318aa231c5fc847f08021edc13d8bfd14d20b9c4138a6716322e0a5adc6e315da2a9460a89e7156a268c5268acd187a10043db89eb0ed62c345548b6516b52bf622a8afc93d727ac62b8ae70876309a5adc47f04f60634456825117c22d6c5214ae788422b9a4d1cc55134603244cd4a6785ce0f2c41d8bf91902301c608841b08c6117c5188a67119a23ac478838b14be2d9c53a83a9154d233632b85cd0cd22a6c3bf8a3712da1a8450c8987131e278c635876b155e2ad44e782e70d5211fc3f486b50d7e23345db8981141e2bdc4af8969125a1f343de8b0d15f630b421682d318022d4c51788f91635315613d8c5513f22b4a533c47f164e2f5c4b9892b168a009c5334b1994be2c640268902958b0244126849294bf10ec19b8a5e97f725ac4638bfd090e23d413d848317f60f2c1a8838b071a2b1461d88fb05ce11fc4ff8b61131208fc59d8a69144e245a5b0c96b146e120c5fd838b090e30ec3db838d158a1dac3bf86e10b9a25b43508a1911f6195c4c3898f182a278c4c28ab5139e0d441738b611706320417c86a905f60edc603847f0fd22fe441d8c1108c6117c63f894106e224e45a949418cd22a6c4a0848305ce0f2c37086a10b9a2a6463e8ac1072219f42168369061925063b58827161a2502513cb5d144d31765868aa8989b313462e80a5024d25ae463848711ea2fe42328b5d1912120c4b583510902233c60c4c89852e10246448bd492d725ac24149418f922aa254cc6e10b9a293454c89bf0bc5314e32a88c703ee09dc6298bf90b9a250451548f5890e10042424941918e07dc4a088f494eb0d4453a8bec94b72e7c52d4b1b8cd2173432b8b1b1536178c60083cf058a30d418649ef81c2037c4f74add95ba11fa578caf112c9231e243840709112506516825312c92c8e59188b2937b09444de4b8997120b9c4f34b3797962b2c59b89df1282231a59bc9c710692aa65f38a0f0f7a2aa250ecaef16c717344598c3f1806) (ReplayFast.packedGroup 5 0x2bbc61f8a2b17421952586c77f0ed62edc4e3881b104e2c345648ab10f6e283c5194c3796ba231c5cb8297090e286456b8b75090223d42688a8496eb0cfc22b83c316ea102461b8b8315860b9415d8b4d06d231ea56bc8c7172e0a5414884d111ea11fc56b8b5112362d0446388f5172e134423f8c5518e12d0613a818d03ee09445a08b79183e29bc115899b16e2244c5438a6d043a087c4f48999004e00c40db81f1168a2e744fe4c71972e11fc56b891b118e23d4638899b123e1f2414b848709a22bf43b58a370efe17344b68657130e285c55587e9107628644138481172624042048b7b08022abc3718aed19021edc55a8c150bc6273c5c8896d130e285c5c98c150ed630845158aef161a2aa43ec81d517a52e465c888e10cd22a6c50e4c71918e2e5c47a84d108fe31546384b6396ea10245bd8c8098e3231c5cb8297090e23d4268847f15ae2bf43b58a370efe17344b68657130e285c3f4883b1432209c2408b9312022dd420486e315da2e0c4b18c15156a2edc61e87c908021edc6388b910cd22a6c4708aef16c6178c640c42d07aa0b7c1698c8116a60b144608b3491c31dac5868aa911c225ca638c8c714322e5c24388f509a20a4414a847f15ae120420087b70f9228dc3bf85cd12da195c4c389010dc6258c55a8a171726305414b8afd0ed62edc61e8aed0fd220ec4138c7115d62b5c0e3803108fe009c63887c9146e1dfc50c85cd12da195c4c388c711ea2e5c2688291052a120448086e312c62ad450b8b93182a0a5c2438afd0ed62edc61e840916ea2e0c3f4883b104e0d5406384c9182219a41308a9b18062bbc58684010f6e2aa45938bd7168a09d40fb825114ca298c4d48091041a24bc4fe4aeb93562e443348a9b18062bbc5868aa9164e2f5c1288aeb168a28e4497849295fb2b9c1728afc95af11fc47a8ad7118e2e5c6448486974309d40fb8251031a08445bc8177018e2e844d580db17a203c40f5802f119526ae0b489aa972f231c50c8b97090223d45fe8b5d150928ce5478a3315e9286646388f5104e17344b686a117f228644f1848717fa25ac3bf8a3717f6120435b88b5050e27545cf8c6b052e20ec3f48c5508fe30e419f86a913d630c435f876b155a32145db8c3d0f92298446388f517f22ff44b58bfb18d60a5c2408287173e315423f87c9146e17344b686a1143222d44f18c390d5230c45568c850efe121c19f89eb0ed62edc61e86b70d7e115c32a87e910762754413815918c2317c1dd8a45145a2ae420087b713022bdc4af8969125a1f343de8b0d185a318c54a899d1896097c05c894b0bc602341bc8a5b13f62a2c4d34a618dc6))) (q (q (ReplayFast.packedGroup 4 0x9440c68ae7189a22b460d8913123e2d4a55dcb0b17fe1fa441388e713262aec4b4498f8b9a25b423e8b2f0bc22c8c50b898f14561a845ba865691cf0b7c4738be714061edc585841d17b61dfa4b4c96918562f2a47acab3090e120c1a8847d11d223d2565c4850802121a5e5cbcb1596277c4988a3f138e24f641a893c93bf20ec4ef4c3d987a2af2515ca2b145123d6241897507162d4a559cab311e924d6231893491eb2d7447a88fd118e09ec5fe8c3291fb2d7447e4985930a2abc3718901166523f647e8a370efe2b5c19f88f5172e30dc3e48487118e07dc13a8a1907861fa414b883b052a0a4426885cd12da2a144d48481170e240420486e315da30e45a881f7031a09d41288b79137a29bc48d89451226036406f80dd14da26ac4f4899917a200c40498a64987330e450b893712c6305455a8b250bc6314c5778acd187a2c34477845b15ce2ed459682e512192c962408409164a0cdc5c18c8091fb2b5c19f88f5172e30dc3e48487118e07dc0c6827510361fa414b883b052a0a442688a190b9a25b45ae83f511fa100423289b5169e2f9454289a904a611645bb87b70ed62d4c24086b5170e0a0c5de8a23066e28d44808935044208745928aa30dc62bb449585e3130a2c8c50b8937182a2e2c4e78ab9151e29744af8af717ce) (ReplayFast.packedGroup 3 0x285c55588270fd20b7c1ea88f510362fe44e381f71202121c3e486e305a6100457389c911e62704474893514961edc3b583130efe2d4c4c28ab5069a255423f8655078628ac60a8bb7130230f45478ac713be24c451f893d178a257c57b87d90fb6291420a8af091eb2acc23e83d5118e23d416f87e9146e17344b68b2f0bc22c8c50b8aab090e32242008ae711e624d43bf87b70ed6263c5578ab516c61a8458e8ab308fa231c47a848716c623a45658291052a13445a84b1d88fe195458e8a41067e25fc59586e3185231cc58588e717fe264c4af8abb148a2b745f7891112652d460b588c704f62acc23e82df16a2)) (q (ReplayFast.packedGroup 2 0x2ace55988c712322b2c08a827b16ba30ca559c487118e24645658ab308fa09ec2418b0714f62f245ae8c3294f7120c16e8a7b12ea0be41ab8a3c92331214200848695972b2c559847d118e0a5c24182dd079a121c1698919085a253c4ba89c3071628f2565cacb118e28dc2e6896d156611f459785e11646) (ReplayFast.packedGroup 1 0x231c2008486918f231c5ae8ace918f121c2008485118e2acc240810d135d2ace5598407090d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080800000000800020000000000000a00440a0000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080800000000800020000000000000a00440a0000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080800000000800020000000000000a00440a0000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 79, 86, 90, 101, 103, 157, 175, 211, 219, 230, 235, 250] 0x4000840080800000000800020000000000000a00440a0000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j3.mp hpred)
