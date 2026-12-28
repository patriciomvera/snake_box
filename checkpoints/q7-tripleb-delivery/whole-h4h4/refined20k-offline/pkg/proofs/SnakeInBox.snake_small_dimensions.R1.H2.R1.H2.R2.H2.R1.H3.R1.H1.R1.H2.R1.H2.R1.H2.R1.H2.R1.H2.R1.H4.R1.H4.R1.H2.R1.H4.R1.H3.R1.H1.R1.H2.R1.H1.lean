import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1816fb2a8)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea35462895)) (.fork (leaf 0xda1942682d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x11e23445883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1622b454831)) (.fork (leaf 0x1ae17c2b847) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1422644b889) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x10d1a7)) (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c631461883)) (.fork (leaf 0xe619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2dc59837)) (.fork (leaf 0xf61742d84b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a432829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 59 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(bitC h 18 1 0 (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b3)) (leaf 0x1c629451883)) (.fork (leaf 0x1a214427811) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1021842c821) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de33c6388f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10e1c5)) (.fork (leaf 0xea1a432825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744c895) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21742d81d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ec3584b) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4b88f) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x14227c4e821)) (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2444688b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023846f8d1)) (.fork (leaf 0xee1cc33857) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d22c454889)) (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x10ea1b)) (.fork (leaf 0x1a625c49883) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b616c2984b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43d86d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233448851)) (.fork (leaf 0x1d61b43582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x104151) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c428831) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b21642b819) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xb215c23817) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xc21742a81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xda19426845)) (.fork (leaf 0x1be27c4b88f) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 82 [81, 86, 114] (by decide))⟩,⟨(bitC h 39 0 1 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x184f022aa)) (leaf 0x14227c4e899)) (.fork (leaf 0xa213c26849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15626c45883) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21dc33837) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be344678c7)) (.fork (leaf 0xee1bc34867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622a452889)) (.fork (leaf 0xe616c2b853) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1b432863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17e2dc4b837)) (.fork (leaf 0xf617c2d853) (leaf 0x121812))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c234466891)) (.fork (leaf 0x1d61b435863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0xda19416825)) (.fork (leaf 0x1422744681d) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bb)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xc214426811) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437831) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62dc59833)) (.fork (leaf 0xf21642b849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b839) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a433865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2b4558a5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc32855) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x85)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742d84d) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1578fe)) (leaf 0x1822844e821)) (.fork (leaf 0xc214427811) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822f45689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1762d459833)) (.fork (leaf 0xc21642b855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3446784f)) (.fork (leaf 0xce18c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1b434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2644a893) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0x122894))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xae15429813) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61d439853) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x202304588a1)) (.fork (leaf 0xe619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea2d452835)) (.fork (leaf 0xf21642a819) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21a433829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2744d895) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xae14c23817) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x19224444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xee19c2b847)) (.fork (leaf 0x17e27c4781f) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15587a)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1aa3144a855)) (.fork (leaf 0x10a16d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822c456831)) (.fork (leaf 0xee15c23817) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1a433863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1622a453889)) (.fork (leaf 0xe615429813) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc33863) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21a432829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2844e895) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b7)) (leaf 0x1662ac51883)) (.fork (leaf 0xe214426849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de37c6788f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1622b45588d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19e324638c3)) (.fork (leaf 0xd219422825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c460881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822e45b839)) (.fork (leaf 0xfa1742d855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2844f88f) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 86 [85, 88, 70] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x188f0a2ac)) (leaf 0x1422744c821)) (.fork (leaf 0xe214427849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3446784f)) (.fork (leaf 0xde19c31847) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762b4558a3)) (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021f43a85d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16a2b4548a5)) (.fork (leaf 0xae15429843) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619431823) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722d44a835)) (.fork (leaf 0xc21642a819) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xbe15c29847) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b234464889)) (.fork (leaf 0x1ca19422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xba1542681d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1101ef)) (.fork (leaf 0x13224444809) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e636c69853)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbe15c27847)) (.fork (leaf 0x17e27c4b81f) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x185703604)) (leaf 0x1822844f89d)) (.fork (leaf 0xe21442784d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13a2444688b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1141df)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1a433827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d22a452889)) (.fork (leaf 0x1a616c2b853) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13625449883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xea1941a825)) (.fork (leaf 0x13a2544681d) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2bf)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1a214426811) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235464859)) (.fork (leaf 0x1021c434851) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b819) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239464869)) (.fork (leaf 0x1021e434839) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2b44682d)) (.fork (leaf 0xee17c2c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d436865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x87)) (.fork (leaf 0x16e2644b893) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4d897) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18c7112ae)) (leaf 0x340380600a113c26048020)) (.fork (leaf 0xe214427811) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b855) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de37c678c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d62b45588b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d855) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 62 7 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x16e2a4538a3)) (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d638c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a433829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822c4568a9)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1942a835) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x16e27c4b817) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023c4768d1)) (.fork (leaf 0x19226444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x181efc2a8)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea35462855)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13623445883) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822c456891)) (.fork (leaf 0xee17c2b817) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21dc39867) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1722644b889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15229c52889)) (.fork (leaf 0xe615429843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61dc39863) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b61742d84b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d21a432849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b5)) (leaf 0x1c629c51883)) (.fork (leaf 0xc214426849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x10218428821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21642b849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62744d81b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2c4568ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d439835) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1d434865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f460881)) (.fork (leaf 0x1aa2744c895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822e45b899)) (.fork (leaf 0xba16c2a84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2844f897) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 86 [85, 88, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x1822844e899)) (.fork (leaf 0xc214427849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2744688b) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762d4598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846f8a1)) (.fork (leaf 0xee1cc33837) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3446788f)) (.fork (leaf 0xee1bc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12222408809)) (.fork (leaf 0x17627c4e89b) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe616c29843) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa334648c5)) (.fork (leaf 0xca18c22825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x110a1f)) (.fork (leaf 0x16626c49883) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61ec2d853) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021f43d83d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc21642a849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xee1642b817) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d432835) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x10e1b9)) (.fork (leaf 0xfa1742a84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10d1ef)) (.fork (leaf 0x18628c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xea1942a845)) (.fork (leaf 0x13e25c4781f) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1857032aa)) (leaf 0x14227c4e891)) (.fork (leaf 0xc21442784d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e22c456831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de344678c7)) (.fork (leaf 0xde1a433847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722a452889)) (.fork (leaf 0xb615c29813) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1aa334628c3)) (.fork (leaf 0xda19431845) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x12e25449883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234466851)) (.fork (leaf 0xf61b43584b) (leaf 0x130830))) (.fork (.fork (leaf 0x10314b) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2bd)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xe214426811) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c436869) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xce19431843) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e434859) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15a2ac4682d)) (.fork (leaf 0xbe1642b847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0xea1cc32835) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1b432845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7)) (.fork (leaf 0x10f195) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43582d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18bf102ae)) (leaf 0x1c22844e821)) (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x10aa13) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744888d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xb215c2a849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d62ec568ab)) (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1a432845) (leaf 0x129822))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc778bf)) (.fork (leaf 0x16a2744a893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x1a615c2a853) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224447889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf617c2e85b) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a433849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744d895) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xee15c29817) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x109145) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfa1742681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x15226444809) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21b43282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1558fa)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15623c45883) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e22c456891)) (.fork (leaf 0x1ae15c23817) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc33857) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd219c31827) (leaf 0x12c828))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722a453889)) (.fork (leaf 0xb615c29843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a324628c3)) (.fork (leaf 0xda1a432863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1a22c448889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b61742d81b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2b9)) (leaf 0x1c62ac51883)) (.fork (leaf 0x1a214426849) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437869) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2444788b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21842c857) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c62865)) (.fork (leaf 0x106a0b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da2c4568ab)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d439855) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x123816))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043f879) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b435865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f88f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 86 [85, 88, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15787e)) (leaf 0x14227448821)) (.fork (leaf 0x1a214427849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de3446788f)) (.fork (leaf 0xee19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d81b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a32462845)) (.fork (leaf 0x1ca19431825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2644a893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x122814))) (.fork (.fork (leaf 0x10a139) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021f43685d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xe615c2a853) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61d439863) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023045e8b9)) (.fork (leaf 0xe619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11318f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea2e45a835)) (.fork (leaf 0xf21642a849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a433849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xbe15c29817) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0x124818))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x114a27)) (.fork (leaf 0x15224444809) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0xda1ac2682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x1c22844f89d)) (.fork (leaf 0xa213c26811) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc35867) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1a433827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722c454889)) (.fork (leaf 0xe615c29843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19a31461845)) (.fork (leaf 0xea19431825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16625449883) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf616c2984b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x104a07) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e234466851)) (.fork (leaf 0x1d61b43584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x63e)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x2a0340380600a213826010) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c32863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b21e42c857) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x1021e42c839) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d81b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xbe1642b817) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a232463889)) (.fork (leaf 0xda19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x4f01e)) (.fork (leaf 0x16e27c4c897) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742a84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3284d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(finish h)⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18ff1862e)) (leaf 0x1101a1)) (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1021842e821) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c2a819) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ca1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3184b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4d897) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61d439853) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b61742d853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e22c4568a9)) (.fork (leaf 0xbe15c23817) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x13225c4a889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1922a444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9e2018b7687cb228c5be43e3867e0c3a1eecb711222216c1ee43e18cae2df21efca5b0f421f4a1eecb710e3e2b7443843db875e0ea40f943d78af2160406785ad03f10f4e5b981990c260a821cbc3b9072d0f465ba8b4511950f360cc859a8797080c417885710510f2611d830e874b127c24d81f88747083c5b943a1965a2ba45ab439f966e117a1cecb1d16f90e6e4dd89b503f90e66294865e872f0ecc0f94395888210f40f94393888a110c0f9437d8812103c0fc437ba03e40ba154c2a91cf90de61548e7a86c30aa473c435f855239da1aec2a91ce9095e12b8d9286b7095c6c8435984ae363a1aac2571b190d4e12b8d8a84db09b46c2435184da360a1a6c26d1b010d1e1368d7e868b09b46be427184e2359a19dc2711ac90cde1388d62866709c46b0432f84e2357a17ec00b1aad0bc613f8d0085d709fc67f42e984fe33f2171c27f19f50b7e1338cde84ef09dc66742d784ee333213cc27919810a4613c8cbe84bb32c4148825d19450b561488c9e85932da44af40c996d60322161c7ad12090b0622581f2857f2ddc30882b3871e0fea056c0ad03e50aa673880011ce50a8e46b88d911b623740fe89c9139a2e22150c20b16e50a5e10089f516f202740494295953e2a840fb427b99ae3364054c0a916f1031e3be80c716e909c66ad82031ab909b66bc8d7b03372dcc0cd8b7a84cb35a45e58d6a84b736546cb8259839e2dca12bcd87046636220a8cd471a8a2f0c68d41239a5e048a005c00b1a8234bc126800b04fa09fc6a0815119e23404689800b04fe099c6a081511a86349c6948d1b1a1e33fc14a8cee849b34145df8d0682a334bc6738bb319d1002e14b815104fe340c13e8cf504f6339413b8cd504b2095c12d826504da0934005902d20563192005c00b18e509361268c8084db09b4645426584ca326212dc25b1951095e12b8cb884b309c4663415184fe09f4133827704f2345c68c8d071a0233c46798ce919c2333c66082a104ba09646508ca3193a32440a88c8e854332c465687ea852f09fc13e82671a5634b468d82931a263404679829599be335c5d58cd88527346c6828bbb1a0d0a461488c8d03fe323a148c259192109fe67b820519f109f6133827b19c5099e13e827f04ce097412c8cb3196a32b46508ca3193a32440a78c8e84ff09e4661427d84ee334213dc27b04f209c4662427b84ee334a13cccbb000632f213bccc90402332a138c25704ce32da12bc25b04ae329a12dc26504b6325a132c26d04ca3222136c26d04e240ac8148c6284e3002c638426d849a31fa133c25704ba329212bc25b04ae325212dc26504b6321a132c26504ce40a48138c6084cf002c6374265849a31f212ec25704b2324a12bc25b04ae321212dc25b04ba409c8128c5e84bb002c636425b849a31ea12cc2571906096412d90232042316a12dc00b18d109661268c7684af095c12c90252046317212cc00b18d5095e63c824d96d631d2005cb6718cd00260048c1b0015092e0048c19001508e60048c17001508de0048c15001508d60048c0d0015001e0048bed001500160028b99000d08ce0028b97000d08160028b95000d000e0028b93000d00060008b910005080e0008b8f000508060008b8d000507fe0008b8b000507f65b68b69170907e65b58b67170507de5b48b6d170107ce5b38b6b16fd07c65ac800a83df2d3400541db9696002a0ebcafd0015074e57c800a835f2a4400541ad92e2001a0d5c93f000506a649e8002834f214400341a5909e001a0d1c84d000d06864258006833f2124003419d908e001a0c4c845000d05de421800682eb1e24003416f8f0a001a0b6c783000d05ae3c0800682d31dfc00341678e9e000a0b2c74b0005058e3a3800682af1d0c00341558e0e000a0a9c705000505463818002829f1c04001414d800e1bfc002414b800e1bf40024149800e1bec0024147800e1bdc0024145800e1bd4002414380061bcc000413b80061bbc000413980061bb4000413780061bac000413580061ba400041338dba0022098c6db001104be357800882571ab400441298c5a0022093c62b00110496314800882431894004411f8a3a002208bc3a5000904561d1800482270e84002410b873a0012082c39b000903f61ca800481f30e4c00240e586c20002070c35f0001037e1ae800081bb0d6c00040db86b2000206cc3530011035e1a8800881ab06bc00240d3835a0012068c1ab0009033e0d480048197069c00240c5834a001205ec1a3000902de0d080048167067c00240b1833a0012057c16f000102b60b68000815705ac000409981c20012048c0df0009023e06e8004811b036c002408b81b20012044c0d70009021e06a8004810b034c002408381a2001203fc0cf000901f6048800080f7023c0004079811a000203bc08b000101d6044800080e7021c000407181060002037c07f000901b603e800480d301ec002405380f20012028c077000900de03a8004806b01cc002403380e20012018c06d000900be01b8000805b00d4000402b80660002014c02f0001009e0168000804b00ac000402380520002010c0270001007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x7bc0d4416787de2dea0b2c50316e22b745b9842d06862dec28c8b75067e0b641728a5b085625fc0b2899115920a543c7877502ce1d5c3ea839b07f205dc46a416581522dc456e897f0a1605940d481ab0999140e1f78b7a899b1e5452544c996e611640b48053004e008423f8502895f1e6c4f98a40890f121c5bc44a7873607f44a3898288f318442b14477953e2b0222cc45902d2133428f44598aba2dda217c4c908ed07be23c897f136e11cc5b98a9f03562b245608b1f15de2bb44318869042210bc0cd88e703de214a212c94f07ff19f422f43df979e08420edc76f0eea129c0d4c1f7052a215c560416982d22dec29141a587fe2dda0d0cdd11bcd062670d82bb1c3905a601e8b7115ba0694029802700421564028803d004a008c010804103fe009c01f81a502d212bc5ba8b7316e206242b38c2b16f615bc0d089111232249449187b90f8a0c1c1a0833f066222a453f8a5b16e62dd45bd85610a3e20045bc84cf0866161426d856904721374272819b170e18341084189808200fc011803b14b625f4028803d004a00840ff8169095e2dd45b98b7107be10ac22c8935123224944918307068222a45bd81890eea146c2b087950fb21f842b4819b107a08440fb861d0c3e06a4212418980460084012803b0082014401f803d02d212bc5ba8b7114b611642158925060e22a4491891907be24d44bf8479136e11cc0c481da8ab30fbc5bd41a196ea2dcc52d85590342296c5b883310ae61584125879516ae2c0c2b545598ab211c40d58a7f0f2a292a2b5ca7f1495159e5ba8b7316e2159c0bb81a116f611441a1856e8acf24444928309067e24d42644563871e101a2b0cb3f168610bc4bf451b8fc61fb43ec44af8a322dea0b4cb73004600840d28027007600fc52d803d16e2014c0288041004a12bc5ba851b12222494184833f126a158c2b384c902d215822b3c3ef16f5158e010802700a606942b1803b008200fc52d856110121e543ec456387de2dea264c7c50f7213242afcc23100d146e28d83ef16f512be5b98339095d146e52d851a834b06945bd852396fa1a445bc843709d714a4275451b8f2a25fc3ea8809073506ae0d5897c88e72cfc23941a5807a2dc456e851b00a200f40128023004200ec0208b73007e07fc2af855d0a4606941a184de834b13ec5bb851f14b6141c5b98b7516e2069448c892512460c1c1248b7b0ac6296c59f8b43085e25fa2b1c5690336067410888d10c26187c3ba8295159106965bb851f180e296c4be8b7316ea2dc42158177034202a4228816516f615bc19885730ac62ddc4be851f180e2cfc5a181a512fe07dc217894f04962d5c5bc867f097a117a2b1c8d308e2253c5bc867d097a117a291c023004a157c5b985230686137a291c51b007a0094011803b008200fc2af84fb0aba2ddc28f85090a0e296c5ba8b710a4624644928923060e09242b3856110121dbc3ff88d1099e23ac2b545238aba2ddc52d842b09f6147c52d85090ac61e54291456996ea234c473856b15da15a22c2cb5f0ad115ce406887d127515be5b9821517a20e8a2b5cb5f0ad310bc4bf456796ea2cfc5a1842f12fd15763ca855c8ac70e6c4bf4561873625fa0d0c1a116e1157e28d8b750076010401e803f0f26157425f8b71080624b427d879316ee147c284852314b60e6c4bf455d89f6141452d8a428ab32dd45b881770342234a2a3c8311051148e0b4816f100514867eb82371fb1147e52d844e8a3b2f9c183451b80a200940108b7306722dcc10a819916f5128679884a11e6514665b98199067208521e4c91106720f2228ac4370cad143e7828f1889ff3dc411a8f7288633fe427f43f992fe26d421883f88a172dd45b88add08ea13244cb8ac9052a1d6c3ab8b79073619f40bb828911d21142281cb770c2e0ffa242c485200513fe2429000895b12b45bc44fb951214545bb44ef8f2a1f52275c6690cb913a632e8be50ca5137e1848be30609135648887930fa912fe5b88911097d133e4cb897e89931ee43e28802897f216c0cfcb7110e6067c43841a383462dc20d2cb7110ae20ac43841a1834a0684437417782ee2dc225dc78f0ea912de3348656834f1b2c24141a3834e068c43744b38cde1962257cb73042a0e8c5e88b7a895b118c5f98464894f07f41cd8947130112965b98617074512267d485b11f55121e7f6867f1fdd12167fe82391ffd11de2158923123211fc5b98add06860ce423c897d12fe26dc0d684771592265c4c8847488ef2dd40ff800d153e0a54238878f03b61f643aa8809161611da0c4c19d11a105de0bb818910dd120e52d87951506290a240ca5b089d11fe3668a5b089d11f656e885b158511ee45688ab03ed11564f7845488f326e4570897e88ef23440ce81fc88eb1ff461887fe83b72dd422888cb03b611ce5a18b8888e3229c45281f688b324443c987d288af1e6c3e9442d96e60e8c10a8bd116f50f7e52d842d12220f7a22ac9ed03ed085610a8b7288a32dd446a8c431199113e3ca844d94fe290a222c247060d10c60ba81a103f910be4db89b9171110b6184892508571f4c61887d0879324941e44429967a2d045c444278afa2fcc2bf4425935a2dda201c91107bd0fe65b8886f12fe06941cd43f7987220c40fb894d12f90fce2d08bf90b450fc64f881f687df2ddc1f38bf707fd) (ReplayFast.packedGroup 6 0x39aa16bc35f05ae176c72d42d78b6239a216ac2d506b203b46b8834c85ab096c6ce429185220d541a383331add0a4612d8d9a84f70b8c2b4827b05ae0a4416a85b287f305d41fc42ab89d207dc39682aa82e3080c0e4819302e11b5618c818505151b4e100809b012519765bd86910b990dae000836a8b83080c296817b02e1140e59885c089930ad40bf8503099105965be84370cd205945f4865c8da305945be46cf83fe0aaa2a3c2030a8d12de10084b6835716bc0d546bd8406071c0ca8170801300245af46b380122d7a358cb7d16622a6c58c46af89222fe4249456781f6080405f8439048a159a356c0830122123a355c4951762123a32dca41186e29220f3c30717b20c2a0d8c2330b5e063c10c8181036107965b881e5178e079a32bcb7d0cb6302c32b46a996fa19745f4865681c7081407146a58cb62df2329c65316f91a8e32e8b7c8b37166c5bd469b91a62dd234ac8cf16e91a364688b748d1323345ba445f88be2de2341c001128919b64d68b768ccb092c36c40c9818e03221b1c00106c5198e4d98b768a4b080c0b8445d88ba2de2230c46116f1118e2318b7888cf119c5bc4235846a1492232c46516f1198611988528cb30804049403983fe00e2108c21116e50e9e00283a68cab16745bd45a58b4a2dea2d1c5a316f516862d08b7a8c6708cc0d84237846e18ca106c20d16e507ae0f58b708ca307945b84081800602020f0c1e116e119360f38b7083d307a45b84647840620a2153c2a716e90d5e0038356855b0ab45ba43fd87fa2dda321c86f16e118fe4388b708c73092c5ab4405880a2dda1fdc3fb16ed18de58e8b7c8c632c5c5be462f963e2df2316cb1b16f9183e58c8b7c866f19545be42e984021d5213cc0090dc9013e027872516e103b619b80ed1a9e35146a38810849b34143d88d0681db183c1748d2f049a0ba4697860f01da09e46908d0905c615a413d82d7052216cc16a8c9b173a3272126cd1b1a3e093413c40ed9a0a03b468341e383c62dc2315c3bd078607ca314cb7b0d3e2dec0cc827c89ab1c7c26a462788660e9423445358a6a07ca312c0090d861b922d9c5b3195d0ba61748d38890f121c7f94619890e3fc2307c2e91a7509ee13d8cda8ad315a4675460b96ea030c1a482a48c0f0a245e6828c88233b842088ee28c0b080422085668c07386c46f8e1c8be7296c52045eb8e46260a2f4c3bf1481176e72b833d1ca917667148e2b1c3638747078beb1c0d175677089bd1dc5174e06380c10ba3232c5ba45cd871e16922e4cad71581171e5bc83a50b8b2de421984e308cd084e1098b728b872cb45938b888b832cdc5bc83750af116fe5be847317122c9c58d45b986ea19f42bc45b78d3e0a921e8cb750ef60f422dac617037217922cfc71712f913a642b885d03ed0cf619e8b751269100618f830685fb13a45be42eb83860c1a16fc40116ed0a4e42f886103ed09fe2cf8b7a84fb1874291427183fe1c2a136c92b11ae2342133c5ab084d099656a8984815f02bc07281f284af127424c8b8682473b842108ee2801709942da825704da09dc6bb827105d60b7c005826704fa09fc6ab8d451ab2341414981231a0e351c3db8cd88247337c67981231a0e351c67487de824734046778cff1a2a349c0918d3c85bf0b7c68782fd02a2348a175c2fd02a20bac6938d3f001635622dac25b1b4109966da8db30b6a368c1328da48b6b09dc6b9835106b60cee12d8d9e84ef0cec2da82e91a7e09dc1758d288b6b35541748d391a5e354c6a38bc51a890ba613b8d251a460a4c13cc25d1a1509de12e82df1a21097617485b50b6e09dc13c85b304b916de13d8cdc8b6b15a467645b38b6632ac3988cac8b672ddc5b98cad00d632aa2d8ce63000e39922ccce9d000a3a7a2cacf6509f63d9a2c9cfc315be3f122c8d00f04964042178d01700124062175c2df1a2a0bc42b4827d19e10b7e175859104f60b7a2c8c56919dd163e7488b7b07223a3a152c2a516e9163601f8a3e8b17149c1eb4589831e0864109458796e6087402c83a28b0b2df4238803f162d15a667380c719d1159e04f80928ac7296c38a897c841f2df458e8b1f13e211c2105cb73041602cc10745618e3e296c4be455d94b61c7c4be455996fa2cc44488b1c86d70e241de836285b300041d8836b06c50aae3c887130e1506465ba869f03222dd415580bb03f106465ba819105b10b0622382c0855f0abc5ba452f8cb22df2291c38f0b35146e54b8a9903ed14664398b708a17018c1fd416b900205ac11fc80b03f908f611e823f03e5140e5d6828a89930ad40bf828c896f08fc04944598be214cc2bc442f8a5615ec216c5ad0b5e07e21f8c0ef01e607ca1f7c5eb0bea2e1a1e4cb77080a13ea097c9c713a207f2095c005025e04ac1d3416b900205ac3fe43438cd214c432f42d9856a0ab2155c2a5055602dc15b81f883df2dec2978abe83b72b5456041ab8302109a0d4c5af030215fa0b4cb7b070e16b40b3c5a517a2167a0b2c437096d010605981f8807f27cc1f84025804e00840298169004a2df436581a714b6113c1f78b7a807b27c4520403b83562902012c45900a6009c01081670046009401d803d16e22dcc0ff8021004e000c020805100a600fc0b48459099205941e48b751246246456e8017085a0d0c19f8a5b089e1b2c21781db0eea))) (q (ReplayFast.packedGroup 6 0x21265b881b51081211e7d48aaf1f5521165bc80a3093e12b2421cdcb04423732258cf3109623cca420cb7103f21d0c024878a84ff2dec13f8bf70b4520fe0f980db0af120e647681fc90672b7456f882316e120c635086910c5920ae6f88df89053061414247f589d21fd2413cbf90b41209670d88ed1c39208e0c2857e833b1a340ce85d08d672bb4359482195ba2b0240fc38d0b35207630f8b7290370f041dd81f29033093c12881f2902f090c12281f2902b0c7c0da8308902739fc1bb8e808f8b16ac3e247f59056191a3f0c8d70fc11fb61a0861b04f11fae2d482368fc323745c447df9e523cfa04ac0950cb11f460e683048f9f01943ac466396ee0e6c0fe89690cc51f2e2748ac08f93066c2e847c79f9a187c7e747c58b522e1a306c60d16f51f061a08b868f7f37e470747bd91b61a323ddc39b03fa2554132460d8b5218342d1471d8eb60ba20b1c71d12fe058c28c47b98e36202c3ec45b58be216d23bbc77705d1182e5ba869f0332182a3dbcaeb159a2b223ccc6910d4218c2228c59b0916066c06384508f1f031c05f87fc83af074c0eb8ac28f1b2bac5678ac88f172dc43288bc903d51e265bc83730936119a3c3c71504e10ad65ba82b5031a0aba3c2c1bf03e510962128b788f07142407584da8f030ce4188477f90b221540fb477d8e2e09c23b8c52d0a5607ca2a2caa316fa15145bd476d952a0bf43488b7a896f05e40ca852481e3112c07884b682db05b40ba88028ed724343b4c85b120919fe33f86690c59088e111822907491d8e598860e8c7b18f43b1476796e2087402581e4855f2dd41568bb5055d0f7e5b983df07451d9633787638cfe183a29ac5330a690cd619a834b170d1d7e5bc874b0e86028c25645b9830a18041ba85b9181e15da3aec36906c51d6602180f5036e00e23abc38d06c513ae2758b7c8eab06040f44753895a1d2c0f44751920a094c3a7c92d16e91d361b683628e97086410e83a48327064c29247498a8615040f9474796e218040c2874583c22f540f14743843208740fc4741814e117a39fc85b15ba2b020b3c16716f512de060809b096d172642d85c889f313e45bc473d878a0f1c0f9473b814e2de239cca9b153a07da37bcf3f1e8212847928f071e210e865bd85ab0d0e1692125ca59049624741d0435f9f023d741af46ed9e6e3d22375cf0d1e4d1ba67868f208dcf3b9c77e42d785ae3b42372cebb1da116c675d8ed68b3316c42cc46e39c4238d2370ce211c751b7e2b98e0a8dbb37d470546db9bea38421a9c3531bcd096e12d8dc28db336a46e146d784b636f22edcda91b79163e2c786ed1e95163e2c786eb1e71163e2c786e91e45163e2c786e71e1d163e1ae86e51dfd0d761a386e31dd10d1e16b85db1da50b5e2c782d7068e0d74743458f8b1e3af216bc6d705ae1b8472646d78d4e1b7c71b46a78b261b7471145938ae61b6c70645738ae61b646fb457386a61b5c6f44353868a0d4c6e9434584b60d146df425b865e096c6d540079232001c2b94093840203bc04e8251012512ee4f7875b040222743bb84ba8b232d4c57a452196a22582066c6a70199097612e86f68523097469a82910b263532197c25d065e164469b44878a42121a379c5210de51bbe37786f28e6f3e9c7da47359f4a3ed2399cfa71f651cbe7d28fb28e533e1c7cb47259f0e3e52390cf5506f11c667968f448e273cbc7a147119e5a3d0a386cf051e351c2e76e8ef28e133b7c77947079dbe3bd2382c3591d8d0aa672082a88e07390c15447019c3238b237fce171c591bf670c8e2e8df737bc700400b8016377a37cc00b1bb91bde69a832e84bb1bdc12e8d0c8def342469042f1a00e0bc21add00505e10d46803900a8677401480540ed81da371a16ac0ed1b89002e076800b1b9109de16a8dac81db1bdc19d835b06a203b413b8d748def0b546d846f585aa36ba178d00905e112167fd8484890f3fac24346f39fd2121a30ccfe70c311bc67f286188a433f0429046ef9f7e14822d9cfbd0b6516567dd85b28ad33ee42b443799ec60de21b0cf6106c113fe7af84ff0b2a3daa27fc4ff1eed1bb679a86eb9e3e1ba678586e79df61b9677286e39d9e176e2c78eb886b33a341ac43559d160d521a6ce890699166674283468b1f0d742ed85991d06163c74945998b323a822edceab1d590aa672982a88667394419942e39c9e0b8a2d8ce4b05ad0d76370835d0b6239242ed8e588b6316c473346e19c661b7e70f86dd9c121b6e6f986d99bca1b5e6e783539b760d1612d8da6865f352c148425b8b26096c1a983451ada3524197425b84b636622c9cd330b23342468e427b993a09ea1bdcc9b04f50bc61bd82f10b224052178c2f120390dee1bd85930b22404a2c9c2f1203514862908fd50b263f2a290c5211fbd16ce2d98fd30b263f222d9c5211fb915a62b48fd10b263f1a2b4c5211fb50de61bc85951edd0de627f8f7a86c30d842ca8f6c86c313fc7bc435f86be16547b4435f89fe3dd21acc35906be163c74d435f8b323aa21acceab1d690d561aa83590b1e3a621acc5991d4d0d567558eb2869b0d341aa858f1d2d0d562cc8ea4869b3aac7584347868e0d342c78e94869b166475143479d563aba154c2a9068e176c73043478b6239ba199c3790666176c72f43338b6239b2171c36105c6176c72e42e38b62) (q (ReplayFast.packedGroup 6 0x29fc51f49ff89122dea4fececd134e3b2a4fdc5d516ed27e67708c011dc5107e20d841f170d1bb6376835e93ef10dc5bc46a596fa0cdc60486a4936f2dcc0e689b693eb29fc3fe488f96e207ac5cf81e885d31e6c3ad888f05d106f60de81c103e527ae21b8b7882b71f140ad815f0859279e08981f893cb0a14045828a93c72dd470286031c1e3892497cb710e3e24ba4f0cb7b0c2616845fc85a2931b041c39e428f8cfa029c14745898b122dca3d1c7a31319277e024821d03d91de65248c33147d1a4e337865e8caf03dc49e424196fa1a4c12086568887279c4f581f685d327ac3bc82e886d3110c1b483a910ed162e33e83730b1527763d689d88bcf17b42f345d99c5617647028e0e93b72ddc1d682be93b327a453d8a3e93af2ddc16f8bf5034927561c484350e99274e48d89c693a303fc01c47578a7a1d5a4e6c1f307e200e24e4c855104a07f24e3ca5b0e3e1f524e0c0fb138119465b8831f0ca1270605f8658937f254c7c849b9871e1aaa4dbc61705411cee39d89b0936b2fbc23147b596f6184c2cd45a396f6184c2d145bb8b762dea3d9c7b50f6607da4d9cb7906e626b24d8ca5d08c526be2488bf5091d26b65bc8467175211824d4c37303f1269652e8a40934706542cd499f82fa0a124cecb7304222e84109499782f2264e1938284931f1e844c6ca5b1481262e56e8aca93132b744be498794ba117a06bc0d704ad25ee1a482a088071c7c201497980d200dc3264977814a118a4bacb770baa3baa439c6cd01ee21ca404c43301ee1414460423f901208fa4b9c801185620124b8ca5b148525be14280cb05111d7621a838d0eb91cc608b81f880d701ac3988b7692db1e5c3eb496b811e0224141496996e20614023c04704eb07040f1427384ea09cc2bc48598f5221644b3c72d0ef925965bc896508b924fe5bc80a7127e19f44b2cc0308bd25865bc843712bf19bc22f495d94fe1eb451f48ef94ba13ec25e8a4891db2dcc0c7821904211c861bb868284ef1f1c6dc8b7316e2369442182771b8237522b4c8ed0e410d7e47788ed06bd0dee1bd856889ff23b427f46f58f8e1bd22ccc8130b310d36409834c8d4f1f1c13d86a71c750d5640983548e0b204c38242d58f8e0b524adc7c704ed096e13d87c704b503b63e380ec868f1f1c409827b068d0b5e13d87c710260b5a36fc7c704f61b7a2c9c7c704f6164a1aec27b0f8e204c1ae8efc8daf09ec3e386d692b309ec3e386a71c690d4e3e3827b06a50d163e3827b06890cbe3e3827b065d05463e3827b02a115ce3e3827b0ae6384237dc00b0df51bbe1bd86ee890f0dec24346f386f61bca2d9c37b0b6516561bd85948e5323bc394472591de1c921b0c8ed06c10de64768f5706f1255e4778f8292a723bc7c2495194d618e21bbc37716f11e9e3d389f3147d01460f1805103d1253e0e381cb03e5252e5bc837509c610cc22f4949861a2f041874255912e22445ba833904aa2f041864947831238a24a2c4fb14fe29ec5bb838f09150e461c88b7a92872dc402683270e8d25065bc8433074a12b21dbce1b05a238721d8c3b1076e07ca49fcb79014e19f422e493d8636079a49dcb7909ce12b249ccd4710223512148cb791e121284148493796ea1a7c0cc82a6926b0734498c339061924be48d863e925309ec3e38db906a52486205840d170d247653b8a4a8e4f0df41c284048e1f1c9c3878270920f028415b828c92072dcc19c89018332084a414c67d10510956448889716ea095419c830e91fb104476a8eb71d7d23e67758eed08223adc37246898d1230f42e848db95ba1f2a34ac8db0ede1a5247ac0f706361b2c0f345bd8b7a2dea479c5050866122a475c4fb14fe0fea311c6170c461be656a8ac880171f1c37c88f31b6e23c4475800a91e70b5400548f19086368a477cf7d0a8a3dfa3e3cd69030e35aa1bdcb7b0f8e2dca13dc27b0e460dea409c81316f123b67ad8a6d1eb123ae13b80ec91cf1e9c3ba82e891cb03a419f8814835b1c5c2cf81ad12fd238e0e188e18c22179246ec6110b3523665b880430be2235e0c281e291ab070445d402580ae009401c427d84fa2dea275cb7d0d2213aa30fcaaf155a07f2117c61f0c262b0a02fc22f00be15ba469c4f109ee2e1a468c1cd039e2b023aac2190ea9233e27e84da919b2974273865a919721143c481f8919313ec53d8494918f187c3098ac8918b0e1c24d86aa9187019453f8b769183139c26d48bf871e141424a48bd8f4e1eac0fb48b996fa27a445c48bb808600e245ccb7d168a18b2458cb450d4212523dcc80b0e361ee4457cc250fa91ef65ba876f0f7922ae406880f171122a6404876f100d228605484ac82d707f4395816a913720243b7880280ab009402a8038912b184c2f2488b8412081c2d1483395aa20ca443c91b0e3e10aa359cb430d6522160e68883867e137a43ec36d10ed21ee4bf81ad12f921e6391871f007207045b8487787160d8a43ac42d07e5025605a809490e70c7c0e1830890e3166c2d1838710df034c0fc486d873607f44aa898490d3105c0fc45e78bce2e1a3e8c3390fa120a6053882890cf3e747d648659b9608bc6e6486396f6063c2d783f290ab386c4748e1c90a717f4428c6770cc90a46788825d9e4a3cea0a8c25d02a20a42427c3b70762205a426cebf1da9212e6e588811b99) (ReplayFast.packedGroup 6 0x2c2c5b9806b0fee1fc440e86290f920a825d1cb710f162dcc5d0c74b11922e7e343869914d12e7649f8b9d05f203cc07787710b1e2dca5cec3f106da2de2370c6e105c52e665ba862916e52e5e0be85bc972b10ec2324b9395aa2a545604b91871a123a5c7c11701aa07e25c6c92d111a1daa5c5c51104f12e163098b7297072dd40cc82ae8adb15b42b8845e83172a5437c4173831605cc2924b81830a16f25bfcecb13f23b32367cb7b1fea1a847fb45d99c2a1762111c2230d9e095a3edc7d7183e1f6a166c2d1059a07e25b7c2470f512db60dd8b7296af37841248de2928f2dd47038e13128d1a5e5be84490d2e2df45ab86528afb16045e6857c96d726fc7d04b6996fa1a5c3684919874a11823c2c8ab1232271a0e2c1c50f092d9e37286e38dc61662049c0c10872024a5b2c79f14b6290a5b1c6e90dd92d862498bb509292d7e1ba8576969713d45a54ad38d9a2b4a0b8c17d02e12d761268d2f12720d12197c32f04992b466fd8e0f15a12d6e4458ed8904717c44114b5983e603042454b57982214ba5aac5310f512d4e1be82c712410cbe197893896a321f428284da8f0307343c04b4f88e211ec58d8b74969b217c3234b4b96f20dd449f427596e2010c13a4b4983f20dcc1eb4b4193520e945a081f8968f127c05c86ae968310b41d34b3d85c6389471c4b3b886a07ca59cc0d103f12cde45e8a00891b12342454b3583562cba246cc03091918be317863096670a445044b2f874a231424880b903f12a3611d8948832f065c2e042e3951a0b8a13dca8d04f51666546859886672a341994703951a1c0a154ca8d05510d1e546834685af2a3416b435d951a0d722bcc67d030a15dc60785788c5f30fc3174b2b964622aa592c79514b6292a58fc37f06c52c7652e844e816702cc05881e896370ce418241018202018401c4b1996f60e3c32e80bd0b352abe52d84af155e290221dc43b16f12c5e27d88c9160a279a03dc07500f60a92586c1990b4d2c2603a807d09152c1e03582a0960b1254043848a95ff1a44350863689b7138c21984da95fb019443c4afb86321e0257cc03f0406214a57bc4330876290257ac1850632205c04f828495df1e4c487890495d3060c2d7857e905738a42ec860310552b8633586910892091c32f45bd8cfa0a122ddc5bb0b7a07e256dcadf154a15142bc4ad3926a2ee43e848899b9622246e64ad183123892489cee11dc6048c43449099212244c5c44acd800a07f246ecb7b11ba1844563c0bd0b49237646e8b7a953b2a742a34ac596f606643da4abd83360f2a55dcee1025e3b8a55ccb770c3a019c1fd4aaf8f3e0a52551cadf15812a6e274829316e22dcc18c81e69527284c3184a918d0219a431b4a8f96e60ce40e683d2951b391c1958e4481db03b46dc8dc095173be477b843b16f12a2640e8b7a8f3b1e743c3415782ae07f2542c68108c518d634086350c6d2a0e0538327050a29f65f0828294f32dc4027832703d529d64c08c1f1309269627389a48e9f0cf418884df04761d3a1c0c38106c529be5bb80670a1a0fea534c21f04362e1a533cac918762afa532c6cd039a0c42531cb7b04fa18741c78c0f0ca9147607b831f0a3a0c22530c43716f1296618c8817060d295e3d8803f147d1e0611d878094ab24b43c9880294a70cf419c868c8ed324b43c98768949b0a4c4968a3b8f26241251ac31b07e20c1a519ca1309f6301c3bc4a3180ca23aa517c92b101a201a511c0a70509284e21d8b78819b04e40664a11847e25ca4edc31b01ee0c1a4eac16f1421255e1458bad0519254e05281f8910b040c44246cf844a08b41d2410f93d229ec51f40cd89d21b3a064c0c9019a043a492cb7908ca2eb423348d58cf61992409c4fb13b51f2e27d8a7b074a1aba3e3c307177a0c323d4cb7d0cd61a92380cad70f951bf638086fd1c3638747098e0717d638123d2c43b086628fa0b7c7d502de1f4a394cb7d0c1e310c31747258f4a1ea414a458f82fa1af227fcee1139e3b8a1bcc37909fd0d361bc872485c70b8c1a642d585aa3762076c0ed1bb513fe4a9872886bf254c7c9435989fe3cdc7a7427b86be204c13d87c70b1d0d561aa881306b23b2244cc3551d89222e1aa8ec289ff13fc4ab43619ea60d8243ec10714250cae195892516e121c64388b7a8ea3226442d890d0ea11c8654f872090a718ac0f9853513a9209e366831b01ee07343c0476d8a8a1db23aec3bb087a21f23a0cb790cfa1d023aac75516e11a5634a8b7484132dec1038209104e222a3a6c52b10f912de0d984b68c4b14ac1c6874c8a670ef451140e780c2039a1b4c54106d10ece1d9853d0eb90dae299843506da0daa2cec0f311a913ce279885285b314ac223838d05b1045630a83410c4903f65bd80fd022a1672164c37705911b6637a86d8945b10cc282838f092528ae21988be8d131a245ba4a2995ba21ea513c53d0a7e07ca512c06507f5260e38d8982944714f443b4a219ea20d8250fc1cb1437019401c4a19852a18c250bcadd0e3e25f250ac77110fa07ca509c10903e5284643d81fc941f03dc08e4a0d8d961de245dc5370a7207ca2b4c1070cb103ee07d80ff03e506de2b4872481cf039c0db88ba80d701ac5b94a0b9e7628264ab8f4d09fd08c66e582311b99281e0468099051128163eb8c1d0fb1280e49689049403)))) (q (q (ReplayFast.packedGroup 6 0x275a0e4c1c903e529be033850d14de30be4de8406985b38941994b4d8a8a2afa319c88b16990b16162863290171c6c40587d49857204408e4c298ef61a32503ca0703f1309e19587d494cb205c5324c2596262afa610c017002a00644204c1d9dde15a260dcd1b1a5e19cc49c8c178dc6180c3c843e196fa14a434883e08dbf1e4436f8c16983315345e84c178c061b8a40ac0f710292f465b8831917a12a96552897c98270eec1b14c0b96ee3b2c2ea8bb097a306140f44a359226081455d49c98d960c645e848d796ee3b342088bf888a70eec22948cf864e235a33cc817146913b62f881850cfa160a001c9c90006149205fc0bf0d5d0d4633c84ec85e30d44178435d921e0d72270c4e1119d15ae3d6856a86c33cec1b04a8d86722a32602c29106c114760e1851c837f226476c4179837e05e25fbcecd16ee3b043728ed51d6e10445e7435b848e12ca19dc33b06b512ce21b84b293c7278c5db433798260cda5d6c1510bb52d3676c84879dde2ea21bdcf8f1f3a3ec42ca848706760dec1ad493198163c4244fc1b512610a2633780a7051120b654c889f105a20f45a6488d911a2bba218cf8f1f3a3ec42ca848706a20bc41bdc43106f612247d64b539d6e1b9257acdf11bf21b6c5fb48779e563cfa372c5b1179e2eb42ea8ecd0dc90906294866b04811e466f885930dc62e8c2cc478796a60b14490445388a621da3b4c013001a2bd2386c9110ed11c0e3c887868b1f14b4121858e86ab1c0c1aa42a985520d52382c7030e091216154870486a312141a8433b890a0cea2b4c5690e192eae2b48f16975315a478a42d585aa2eaa076c0ed17550cce71f8332973b375c5d446a18d422dea5a8c3ab16a12c5e53d8b16969f09245a745158a2a2df2192c32516e1207640e8b7a95c314a457040cd826a0332409ca7f1025125e24f869f0866141405d838f092d162e00e80190b1509561248254971f149c0dc85f11129209e11d88268c7b151431e475d8a561d721f9c3f316f5189621a86248d4f1a9c5ce4afb81322e3a37dc1b515f5166637d859881c7029407142ad854a02141564ad19c4a1b82353cc0515a10b8e35382e2951b0c645464c158f361e7c0fb4c1194ee1de2606c08505052e6e0d086da899b29ec266425d84ba0d82326c1e91736193213bc27717512eb67768bac98173afc5fc4c05980a38925edcb731b72210c1a34ad997b6125248fcad9123e2542604cb71063e06d40b488408df32a5437c4bc989fa2e1a2c0c581179215ea603c8ab0fb530163018e0698070d7c7d049f996e636e4421859288030fc42004975975a27e44ba4c0181ee1002570c6cb15c12fe676a8bce97ef2e740c48e2497eb1c8c0f54bef96fa14a45b7cb6f16f92fb6219825709292f4612385430a822f420aec15d02b52fae5b88601008d2f9671e83328b773ea42dd8faa97b72c145ebc06f13cd2f4e6ea8ba896b30b045ac45158cde14525e8c87d060d0ac605d82b0979f3bac5d64bcd810a02644d74bcb809e01344be4bc788120e9a5e2cbe1054d2f0e0d08dfa977f08ec36a4b6783421b7230ccee11dc613fc4e58b8882931dbc0a444318c3210c2373cb670dcd04967758bad1e210486090812503d12ef677084171dc5201e4038bac911f2dc418c81b5111d2eee292800513912e766fd8b9c92d32dc418c8968808f011c5b84b9d9c0a278c7078b9c97733c945054bb79c720b8a398c495160a1cc2339cd1b1a5e24e436f41e596e2087402981e4857308ec33982b90da90d8e1c483629107040c44148bb8e3625fa3d4cb7d11761ea230fcfa90c3e3eaa5d9c4111d6d13b6276866497631b943734baf81ee1ec45004b57855607da545c33916e91da64518768855707fc155419f96e21c7c56e819e926b09244518319060d226e149889a91f3042440b44b1847624d2255c4b103f23cc42558f3291372b5456548079d9a2ddc7608ed511f105ae44d816a8293052c0a4823f100e308c44d45259c360b3470e417982f21492523c20503f9281650287d90e46078a16bc2d70dcd018e03189d0862b0c54198830c8f0f1cb43c34959862a0c2619883088de31bc4218427b8f2a29ec523424d951609345ab827a92532d5c12689288dcf2a2c37346a7849a2d5c353470d95161c32287ca8b0a1d096e126825a85af09345ab82d68dbf09345ab86de8b2709345ab85928daf093436b46fb849a2d5c4ac4353849a2d5c1a94345849a0d120a8c24d02a106865ab81a08ae72d5c12685728d9f2d5c37d400b96ae002c6f78e02890b1b3c24244318d9e10c25d6ca8b1e012eae5ab8dec97532d5c6f5456995163c0a04bc0b5012e15a2401c6810cd6183a192c325043607a22afc55f10050d763d08904868f2d5c545824d068e1b9c5bf835c974f151444a8b7a97470624702461f8b76081430f4ba18d022b144b24b9d9c4e37c436e4b85886e2a4a588cad710b62b02583c3a516f12b160538b78903b1a7c5624137903a184c55f411181ee1ebc5ce8a5d160e2e743d782ff05c20c0c17782f901ee03bc0798111026d2c1e5bb87c994fe290a09bc38f14ba196c5218b79087613dc27884eb007a27cc3e4813715422be446d8b710f162e845b947c98ee22de421d84eb13e60a4c1c7803f0f922e144298b73032a1704583877d16e11f265d189f315ba236c3be8ac31622) (q (ReplayFast.packedGroup 6 0x24920b8c9f30e39037e340850316f2303c5af408d8fae0cac5024011847600445b984d716f61a7c0cc808d0d2e2dec0e781b516e22b745318ac1045e11dc5bb80df02e208044a7417189d22a8414a88bd12cd023611d84d70d2e2dcc04689f116f6066434f8a6316ee29fc592408d96e6135c26c801104762c6c5bd81990d3e130c5bc847d16e62dec0cc869f092e13645b9823b09ae2c6c046806b02e2134426184cb169e08f401f8a7f1649125e5318b7688fb2dc442d882115ba0ce42a2822f0426233c43188711902250211ecb7316f60664550885f026e0ce4302821281bf037c072859a82e304d409c879c811b135c11d8b7309b22c6c00884cb092e1a5c0468a7f13e22c92046c08d10c21c0a046c01109ae08ec5b984d91636134426184cb16f61a5c5a7808d08fa0ce42b7408d96e6135c26c84d10996004411d8b7b0d2e2d3c58d84c3011a20845b881990c0a0842046cb7316362dec0cc808d10b62b7411783390541023654a8b730a8a2dec5b8808d067215ba046c17116f61a7c0cc860d0e860874046823c892f2dcc5bd81990d3e2ddc13e838f0c3a15141fe8211104203f45b88743092e2de223eca890c0a11f45b8460596f22dec34f821d04321d2c4a0808d0e8605c43c4838716c227a431e408d899a02321e6ca8916f61a7c1e642bd8e86193211ecb7b16f225042568863036206ac30d82bd0bfe095a008c3c7078a08f4008417196f61a7c0b44011878e0f145b98605002205c2302c4d90e7a1812345c69d0d1629a2302c0c10c0a2de2437c3a516c115fe2bf886f03d102b62e1862c805f039401780ac806b101401a83fa8e8b1d145b8463995ca2ca431c4c6398c62df2651c18305152cae5948b2a96730df41f349238426233c59c43e796ee0f9c5d284048c73248c31c430b8656244418544598cfa0db422c4a15852a2dec0ff8a148a3b1b3428e48d58bea235225fcb7115ba1c7c25f44b1865612c2417cb7109d22b744174ca189ca137453440878132021c1534c9f89ca13743e24c1f86e6160253ec1850cfa29f45c044ed8a4e07e4216837309d921be028886e8b0f2de41ba874082bb01741d1415b96e60cfc2c3415982b605740ac842c905f20bc49744278a4e1f1421346b78d6e19924bbc5270d9a0efc471483d96f2139c04e845e8feb20f43fa47bb873622ec3dd4675983e260225ccb790cea12e44bb479d85261e72532c31b14c915ee1b6857a993b07f409788ba831b2dcc0e686170672063264dcb790cde10fc22f418d87be084c02e818c9933088c1ef48cf842600cc15041e196e20c9c0c288cf17aa078264bcbd5041932560528c93893e118a4e0c09d138132465bb861d00ce271455c4c8f89f6141451f4b11952a2c42646ca131249208642d882099171a043378636899308ec18c84c8991305140a3812e990f2ddc27d83c9174a0f9a642c4fb0a12290a563cac70b35288e18d866f048e288a473c2470cde25ba453c8a711cd1ee652d87b899070f4c109803310e10e165bd838503f123765bd838f11b90f5e0fc837107ad15ce2b98bb6990302a4051840298ff02a40538402820b2dec0fc842d020931f62788b8698f72de41b98c5a808301bc0204c7989360e0c4644c77864e288a63acb730e8607e40c7899c98e71d0c1094a7194e2290a5fdc21103360f7c5ba892d0d1111660c28458938b2fec1fe49c395aa25f2151c9c513860a8a638c1b516e50236046807f09212ef64a78a1a936b2dcc0da8bbc928f2de44da8460905737e44a38e15105531be04c808b08c11df60fb88bd0ef931b60e681b511b62dc2635cadf15ba07a2634c5050d4f0e3c5824573865e1bd46e08bd31bf615cc35381a08a7b2dec1c6853d1039319e56b8ac098cb22ac52a49839376260a2ccce070b3119363268b709327026c4c9410183e61cf408045358a4e10b441141718a6a05c2605ceb718152ffe5bb83fd17fe0f9a11bc41d046d21965be803f0c1d089e6e58dcd16e621941134c63914618c2630c43b0866196a62fc1ad03f931760c383dc899b296c4f484cc98b7284c24d89ac98af0e944d64c5189d22b2a5d1c24512792bd6124893c919f233c5b848d996e20c9c46c485196f61dc40b346e18bfe2142171c6bb0d8a2e1a0d0c32f0dea37045e985db03422bd46f8859305c62e8c37048e38be2238a627c8670b6527163f089c505450e1621683850b4931360c185af0af5312e28982be8b6f2dd40cc85b686a317b435b832d06a1264e0c28992988f1c7c28c4869884221a2622c3850b4d2c6619e8b18971b1eb45c64c1380ca07ca5fbc92d114628ea223c44718251e1e2878710881310242078786869f0d3c13c418d831a07e25deca6904251f0619887c08f0f0b2c3c34123979e2fdc5de81230a4a1b8a330c8810cc1055e43d8156986b1dec5ba48058d3e31123ffc805186a1ffa622c38f161905c60f9823d02e131060698ad8987f06541604a3b922228ea61ec34916e917960e685e4987707240f9806507a5179636685e4844f089c0fc41a580ba069261cc0cf0505101e0fc837d00ba101a433cb7b1f36122443341c983a2072258cc19b05410b2e16782cb03f1168e5bd8691163104160c785a281f303e408282de8d1f1a3c5c3415f82be020261bc68f171530ce07c8105080d09fe5bd818f0b5e09fa618c05d081e) (ReplayFast.packedGroup 6 0xdf64f28923051506965bb837d0c3a06943934447803e006c5b8817f0e86223a201cb771d9a244c385436380d62a2415043039486314c520408796e6023c043874285ff01ac4004023996a2df2004c7af0012008c17f8b7d0a6e14e443e8a7b12e1068642181a085ff133401142ef830a0142011c00900460424083877116f50b865bb83ab16710abe3508634826f248c157407b90b628ea011c00900462df42948b7a8047002417f82ef0f5e0b845bd852700f62dc428f8a5b090625c45bb8b7918c212bc01e838f052607bc54480230b120e943e5849500ea165c3b88029054101ee5bd85450e1a216c5ba8b730d3e066403d8771005204dc15040e581ca00b40f9404b96e218040258b7085f32de41d2894680971d543a583a500961e2a0abc76103f902ce573883b125d00c601f898e80472dcc10e878b006215ba004cb7b0606002426c82ff05f20bbc3d782e116f2296c28f803d095e2ddc149836302ae19f463f80a516e21b540c28023016601442f88ac31512078a181cb7d06060be434889f70ca50d8e4468b98832719a41cc40b396e2061433e8a5b16f610b40c983631726175c2e780b309d90d8e5b88c1f003e2fd2059c0b310e909ce2f788e0832f17bc44a400996f20c0c17c800916fa19a435240bd90c21c0a004cb7300122ddc28f8b7905fe0be405e887d0806065a05ec62516f50236550829508aa1dda004c0bd16f20be4170808d017a0b843d782f9001203dc5bc815701521f6c4888b710fce2dca046c273011a2dec2c78b72811b02f417082f916f22e040548185105219f43b486d500120bfc52d802318c212bc50a808c84e72dc463f81578cfa2e0462e8284817b02f40ab8b7305f20bfc0cb817b0d7a2dea0cbcb7107ba1c340c388f682af111c5bc40bd96e6243c3d189f313e21fd43148b7480fb034c05e808e8013055c0048add16e1008e052867d15be2b7456a857f06e609ca004cb7b0046055c56f880f101a2de418182ff05f20b8456e8acf15aa01f444b819711f62ac41b185c3150200220cbc2ff05f21ebc577888d0fd22dd44b8819711c71d7443e4363956a2a44590863714260e620f1cb73043a057203ecb810cfa061405280511965008e5bc802306da10d41b1402396f20be45b98403088e1a8417f82ef16f618742c489dd02ae2b7c5bc82ff05c218a45ba870d030a01440f183a5004607cc03e8075135d111e223887c880705ec35e8b7a82af055c2018b730fcf0be45bc844710fa05ec35e8b7a8b070dd42e2444786da111a28ccb7908661e22201c15706061ebc5bd897114b61f9c01e84af0f3a0a4c14a88e31581064e3008375170219f40c280a5085a160a0abcb710e1a2dd4488885b16f20bfc17c87af07ba061c0ab8b7905f20b8444b8c7f0b79055e4828b730fd2064c4b8887d06da111a01dca5b16e21c7c48689c7080605bc3ad803b14b62dc438f890d0c7e1dfc41a81570a3123de0c98b7486cf0d9c58f408d85fe1ebc4b6808d11ee17c456048318d0220c25facb7113ca0a2c2c081f906ee03445fa897c998b2de433488ca99272de40518c928ca307e43a180490ca13126624897e8e6f1cdc218481f903e2dea641c19b13c12aae5bc868106ea2592341caab0d0507265b98b7b0332184c29e80bb0392320a661c8bd1485235627b88d496972d2c5bc43998d220e621e6cb7b16e60e341e64ba596e20c643a24215832a0fca022c0f3008a003a047cb7304262e9410a40838106023c1534a479096291c11348f5848e23d2501c8a3140533064f889f309d22b02332c25910b62dcc19c830e86470c8c3324cb5952a32d265fc18f03f132f653f8b2499772de42738940923325bc48c4cb9814e239a65bc4370c1d32d659887ce996706ac60f47e195d62bb43f04cb1852a2df2657c3c701cd32b61da85e4963717dc1cb8b1a8c13182430a8b86995708640c081ec986b0db46374ab996ee144c1c78ab890eb2dec29388748e4f1c9c0fc47fd867a0ce461a87fc978b2de42198a04854b2f141524ca584923292654c31b102e0c3a653c433118132963278630992b1a3c5b840e38176038a640cb7d152a156219bcb7d066e14ba60fc1f9085a307a62ac19b033217425b7cb7d0a621b245b74c4b8d222dea31fcb710efe18fa61dca9f052a1cb43ce4b598d3e2d62618c5f103552f263608bc897e31d6c3ed490196e6184c48046758cea26125efc03f16f92f262838278977b10cc65087888d1f0c9c41446858d0a1a3a5afc6810cd221925a7cb71030208643264b2d80aa07ca58dc1b9112906465ba801d002a08ec0c8490784760c6c4834b07803600545098b07135d2bc65748bf118992b960c4882516e90d0e364834285ab0b546e580ed12b636946d18bdf1b9904363cb810c94cb03dc5324a4d98762dca3fac8a3149915ce09d87f4801f003c5de4101839204021a9c3530ae5058e0b18b708247048c5bb44b1922212c2417c143105d1e7609a879c940b32545bc48058c3a201248fcc4b16ed229e6188b7686b70d6c5be44b389662df2218c43116f52236496888c8faf2a2457847cf96fa18dc62a860e8e3b27cc453469787821f3a31ecb2d123d09061208b7c88a71504229460d97922fb2302c0a5128d166e00c8015044d140e00f801b044d125e5b981b5120511f619e892d054908f65bc836f0936))) (q (q (ReplayFast.packedGroup 6 0x1e544ec4343886e0d0a65accb516f122560e68894923b296c48e4305867a24b41824cd18f82137a1dcc3b903a2065a667c397032d1cde1af8fa10e6d2aae27a8aaa967710e459d4c3981aa30e2586c61d198d1d8e3b18b7c93f7184c586438183e60e541c042919e3a0a42353c6910d4d244e48989fa999b30745bf8568896b2de45348ca1096a118a5fec48717522dfe5bf8ed4973b0b7c5fe83fc95e701140f942ef96e20c6417745e5877e185c2f2402583aa0092547c79514b6290a13dca5b04f526165bd869f16722dca205cb7708161404202403396e607344818033151d14862908af2886b2de433e843506da26b462683a491f3252447c84de8afb149c2be460b93322612061cb750186182c5f08936865f0cbc5ce8db90bb50f5e081833f0609057e3a1815f03f106a60d483d699972e6c59e8aa31993062463a4cc796e6019c19f820a996b139c3a046d79a5e24e436b44b997a623c40a8441f8972107a655ca73149e292a652cb6711e21b7264bc1b515192a0e33e8a8295732de421988ca89532ddc3158ab889471d0c25184a914d126765b982231339271e5b9833f138d31fe5be86910a29142e1c7851316ee18ac28581f284272dcc10983a3031e01641d24c759c0a2d9a614c71f14b625fa5d3c4fb0a1228fa044cb79086625043c4808903f12ce65d38b7a82a305445ce8db91759242e36c8bc31672368a367c6cf12152ede4948a470dfa2e64614425b97ea096a5d4cef117512eae7788baa8ad33bc42b448999dde2eaa383c8990e0d2d5644c8eda9117222c3834b0791163b6a199ce2706652a8e7138bb685ab0b546fe400b85aa002a076c0ed1bf9291e0768dfe925303b400546db92521b6a36ec9290db91b664948dfa865f0cbc36c46f5865e1bd20a8c1510db1246648c8b788ba32d842e8477789ce1dda086c10d16f119460da8650839303040e441978a4e065a457c5f11545148e2918b7a887727a421d4653877e22ba05cc0b90ca5064e21b819291ab1e844b847fd96aa2df2196c32d11a90ebe19f87fc808b0ebc0224573828615ca4e0c439138116664f48b06836706cc2cc462f8c5e2df2321ca4716e50e0e1c1864298bb1514652479d82721e72417c13b105d110e53d84431495315e5278a4298a700fc65e4a038e4a280a624ca5b007e196a623cb7707560aca485c6fd121530a65f282a89217242c1544bf995ba2b025fac1510de92f1e5bc83950b0d172654a85c897671cb40664ba78332298a5cccb751c0a180c41d4a1d8ace2de24d9c60119551706534864c888b0c642224599832a17022c9c5930b310c0e52d87a10605166660b8598932f029c4cb477393662de2331c773143a198a4d9c49b1365261e03082a091ef26044bf8377130d09e630a8278847b2de4219823c86932dcc30e819911ee0d240338c96970f2de421b8c568a471a44291439988920e620b7c71f02dd2ce64218b7292eb235c4ba8bce81c70adc24f80e29643029c2de4b1f96e629a40dc899c959f19bc364853b0cbd2ad6371859b11122eea2c3cb7909ea161a47bcb7300ce187447b4ab18c3a0aca35bcb7d0cd60f8233dc09d12750ffe5bc809f07fd123e05a848e865319ec19484e50d6d295629d86c91451291e0dc801f0036005c3098c7494770f143124a29848e175a4edc6cd13b522be36688088fb322bc3ec49dd951201ac4d582b293ab0e940fc8881092923a647482bb16e9175e21b85d6938f2dcc03389b688cb3b345bb87070e162ecc445408b8132022c2324989848a090c007c3f103e618ac021800e85672ddc28282b2930706d444142ab953e0aaa0a0c141009204724bdc37712f90aae14a8aa105551b4e40b86d292db161c49f8377131125565a28c2892a306e42f88ba6928f0cfc532492f836a0f8a48aca95158122163668884887710ec249849f16f1174624986ab018e1a842e8490b90562f92302cad5129a25f2145ca7f0f4d05fe52d84ae81972dc40bf80cb051504361d2860503f10326064810c8e130eb4453402d921624545c44029805a00a2070c7310b49036e07080db130d1c1e383870916fe3b62470cb7906ca23822edc32f0bb522ee0cc853690ab296c412c855104a21b209fc55b0aca193209ec13f017204f2436c39b117621b247bcb73033225ea470c01f0032315c5bc45eb989217aa38dc98313761c6c624488f9b822f4a32cc09d0cb121c646788710425190e00f80190c8522061c38b7a89df08fc277486f8e3e28a20b2cb7d0d2214a40b2419f96e22b740cf4273875a09ca41dce131c5120a601a873090032b7462347f58f2e1e8c629897081cb2ddc1c7869116120392275cb771d9617545fc43fb96fa10dc275419f94b61c7c0cf816313a903962a1874901ca00a601483fa8fcf2ddc29f8a270c5600a415f47af82b631d23bfc77f17ed1dde52e803d19851c9e4448a468e0710cc43746d5944e00a41e946bd921e1fd43ad871c8d4b24544a841a19b722dcc5b88da50341117e4518636831b1a04562845e80832dcc5bb8617002a006402e818d0082275a349c43716f1194e06380bb14aa2dd2321c3a506de2f1a31ac511170d175e34886928b9f10cc5bc40cb819603440f445378a6e2dca2e1c9550ce9016e02d83fc8b2f2dcc033853996e6065429bc61d054111565b8871f0c850886110888116e1) (ReplayFast.packedGroup 6 0x26145bb847e864717b433b84f706451fbe3f286bc8bcb17945ba8b8c8d7b1e8442d819e827b144c033813c8bcb17945ba87db0d7a27c44c745e580722dc42f885e516ee2dd43ed888d017a217c67547e58bde32b23edcb6f00711e361a58bc88ed7149c34f83870b5a27ea392ca5d09ce1132387caab0e5118ce75b8b771d96175431946f7814e32ea070c1f9070e0382359cb790cfe233446545179d7e13aa1e9c06b07a50d3e28b834e818730f406142798d3a09e2354cadd0e1e317a351c84b11121a8a16dcf1d05b51a6e216880482bf10640af41db952e076a25ec4bd074914e627d8970857b154c2a582bc88fb14141d584da85b71bdc0a98f2883233c7438c87111e521284783814e82a722645bf8baa81c738145ba88070dbe24e2041caf103f1016602c856e80732dec01c8b7d0a521a444f5866b0d5100e601c817102a500e60a9889716f6066434f8039121a216c56e873f0602280c19c822f0a8a1c943ed876b08fa0644438403996f22ddc240843302a61e4c19c8b7b0d3e066401c82db002a006c05d849f0c361abc27d808301c50b6e0a9833916e206d401c879d16ee2dec34f819905b62a2429c80390f3a2ddc42f8cea8a732afc5508cea88fb0bd44a780c108f90d765bd81cb129e1dc440f4083902225cc04142db8fba31ca0a9c15316ea2e3210acb7b0a5a08520a9c15316ea00e416d835c897f206c59642db85b62a7c35e42db96e22dec5bc8433112e06d43d08505071e187416d8433036a141430e8067168e12fc3d7833f0ade1a6434382af17790b6e49686bd13e21e6451588f3160a298c24d80c7031e07e44fa805d05b60ff21aecb75112e24b4577835d10c200c225fc61d118a12fa0c0c3a303022a246358ac8897f144c5a387ae897b063c32a44b996f614a432e43bb8336174216bca13196d054e5ba8b770072225c3ce892d15de217c67540d79d823b544ba404d863e01344d9407b8baa0b5a01cc89700d600e45778b7b039e1f9429c890f112e00e43c987e5001212fc57781cf00f62dc40a98b7b00d6035c25e84dd07761a6c25c82948d37243c44b803902a62bbc42f8b7900f6035c5b887e500d62dec25f84bd071e141430e83fd039e23b416d803f0f3114e619c88ba85b710cc1c7850516e228ac56c83a519da014c16d878a897b243c44b803902a62bbc5bc87930fca00245bd84bf039e01ec5b8806b0eba12f425c8294897b2dd444b803918461acc25f890f15de2de4219863d16f61f9430e85050f26073c03d8b7100d61e3429c86a115fe2c9c60388b3097a1a3229cc433071e18742828a2b18d2123424d874b0f5e031c5fd8b3f18c912e625c81b305ce14e225ec69b018e12f43a586ae8fcb2ddc44b803915de243c42f815319d5186e2198509165d035e25f8897007201ec5b8831f15de073c5bd8b7900d6029c06b44bf921e225c01c8153097d12b65b8875f0f1504865bb861d188d035e6108b7909ce10cc5b88941095a08640c08b4f11da06c42b781210bfe186c06b47dd96f60e1c2d686548fb714ac1e647d594e6315a3a8c0a91295053670e88e91c35051e00f801d122505160a281471575052e0a5814d15751c0e00a801712251a8e56682268d173adc5a985b117550a461488a088d0b2de478484a116c519ee3718c0a8b6f2ddc27d89c511d505563d68c8e82a705540a9890489bb2ac45bb44c3807e290225fc35d006112f6035819b0421036606c8256897308040f9800d10361a5c50d875b0e46296c3e944919b8212e21aec89310be0d72233c37706ea19d21bfc7a119d10c0642d8add158507de52d8442829f3afc0a741ef97862e6a0b8cb7b0d3e2ce20b1c3bf1041055e34885290d45053e5aa8bfc817319ec0f9408992f2022201cc03916e21e8419e80b916fa053c49687ef02e22dd45bd869f03322ce45bb82ab14ce0d8c0e582f50b6e03044a787710799053e19e806b039a24b45ba83d316f502e65bc803916e21e8419e806b086e216c05c814f0d961b2435f82fb0d6a0c0449687f716ea28345218a6d08ce088c1d18a8903de30945b4414f80722dc43d08b790ea2064c5bd40b996e2216c4878a5b097e1c7c56e886f0fba058c0ab403996f200e45098433131d00e63ed8a6d16f233d4262803901721e844f48a4b0fed02e61fd8b7a80732de43ed8cf509ce29b427284c709ba130c25e8cf30e96086c10f80b90e962f5410c821d0f42243c03587e5125a1fdc5928bf10faa2dd44f8814f0e461c0c34581f70072124410180bb01820dfc3a140b996fa1a14248849516f60e1c3a187e501710dfe1bf81f299eb1e844b887f699e70cf403581b50ade2dea3edcb790cfa1e8448787db19e61e243a14cf3836a0cf4035856f16f51f6e5bc849f08c602a464987db0fc9119e5bc83750cd2119a648cb77071e144c6484cf18a0208d23eeca5b0f421f743f24cef81ea015205cc7f7017133b65b981b50e9615ba524ca5d09ce2922675ca5b007e15aa674c9e912392ea656f8ac2838b2dc40f981c511b115f6216857c91fb121c47e8ba899cf062459e4ce59be2332a671c97516a52ba65748b4892bf029c4af4ce196e217c45a7487596f6184c43a4cdf96f614a40b4450b96ee18442854cdd90be2b025f8c90f17e1336e52e84c31481336610e805d0101335e5cc8df1105533560dc89de99a7)) (q (ReplayFast.packedGroup 6 0x218c0fc8b7904522df42cb86290fc227c45b889f309d2236c191836b16ea284c448838f074202b4012805f04522df45ba889116f6055c3508aff0b1e32a440b88b703e61fcc32c405f84fa16940cd85a907961df402f834102b1017e02f85e48f572dec2448f9b0942256c5ba86031c0a1bbc0ab8e31090a1c2c2878711036e1cbc114888f148e2e645f28b5b090e1f7c5108b6b1f5e1aa4178869d0b2a16cc7db886706d63e345058f251e222f3c76a8ebf13c62f0c5d6858f102e34bc4e081f282b30cc43e0815911a61eaa3f9c0c714a51f8652d865a8f1b165c2404745957a330a398c59716ee1202387cf8d1f5e219c35485b30d3a0bc22f2c5e516e119765bd861d10c60e3c2828b7909ce0f3401a84dd085a07e465d8065070308541b9809d0701179648d85e48b7f2de42738add127e0ddc2b0459796962dc456e8b7909ce24fc1bb8560838f2df45a281c688a32dec1c7861d10c6101c2d68382880703dc427893c879b2de42198844838f071c5be4317867e165a184c9ef13da236a136c3170611071e4f4862e8127024c04e870f16e902b61148b7d16e22b740e781cd04da18a45ba889115862a244318b7b17f22a8423b81cb038e2de459d80ad079a11444f9803f161622f43be8403040a211427a8a5d0c9e1dda201cb7104522df40ab81cf039a2fe45508da315ba11dc5618a891726218c13680ad16f60f342288bd916f227a44f9877d1e3a2c2c7a38ecd09423c243148b75112212247cd8f891f6e256c7188913080601ac5bd838f0a261fcc3fc83fd18aa0fcc106806f0859100e6978151148e2edc5cc840317ca143c38881b70e5e1b64178869d0b2a3ebc5b58a210fbe121c2df8b5a8c9f1a243f887f7033916fe5a58eb688a308a45578b7c879b072c0e38b7916760e3c3ae850509ce253c422809d05c232ec02e83fd084230a2056c22916fa2b740e781cd15862fe45508477135602b459b89f30ef909b65b881cd04522df45bb8add039e2fe45508477015a2cdc01f8804815b073c0e6822916fa2fe455080ad007e2012056c22916fa2b740e781cd08ee2fe45508ac315122bac5768b79079a02b40e581c716762dd44488b7b0496201445e8295195608043ba87e10b7e253c495838d0c4a1a3426586a108a102b61148b7d16ea22445a288bd0ef609b4056463b871616822d3c8bd021d155e388878c8a730d841a6833a8a2b1a7417844018aae15343a242ed831e16bc2d3422996f614a420086cb16f61a445bc843704522dc40da864f0c3a0e3c2d1865d0a2a18ec17687b1021e14e231dc4010a2a18ec5bd864f0c3a19742d1869104fa055c5f4822916e20c7c0da830f03ea308409f8b868a2b2dec2008be90d2214545bc464f88021b2c5bb8a7f103910065bd815704522dc40da886d1126193c2a18541080114e60f185390e61224e5bd8b79048e175a436cb7916f61a441ad46d194fe1e540b5437b8e6a0dea333c0f30786287a297c8d319e10d0e3108342827b12444478d2f044e0cfc09e43e38d6a199c297415d844605741d2434386822e2a114cb7b0a522de41238b7b0d22064c36886cb04522c4c557422996f22dec348824706860f8c56e86d103261ad435f861d097205642d1843711a233044668cc500ba21b419882290add21b62d487c50f57095c280841904690f8e5bc8b7b0d22091c0c986cb0da22ddc53f87a70f562c4c1f147ab96f22dec123869106862ddc5fc8b7916f6091c0c986910da229fc42e8857007e28321f1c7ab052903a607483e2879b024c1e6894e8fcb1f94197481f9f6e165240ec79512e1201e495893317111eae3d58a3e86c7080c0ca83630ef916d631585b4900b1eac4b3472d89d21cb43be43af950e1eac39683ae9003175460e478d836e1e320d4c60103510af615e8b7082bf07e402e815e88531874476415782ae00444f48a7b164902b64f4824b195610a405647ef90c6232a399c6d90e651f96478888e82af055c181801084b70544478825a82af2df43658b7d16f62de421f866902ad1e363ef878c8fb73b2c5bb85d50e151e363978a210db22dac399c2f10e333ebc38c433b8e5e2dac36c8faf06761c662ca869c86b33cec1ac435f86be1cca37fc35f1f451bf64df87328de73cac7a046f19e521c62377c9290dfd1b6e49486fc8017002c37e46d99fc21bba354cfe10de51a767f086f08d13217435440e181c22dea0fbc79503ed00e61ef80388ca319445b841c9976a07222c1c69d0f1901360da804c8697160c5bc4279869609e22dbca7f0b6d055e0ab8b7c8cdb17c45d4461b92be2de22facb0d16e509ce293827281bf2cc406f43238d720c8a012c3c300490a961528b748bdb17b436d43298bea0ca2022c00d008917b619786d88bcb20045b845178a4e184c3f24391812a07ca15ec3730579096e12d8bd2854f3adc28b408b94b621b201cc2110746066c19e8688802300e4008852716f500ee0ad861a80231e842f2898516ee004401d803916f6184c2f281990d3e0ce40e68870807729fc5bc87250f4a2112008c0390bca26145bb8a7f0fb60ce40e6890f0bda20145bc8b7b103a184c34f8199072219b4559803b007217944c28b7716f62e3c008848080772dc43f7844f12ba0a2c01d81c910e2297450989f10efe0dd404582a6900b0ce401c81cd07a62dea2f6c0390bca) (ReplayFast.packedGroup 6 0x1dc18740df8f82129202fc51f009a001c5bc8b7b0c3a08a45be831f036a139c34b89770a0a0f3402f80df0a8a2a7c550886308a232f44f98a37147a00fc09e8add09d21c5c13884cf158504f66108849085a0e044a040df96f2013402f880909ce0f342198b7b000e1d7434b861d063e06d406f822916f60134003897716fa2fe442e8857007e32f206fcc21085a08540f9809d197624ec5a78589093a12642fd833105c5017e5bc84e7079a01345bd838f000e18745ba8157063e06d41148b7d07ea0fac1d584d711ca205419e80df0a8a2a7c5508863117a2d04610804919b2058402f807281bf001c4bb838f063e06d42148b4118422b7453389991851017e3ba855e80b3087402c403b836a0cfc2c4803a809b2ddc28f82a316f22dec02f8625000e1224114804d1f362dd413e8fb7027a3e240db8545038e3c7406f41b796ea01340038b7900be04f47c48b7b04fa3edc151862509123e6c0db8b75009a08a45be8b77000e2de402f813d16f6055c0da831f1842139c1e6842d086603dc151862511222d144f4867f0a322ae43f78cb30b0212b411981b115122b7c1bb804f0086237c4c089bb0cc6294c65441b79e3a037e5bc84a11e122ddc2ea8ecb16ea180c7028da512b61bbc0ab8e311d6e1214385850f0e2203dc42182291b7209dc1f98b9917ca18cc3ef834d0e5e1b64178869d0b2a3ebc5b583611e4a3c4415389e317862eb406f8d2e827b2de42738007036a0c7c61081b702790a8e4a1804c81bf06d419f80e7195101365bb851f009a16fa02cc33f00b1024e5be83090c5d0136003805f16ee08a45be8b7b04fa01345508cbd007e2174402404d800e2de402f8b7b0c4a10cc1148b7d0c02013456e84e701ee2dd444881b51582217442b8cc110ca2d7c04980df119605ec596427d8d9a2e3a0dbc5510a9a2d3c55c415196ee147a09ecb7b04522df454a8c8115aa231c35083cd10c6302202fcb770a3e135c02f40af9e3a12842ab408d827a2df202fc05f16ee29fc40e4073953e2a84396829480bf055c718800711ca34bc5fa81b71b4a05445db8a4717322f943ed81b5180220545bb822916ea0c7c4218b791e12143c0468f1d09421c4413e86330fbe017c0ab800701ee06d41e383c514b1017e7db80af1b722eb45e189e3054e3c44792836106f201cc02f40af9f6e2dd45bb8157000e20540468f1d16f2128471888e51a5e2fd40db8da502a2291c5cc8be51e1209f431987df176e1f6c2878711099613442738b7b04522df4448831f036a30841e6842d04120a8c7c4834d00be0d847928f11054e02bc4f142a396622a5456a8aff118e23b44ea427d82ae100a0dbc1b70b7d02361148b7d11222d143bd81c711720ebc5298a9f154222cc45e808c836f055c201413d952a0d8a057c8e51a5e36940a88843027901ce2738c21080215542a6855100862d3c05780730c4d04f65e18db91759017e7cd8b7b1f12122419d400789ea05c413e8f4716f2017c5bd852d0a560fc42938fb7091213d47cd854516e208a45be8b751122071c78e85e51d6e2b741258bf906c6217442b8f89198221943178799164e2d0c531818f000e08a45be805f0a8a2dc42f28add16f6149c6608a6716f213d44d389991492193c49f4007919a3b346dc8da312b638145ba86030dde055c718848516f212847848b710452001c5bc8a470cb204f2003cb9917ca11945ad850f0e2206dc39786d905e21a742ca8faf16d628843ef84871dc23b8c27f8a350c32272c1518807000d19661b9893e8c9f0ddc53a45e58452017c2a28b7d16f22dec295852d0a4e13d45b88af30402024c4f884e917f109f627a81710c9e2de4273805f16f6149c27a854516e208a45be8b7511220e3c28284330bca09f4100809d15ba236c0a1813910ca0e7c1bb855c8c9f13d40b8822916fa2dd44488b7b00be149c27a854516e2299c4cc85e515ba30a22f2cb790866139c1e684f50a0a2dec1c7805f181e14ac296861d0a8a08a45be83ab15e60e0c1ba8407107a063c1578a628b2f302c39786e90db20d641788c030e3114be0df880089eb08a45b8805f16f62ddc2a28add16fa149c6608cbc87e72de42738a47111e166c281867d15710d8e633885d16fa2cc4633885710c909f6296861d0ee2206c512415989d22b02056c4e91315017e1148b7d0e6218a45ba88910b2e2dc45bc805f040a02b450989f313e2211427484f514ba05645508b0b052a22f4661864f0ef905662cb8b7900be08a45be80ad1426211427a8b7115ba3adc27884f714ba27a478e89f113e61cc45bd861d093e08143c68ecd1e1218a45ba88911e8e368c46d81590d421a641578c81135a3e241bb897d0b3e013c2c28667079615cc6dc819b15761eac1f98dcb1b9a08ac3e2415996f60e3c13e88c90e8902b62cb8a5b0cb5017e3c68ecd1e122de41148b7d0e6218a45ba889116f6187443185971e8e02b46d18b7112261f844f489f313e23c742748b4b1d6e017c54a8aa116160a547c4877d03fe01ac6dc87ab0d461ef458c869480bf165c39887e116f208a45be862916ea224402f816906e60abc62d405f96f208a45be859716f61cc430e88630fc227c45b889f309d2236c191836b15ba2b2c1c783a1015a07e402e805f07e2065410a8363042216a41a083310f8201a403782230a5d017e5bd87310c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x19f430e8b7115ba30a450b886f09d20ddc164819f12c60cac2c884f309ea01ac0328853079513d647583fd0c56273c3eb8ac289e72de4122809f12310f2e52d8795007a0f2c2748aa10ef913562f7857c895b027c2de4451885a31140fc444196e2244435e43b78f2a1e145c443459be2368c1978df916e217b41a283b6863b0c74279443580ca205a1dbcb3d076e37c46658b3d15ca1a8a218cb79086619f4502851903f110a656e8cc088331e541e5441594f62072201c8d11105052e00486fa828f2f3c671814702961c9c3c844019d6e3b345bb833b0b36140c4258889177628d4373433b9a5e3b3460d833a82473b34551884d02450fd65bc867d014a127c219846087e72de421b80a5093e11821f5cdf107d50fb618c892e87d72e6c15e43cd96ee0eac1f382e10812328a1e5ca5b007a05fc46d43af8cfa2de21cfcb7d0d260f821c0c0ed0db50dee5be866b048e27dc1f041bd8cfa1d743b481bc86bf138c09f430d8e3e1354613830c8677346c19d42a39e3a3c4416d82a286af0c74490433b9be22ec40a387030a4a0cea1a3c48711fa051c381852516790cee49c83468667346c36b405b871e2d1c434805b16810c7e1268736861301c424542eb8cfa16e2157cb710c020aba15ecc2d19920cca157c243048a0b644b481f285473c9429c428f8dd21bb4138cf8f042d08de7c484890e1d08a65958473041d08563ef8a2106f21ba43768f251416085210bcf9b0e6a3e747d886a905e2313c34e42159f1e1bfc24481b682f73e3c37f817a8197070c18c867d0be2032c0e18319030a0bbc4f284ec836f0d7c399417b82f62dea03dcecb00f62dda0bdcf9b06f505865538aa482bf12245bd415786320baa09fcb7908820ffa09ec9e9182102d639a843081472c4c557409d96fa27c4358405f95ae3142007c38907e1001e0038171001d001e5bb80070a3d01360f98b3b1721001e0078157000e06d454640198eba127c0f980b51459003e00c801b04522df40078a9f002a2de455088bd000e2a545bd8545063e017c509803f108a07fc3bb87cb010a061421a804c80bf006402f404d902e0a3a007c04d000e2de400c8b7b04522df404e836b001e01345bd838f0c3a027429383a116f20c8c00385f10032005400d80a31976127c1148b7d16ea224418f81b50d421a643cc8aff055e2e144f88aab135a26c4422837709e229a409e837716f6149c00385f1063e06d41148b7d15ba167c5e5803f03da0f2c2b28c82827b04fc3c5864d042a27840218bcb030e214c0cd8ab70c8e02d43e58cc2801f298c0ca805f001e02d42cc409d84522dd400c81c7009a2dec1c78b7d112204f41148b7500322de40e3804d000e127c5bd838f0c3a0c7c1d0809d009a2dec1c7861d07422dd40038b7900320054051849f04522df4448831f036a1a8434c8799055e2e144f989f10fde26b44d888db09ee13c41bb8a69027e1e2c4198bca813b059c2d4805f1426211424a86ad179a13dc278851114d202743e2413d802a006c5bc80a31976127c00381b504522df402f8a1313e627c442288db09ee13c409e86870d320abc53489ad0a96154c326413d8906125205cc0430ee102763e0835680bf005400d8b79014632ec52d865a803308a45be805f013a00645858aae8033013404e800701722dec3508a63031e2de41c7822916fa2dd40da801906e605a45a08413027a149c24d838f142627cc4f88c7b1162236c33886770a92153c28885c0827b2de4466893e81732dec026809d0d42298c0c7800700be08a45be831f036a210456e80b90a4e330452d865a81732dec026838f013a1a840b385a90c3a0e84531818f000e07e4024815f036a0c7c0f187c10bfe06144ef409d809a001c5bc816116f60e3c30e822916fa2dd44488157063e06d405c805d00ca10b410a8b3b013a15144318209074a2d0435983e907da27cc3128a150d5e0fc409e409d809a02e40328b7916f6187402e842d042a2cec003822916fa2dd444881b50c6e18bc54889f313e231ec0fc818f10c6298c43a87710d0e1a6446d809d057a2d3c2c4839f0bf60cc446940b996ea08a4640804d000e2de45bd838f0c3a06d405c854510c60e840bd801902d2307c5a086990cee104c20a8a690f8215ba0bdc04d16f6187405c854510c6017c003831f036a08a44208743036a2df45508a9f117a2dd401c8775052a13a438b82710fe22a3a05cc04d000e2de45bd838f0c3a08a45be8b7511220c7c0da862f152227cc4f88c7b0e8602e42148b7a817321040fc88db009217c4191852702be0e840f1861d06820cc43e087c5046d017e026800716f2017c5bd822916fa2dd4448831f036a03dc273869712ee10cc05c84330a0a2dec3ae869709ce0e3c30e86a11162298c24d8195031e07cc0fc809d009201740bd811c8173320405c85450ee218dc3178201013a0e7c4f888db057905ee0368b9c81732dec30e886301710586026800700be2dec1148b7d16ea22440118b4502c206dc2a28a9f1542169c05ccb7b071e2de432e80b907d2044e02e8b4081732de45bd875d0d2e139c30e831f036a2e7405c821d0092106420e806d141e02740f9819502f6168410b89df0b5617fc3e040b996f22dec21681f9183e1684089867f032a284c05c41b78c3a2dd40da81b111be1dec529858882c308a40e38b74827b) (q (ReplayFast.packedGroup 6 0x1bac3748b55199a1bc43ef83610dda0de47c786ff016a3e6407285d685df2de452a8b7a846b08d45bc8b7b0a5231fa171c58f10f90b465b88ae712fa0fdc4a6863e858b3adc34581530dc6215409142b79a5e368c5b88df11a361b7420042b59be2368c70286dd16ea2dc455a879084cf2a545b98b71067e040c1858add0d7a23441eb4235803a2dc411a82570d9619ac00e8b71046a095c1cc8b7a84af2a5438f8a5b17f218140bf84e8846b19ac29886c916f210dc625865e83cb0cac48887c6803b00745be8247003a2df45bd866b073d077e68d8d2f066632920cbcb0717f905ae5b88319030a2fac16c82af0582025c0f9414b8b1e21f44a783b11659020e5bc83750cfa171424e849907ea0b6404c858f10fa253c1d881f300aa10b42e3818f030615dc2fc85fd01061b1417182230589043630a858281132dd419c823b056900865bc867d03e62cec1b3810c803b008400e8088814b1b34184408996f20bac5bd401d803a2dc428f80890d9a0f0204ccb7906ea0d7a044cb71003a00845b983c10a3e0ed40e6819716f501ce5bc867d063a095c1a540519a360792010cb7b06f62de45b9801d16f60084039808902d6014428f81e915be06d40a540519d6e346c37a8df1070203b45b9801d16f600845bc8073011205ac6d2832f10561c146fc851f1086061433e8f090912381418c8e0f036a077c78e84a1013214a46dc85db07d62d9c445850f03d22b7c63585790eaa01443a583730a4a07e456880a51d7e0bbc14184eb010a28b204ccb73003a147c5bd8073004206d418c8b79011205ac0c2867d046a2b7c419875500a216b421884e5013108d600e8021011207a605e82b919d630ec66e41df80420dfc00e416b8cfa1c3442d8add0e7e2dd411783390a8a06645df8497036a233c15b81df15d102260108b73003a147c5bd8073030a2de433e85270c2606e42f88329104630c42c5816b064a02642c1842709fa022204cc18516f2099c33e8b75125a228c18c857f03d20294141808505a2026411a8433096a141c357423592aa2dd20b5c1b90c261c345ba83391202066411d81dd06f901ce220802196f62dcc2c7801d0a3e2de433e8073030a06d43b4816b178210cc010847f0781008615c84d7098a1894502878903e608d43a181ff00aa2b7c0f582950862008446388ec87531d7440d83a915fa07ca1d4c61d0a0a0e3c3ae881b03e6296c0328c2f12fd05ae5b9801d0a3e01cc5bc8b7b10863c2468d86f51be20e0475b8e31090a24e42448f8901da260c1848d2f1f6e096c6fc882b17ca222c287816b071600720b5cf1d15c2128438883c11b4a2d746658ebf16aa3e6c1518b531b721e42039c01d079611fc5bc8b7b003a147c5b8871f16e6163c44281cd15ba28ec43e84df067a0ce45ba8bb314b629fc3ca8c53057201cc43d83a902d50f2e00e8b710783296c53f879514960ae40398428875322942b9438b8f2a33a2184c1b50b1e09f41e28308806f00dc3c542ef9f121c440a787df069a3edc7888f2506c21bf436c82f10d3a16547d78f9b16d508d60da83190eaa0bbc4d4857883cb0d1449c40898b522de433e8325193e095c21380890862079411a434f8c261b0434c834e86af2de42848433168e131426b87890c4a1d0c0f980610add0c4e40d861d071e296c537897e82931e4c0a44309878e263452c4149925a052215cc9f31979052e5bc8b7102960ae426482ef17a21b146508430850f2ddc282838f0b1e0acc16082d9102e07cc04b82e103060eac1f38409079a0c4c143868706110c4e189835684330ddc33a41bd882629a2029c2b10d3500765bd8b7316ee187400e805d00a6103c0de8b7906ea0864271813f129e0b7e2c7887d097d08665bd8b730b1e2ddc029861d003a01742078b7906ea1e541c788a70b6e0ff41ed8a43146608620decb7707160ea416f405396f62de45bb80530eba007433e8b730b1e21f40de8b7316f60074029858f0e3e2b741e041bd96e206f43b484be87832de45bb875d00ba18741c7843305662e740f9842112fe119c10cca6d07fd014e5b98b77003a01745bd861d071e120c1fe842100a601bc10c838395ba30a210ccb71030a07ae18c81b503d5007600e8b7d16f208641ba867d07e62dec10c8b790cfa00745be852915e22ddc216838303f100765bd8b7904320dd45bb8b730b1e00743ae84e3027e0acc0f94083863a334200ec21916f62ddc5b9858f16f20dd433e861d0f2a020c00d801d014a0e3c086896514b6284c59d8cdb14622912041cb7704322dec5bc837509aa10b41758b710cfa10642a28383010508665bc8b7b02ca08645bd8b730b1e2de45bb875d0cfa0f043b482b303e50f0610c8b7116e62dec1598add0e3e296c50b887b06ee2de42198b7716f61d745b9858f0cfa07cc04f84f308c20cac1d2823309dd0ace5bb861d00ca0f04159421996f219f45bd879514b6086400d80a512e20f2c63087cb030a0c64606421996ee2dec5b984cd071e296c3ca858f16f219f430e842d12e2120c63083cb030a0c640da87690a6a086452d8a1708320ddc27a42198a5607cc03288eb07fa009c5d281eb0bfe08643a18ad908262e7a158c69f04760ce40cc82b7056114b63438a688a570db421744f58a8a16021e5c79512e22a045bc8a5b16e62ddc630817f007a120c5bd838f0b1e) (ReplayFast.packedGroup 6 0x6643b582ad026d044e0b88b728207058438a8738803300e400c80a596ea00a200cc10316e62dec00c8b77014a147a081c03916fa3edc5b9884300322ddc2ea8e311d6e381468d86f516ea180c37784851b721f945238b9917ca222c7658b5b183a22445bd8f9b09120274089808d1f120df47a3810307d9044e01c8b7516e600645bb8e311b72346c37a87e510863e6c5bd8489013a2de42508f091f6e175475b8e050c061bbc2428a4717322f944458ecb16b6307478e8da50bb62f0c4f18ebf054e064416d8f1102a23c94083810306f20dec2cb409d96fa3edc5bb85d51d6e381468d86f516ea180c3778485148e2e645f2888b1d962d6c60e8f1d1a5e0ccc49c83c112162de47848da513c612843198c1b054e06443ef8c0b1e221ba43758c0506b20d9a00cc0390032016e5ba802996e21e544e9880f101a296c38f891b01922df41258add0226039441a8a9f13e21154317887f08e5006600c8b7b005204fc5bc402996e6006403381b5067e2dec2b785f50c3a144c01481dd070624bc4a487970f4625c45098b79132a016a014c03916fa3edc5b9801900ce06d419f8b7b0ade06cc1c78513108638c475b8e051a361bd45ba86030dde12146dc87e5148e2e645f2888b112236942ed8bc313c63afc5aa8ccd16f23c24676814f017e02743ae8949103600a40f9409d9e8e02bc7c48b31013904fe5b98067036a0cfc2b781b30a260dac67680fb017e24bc315802910a5027654a832a805307644e840199c62346c37a8b731b721f945238b9917ca3adc42183331786278c04e8f09029e3c745bc84a10fbe1e544e9880d101e296c443803916fa092c00c8e0516ea180c377848511163afc5aa8ccd032222445bd802912ee147c5478ecd0fd21f8c76a8bcf116a13fc239868c82271e543dc8a5b034d027601c8b751c62346c37a8b731b721f945238b9917ca210c1998bc313c63adc70286030dde12144458ebf16aa33340c88019127234bc6d286df16a60b6c014cb791e123c44083837916e6185c0da8b7d16ea224478e8a5b16f63e6c2938977071e3d1c28f8a8f166613ec601823716622a5457f8c6106562c1424681670606045424c8029062a079c19087c4803338c475b8e051a361bd45ba86030dde12145b98db90fca291c5cc8be51116210c1998bc313c63afc5aa8ccd0f2a1ee401c8b7d1122296c7db809d011a0e0c1e081a71f122de47848233029e2dec057838f0c3a06cc7a382b3003221a40898b9c813b00e47188d1b0dea2dcc6dc87e5148e2e645f2884306662f0c4f18eb71c0a2dd430186ef090a222c75f8b55199a064449c8d2f1e3a296c6d286df16a60b6c5bc8f0918c23c44792810706f22de42508b7d1f6e2dcc0da8b7511222dec7cd84890e5e1b64178869d0b2a3ebc5b58c031f12282c5988a95172602747a3860f15fe14143ae81f713e6298c5158c69031e1d2c4ea8bd105be2a6c2b884c5027d0df65bc8f09090e02ba1bdc8431c620fb460d40af96f63e6c24480ae80ff01fc249423796f63e6c244872f046d0d9e6018379036d018e52d897f0cea1c8c38a8377007e14cc10181f30c56018a1afca5b18c22324547433794863184464432b96fa0e7416b88b0817f10e405f43038bc217743668b73071e059c563847f090620a2059c1cf036a02ca12ecb7b071e187432a423586722e0a0fec341186d069e38f891b10de07f20b9c4e506421b8201cc17300722ddc28f419f96e220bc5ab417395c22dea084ca9919b901660da8058820f3c74250825c807300e43648b7903262dea072cb7109d2067a01ec293111900e601c8b71007a03945bc86cb03262dea072c0a3083103263ad8456807b2de40b28b7a80732dec5b981b516f208d421b803d0d220e3c30e80c900722de411a81a716e61a440da86cb145611143658b730c3a1a440da8437020e04243a4865f08b6114c43e8173032a03941d240398906296c40e86a7091a196c63c8743018e2c54587849700722dd402e81f90b12294c46f81b084832dcc033833f19da26e2064c16516f100a60148b09019108d611a841483fb07f43b0842a846b13345bc843f0d9619a419b8b7a83ef1d740d9887c816702cc5b841a7807a069c0088b72834f13340d3830304822dea0d3c03d16ea223442f886103ed00f65bc836714b62dcc01e8b77089d00f65bd8367003a0cac1af803d0c4608d40d38437103a1a4452d81b5071e12544a280c70cb61afc35a837d0c8a2c5458785a30a460dec62a437d886e19bc1f0437b867a05721b3c6cb00790d864308ac086bf151454a8c7f16f50cae20a86cb00790c9609785c319390c7e2508876863b1284389403d96f62b8401e430b8bf61f02177c8e9107103961778b72816b3c4479286f306c20de43748359063d00f600e80b516f62b5453086910eda00f42598b78807b1a443d08a6114b600f40bf8b7905262b3c56040b5846a31c405a8235088a042408380e50f510bbe10e805d0421039600e8a95016a2b5411a8b7916f629542eb8ac116da272205ac0b517de2dea05ac2ef1f6e3d1c00e8ad51a361bd46f883811d6e38c42428235063203b454a82570df22b046d28a8916da2dcc6dc82770bb61f1c2228843113e37e44158b9b1a5e1fd45ba8e0519962f9449c851f090627e45bc8f091e3a0cec75f814f1116048c2508f130522))) (q (q (ReplayFast.packedGroup 6 0x2a54318401980720064045815100222dca0a8cb7d0999022e01c8b7d0032022c00e8ad502ce2de401c8019011600745be8a9515aa0d8422081090f42296c2618b7b16e62b540a8416796ee07a20a3cb33026f057c0d3411f96e606d419f80670a0a0e3c560853719da23ec1dd41019e263c740a787df180a1ba4375837902cd022e5b9801900722df4045801113d2263c5b980190116004401c8b7d06fe2ddc5bd87a114b627a42f4827d08820062072ca95113501d61948b730c260e3c1df8a6f0b9e0d3c52d8ad504ca25fc08f83770e4601d40db81950201022e00c803901162df45bc80e516f61c3406540bd94b62b5405e87bb105a33aa072c4410031022e5b98b7b0c262dd404581b9067204da045c441003101d65b981b9071e18444ce8b1f0d0e1aaa029cb2915c61a92028c50516e6185c1df8b7b0c5214f41c781990d3e14fc5ac865503a201941ef8c4108f1006601c8b7d0032007403a8b710e3e296c0fb808b033e014c04586cd00a22ddc28f40538df2095c5c98a950706270c54481d316e6134c26286c50d762dec12c885d10ae10a45bc8377124a30545258223035e07c44818b750b0a2cfc1db4051811601440728b7a80a301d46d18d1b1b722dcc04586cd1e8e00e41048f1d1c623adc37a80191be20e0424280ed065e20ac5f2888b16e234bc49c847f00a23b3475f8b5b199a3b540c8814705b628841bc817700a62dea0bbcb751c0a077c2008b791e122ccc37484a10dda3e3c37f821681cb2dcc5ee831708fe2874254405396e6185c0198052811701d45b88019003a00e45be808b01ca099c12b4129985226544b840e58116006400e807516e207dc01c8b7d16e622140e6879503ca0392045c019003a01d45b8803916fa1e5404586f9152a0e0c0e98b73033e0f042148b2519562a041db8b230e5204a2045c08b16f5059e1ac816681cb05fc072408b803201d400e8b7100722df40458b7502ee00e400c807516f23adc7188d2f1b46346c0288ebf04121bd46f880ed065e20ac5f28b55127236e404582b516a60b6c7028b75070212144458ccd03223c740d18b791d6e006403a8e311a5e368c68d80511d7e082437a8df101da0cbc4158be516aa24e46dc808b056a2d4c16d8381090a222c66681911e3a38145ba801d16e22dcc0e682150a0a0efc3ca8a5b15ce1c7c2b08a7f185221ec5bc8377137a266c219847912e6017411f8233074a28b449280c7098e0c144fa4215856e30141bc8f131e4a0efc309838f0a0a00d42028ecd0072000a0d1cf470a3e0adc148816e82ef2ddc056ca5b0e3e2b9c43d8a7f0f2a07dc54a8bb30572314c23880ad0ae6133c508416f89423d1c51083791f36300c784828e8007128478e8f9b16e6184c6dc89391a5e296c573871f1d6e346c1c189c310f6105c6448f0906ee1c9c001861f0dd21cbc1ac8c031f5e1aa4178869d0b663eb47ce8f8f049a149c43183f51225022e5b98613039a006403a879514b600745b88ae70e3e0ce42588903061a05bc405808b16e6184c019805281172ddc04583f9106e068c0bb866080a7149c029420980722df426641f795ce25342ae41dd98b218b20dbc43d0a65067e535863882af163c471412996ea05c45bb407580ea2ddc0ee851e80eb00e45be807503ba334a03ac07516e5018e5098063123e26f423c407596f60e3c0ee8b7914b6196c50984830a3e2a3c00c801d15aa067c30b81c30632055c2ee85e1096e321c15f80351186047c03a85dd0d722dec30b8209060604a434387c080eb0c3c5bd8617038616243e5807510a5055e0ee8b790a3e00640cf8b7b0906055c0db8319013e2e020dbc7e7096e16d208fc11f036d07760cf8b7303b31b341848b7a833f296c7188eb71a361bd400c8df107021214076801d00722df47db86f916e636e442187e5105637e45f2888b03b23d1c12b8da50bb6339475f8b55199a133478e819103ba0064718803916fa00745b988431be2346c37a8db90fca37e40ec82571b4a176c67280ed10562f9475b8ebf16aa0e04242888b199a064478e8b9b1e8e2e4c5b68ad50df23edc5bd8f9b028a144c1a483ed018601642fa8e050f2e1e8c2558b6712e22de450982c5134e2d1c3ef8123033d07765bb82a70e360b6c5bd8f9b028a288402c83790c3e2ccc0b3419f8b762884599819e828b3e6c5bd8b73108637c468d86f51b721f946fc85db19ca03b44158be51d6e3afc5aa8381090a222c66681911e3a2e6c7a3801d1a5e24e4547851f13f21e444fe812316f23c24599868b05b63c442508a21042a0de45d881670e06051430f41d99c623adc68d86f5003237c41c0848501da00e45be801d16e636e43f2882b17ca222c6fc884317262db456a8fb70632325c4a48b751c0a0cfc697833316f23c2449c84cd194a3394287814f1e3a064425081d916ee3b2c15385d510aa0f043718f9b1b4a302c05a41d9803200745b98b7915aa2dec0a8c319030a12b40a841b796f2126420d8219124906ce1c78034834f28840cfc37902cf300c0db41518eba06cc0fb81f307520aca00cc039003205420b0cb7d052a071a0a8c4cd16f9044e2668b7c803300e45be811316ee058400c811302a1058665e89f10572067a0a8cb770a3e325c5b941138226006209fcb730c2e0e3c34f81990a4e00cc176848d0176114209bcb730d3e) (ReplayFast.packedGroup 6 0xae40f283290ad627c453f81cd00a603941738a8915d62bb45bd858900a2052405e405196ea2f840cc810d07a6240434f8937119e087c10d80c701761ffc0fc88ab110208e4306403982ce2de42508f09003a000c5bb8a5b0e3617545b98ecb1e3a346c37a8df1070203b400c8eb71c62091c11d848516ea3814385850f0e2200e47db8ad51b722dec7cd88550fca20ec6fc8be51c1e2cf4153806300a22dc46d2884300b2176c30f8b670cf60402031c0031c622ddc00e801904762dd401c8ad510aa38146f88b731a361bd40b38db90fca37e47078b3d054e3c24076883b17ca18cc7cd8fb716f2128478e85d51d960e0475b84850e16143c3888d2f015a24e45b88da517b6210c05a4051952a1be452d81f70e0210a41c1879b1322292a01cc00316e600e44428b770a3d00e65bd800316e62ddc00c823b0a3e11fc5ba801d015a0c245b84031817e142a001c03900062de40b3801d0032092401880190072091417a8243000600743158ad500c6006412282430c5601445bc800302ce007403a406396e6019c289898f00c62dea018cb9315aa2a54220836110be00c4219811f16f501d65bd8b7300ce144c03a847880a3110401ccb730006019c0b3851316f212847848eb71a361bd46f8838101da36e43f2882b0e0a37e478e801d003238c4123823b0486091419f8be516ea38144458e0f0a1e1c4401c8fb70df22b5454a8a8911a20e8c663805116e23694421815b04361d2c2ed8ce516ce3afc0a787df010e04245448b7914b610cc40d84c50d761b1449283771866182c33a81f9083e275a084cf4702122b5475b88551f361b8c3728fb7026e2cca084c12316663e6c09b408782ce2de45b9801d000600641218245007201445b8833f00ce2a5456a88d10df22a241d1874b0542066c2898a5b0492137c201879701fe03ec5218b3b071217443fd40518df2019c12b83831036266426e8b7a80732dcc00c8003048a090c442851f09522dea001c01900060bec00180190c96059c5bc84a11e123adc68d86f51be20e040768b731b721f9441587051bf23c7400e8e3104762f94702888b1c1e06e42878aa30e223afc0a787df007201447db86f9010e059c0018a5b16f20144630801d0df22a2454a8ad516e636e42508f1d1e123adc68d86f51be20e0407687e510561c147188be51116143c3888df9003208ec7028e0f03722a8c75f814f0fbe00e417982e5098a042454481e314b632f43058b7b06ee16241d28c8c82132dec262850505ca0bcc0f1823b16ea192c5bc8b7304920e3c1598589102e0e941958925150a0d944a9408784ae36940a2405196f2006400186cd08fe120c5bd8a5b18c22dcc12282430c560afc032881706da1d5a01cc019047638c449c8d2f1e122de40b3801d1d6e346c5b882b50dca3c4408383790072006411d8e0516ea38c4325893902ce3c74366847f1e8e0adc59981771f1e1bfc10b4039810e095a001c019048e000c0b7844100a200740c88019152a2b541b0810900622de43ca8a5b007e292c5c98b6d18c21be4544824900722dec350894500ee2a5456a8243103606820c8c01904762dd20bdcf9b020105be0018fb700a23b340b38b7909423c2475b8d1b0dea37c41c080ed16e636e43f2882b0e0a37e478e801d003238c411d8be516ea38144458b5b1c1e06e4287834702461c443ef8f11020e0de40b7801900a209141218b7b10362de45b982b30c4a07ca0b7cf4704ae2ccc5b88da5034605ea043c0190486091440d823b16ea091c00e86f9152a1e541248b7116f607dc3808383033e10a44ee877503a600e46558a2f08e5000e5bd8087032e05bc00c800300a22de40b3801d071e24b452d879516e609240e6861715aa23542418c6103220b9c121824503c6162431583a50f9623ac1e488b1018e01ac0ce88a90649021e0cb8b7902de000c00c8b7b16ea2dcc0e6879514b60e3c34f819911aa0cdc6308c79128a0a6404341978032091c00c819702de2dcc1df8951003a000c56a8b7900a20efc5b981cd0c2e2dec0d0c2e703c624b421985050f2a2dcc52d838f056613742c483e7102e01ac1d280010f3a22a44588325105a16120cbc01904762dd20b7c4410007000c5bd8b7300320914121862b171d000e0b38b7909423c7475b80511d9a346c37a8df101da2dcc6dc87e5105638c45f28b5b1e1237e400c823b1c0a383c1a387df07021c14445850f0e2206e40918f11020e0de47928b75048e24e415b86e906b205bc00e8b711b72006411d8b751272381415b8da31be22dcc12282430c56091c30b8ecd02ce14145bd838f07ce00d40014051927234bc0b38b7909423c2475b8d1b0dea37c41c080ed16e636e43f2882b0e0a296c78e801d00321c6c28f8197003a077428f8051029202f2028c16716f210cc0288b74832f3edc37c8ad5152a3e6c5448ac1078207a45b88da5034238c464b884316da164c75f824717ca2dd470286e50b622d540cb888b104a077c5ed85690de204020f2cb710e3e244442c82d083bb2dcc0ee81d90a3d077e7d48fab108e187c55686d1067a078a0eec019047600745ba80ad16e106e66dc8b731272077a0dbcce510860d120d7cf9b026d068e0bb88430675064634f829f091505de78e868482cf007400c8249048e08ec5be8b75168a27a401c408b96fa0774318403996fa)) (q (ReplayFast.packedGroup 6 0x2dca014c019048e006411d80290006008c5bb803116e900a600c823b000602945b9884300463c247188d1b0dea36e43f28a4719ae2f9475b8ecb16b62ddc2ea800316ea180c70286ef090a1c2c287803d1f6e00a400c82f305ca2dec7cd80591f362dec5b988431e3a2de425080231e1238c468d86f51b721f945238cd717ca18cc3ef8b770baa3b2c75b800316ea180c70286ef090a1c2c287871116fa00f47db801904922cc437c8a9515fe2a2402d803d16fa008c37c8a89003209245bd8a9500062cc457f8f9b16e6210c68d86f51b721f945bc8e311e8e00ec0af809c80b704dc59982a713c62f0c199803b0a3d01667c4848906fa3d1c04e826b048609141ab403d80462ddc23f80298052008c5bb851e8073057c0d34029803208ec0118b7700062dd4014803196fa27a417481610f3e2472014c03100522dc44c18b728063006411d8f1d1e12008c68d8939005236946978b7116e6210c7188db906a62de42508b751c0a306c60586f5065e291c5ae890b0bb22f945bb85d51d963adc36d84850e16143c388803100522dc40ec8b7280633c2401182a716f2128475b8fb702be05ea014c019047600c45ba8003005100c6011803116ee2df41e0403196e60c245bd40238046006417d8019047600c201bc069006d00c6011801917d2000c5ba802916f2008c00c8be900622dcc0018b75007200f4289806705e60b941248b7b0a6e0e3c676819b14b6207463087fb0ba100c65b9803d00ce008c00c8be905e60b940188b790006092435d86c500b22dc438f8add16f617d418b85370336018c5be8b75168a12ec1e887f9019a016a031cb730c3a14340ae80bf0625016e14a809280b3008c00c8be916fa133401184d316f2006401e850d0d8a1aec17982e516f62dcc03385f500b218741208b47071e15bc34387af037a2d0201ec0190476008c00c8be900062dd40148f091a361bd45b98db90fca291c36d8eb71c62121449c8d2f0666242c2ec8be51116143c5bc800313c6053c18e8b75004600645f480311f6e210c01e87950032090c122805b10362de40318b730032008c17b8a1f00ca21e44218f091a361bd46dc87e5148e1b6c75b8e31090a24e46978333121617645f2888b0a1e2de400189e3029e0c7475f8e0516ea246c48b8da50dbe2d4c788831f16ea008c00c8be916fa00c4001863d1f6e2de452d84cd0fb2041c407837913fe01d45be8c810df217ac0e9847280eb3e2437e86d905e21a742ca8faf1f362daa031c4330032008c17b82f316e60154032887903fe00c436286bb00322fa45be82f305ba0b945b98b790006296c26280c90fa60a5405488a11282088c0c0405b8032008c40b8019000609a41358b79098a0db44b2403d9e8e00e428f8f1d00a200f4018802300322fa47188fb70006092468d808d035e369403a403d9f1202ba011c02300062dcc00881510032296c1298b7505d200f40a182e90f4200f409c844280470064123802280a732cc2168adf12f61602011c01904762dd401180030051008e00c823b02262dcc0118067000600645b9833f036a2de413582690486137c07f80fb16760db42308ced16f5008e7848e311d6e346c37a8b731b721f9452386db090a335c5f2888b0a1e2de40118f8900623edc0018d2f066624e448589e3029e014c5bc8e3116e6346c37a8db90fca291c66b8be51d6e3c240018939066634bc48589e31d7e2d5436d84851116143c78e84a10e222dd470280231f12210c5be80311f6e00644ff8b7b1f361d7415186e5183636941e082b3102d014e7a380ae8047000c00c824900462dcc0b88b7909423c747848e311d6e346c37a8b731b721f9452386db090a210c5be803100a6095c6d285db178617645f2888b0a1e1c4454a80190492000c598839d0d420b5c52d8f4702be3edc70289e31c1e053c5bd8f9b00a209040d386731666113c091405396fa000c5988b7316f2006412480530a0a10cc0b98b7d152a06d41ce84d90c461a845bd895914c631a43f688bf071e2fb40c784a3074a17ec20e87ea80a72de45be800316622a545b980190492098c1218245086606d41ce86a116f622fc3a68157036212fc1d2404196e6126424e822301bd00c600c824700622df4266403996fa27a455781c6806301045bc80390032271c055836b16e607340338617067e082c252851316f60e3c28f803117fe127c5eb404180a600e428f8b7906d6296c00c8b730c2e2f9c12782511032253c3158065136e082c14e829b00820e944d78a130cb5014e5bd8b7d0072147c75b800300a600645ba82fb1c6234bc68d893916e6096c6dc83331216278c7848e050dea180c3778485148e335c5f2888b0a1e053c02d82e505e6185c0f188430d861ae43ca8a5b1e8e2de41c7858902ba2a3c5208c61095e0d7c3e586a100ee018c7c48b7900a23c74250871114420de430b8b7d1a363e6c5b582370bc22ccc47580e300d601946d280cd15f101d60718b3280c72df4081855880a72dec5bc800316e6016c1b58019171e0f0c40b40519e3a12843ef403980722df4266403996f22dec4bb8505000604fc02d40038032000c1238b7c8007000c5bb801d0072014456a81e880a32dec01c816716e62de402884410f42296c6428af7168e184c0e6864302b613b2028c16716f2000c5bb8b730072007400c851f14b6) (ReplayFast.packedGroup 6 0x245708b7a803b007401c8b7316ee00245bd80030d961e5453f8a010f4e27c4019802080732dec0b28b7880672ecc28d8ad702b1002600484cd16f9006600d801716f6063c43a400980322dcc0088b7d003a2dcc5bd800300421724386800880632a545c98ad514b60d8442f84c2805314fc01c400996ea2dcc19c8b7b03321a7c15280c1047608d40448b790f26000c30981cd076600cc0e48063074a002429f85dd06de1e04526826f16ee296c2e2844c803300640018b7b16e6008400e8b7d152a2b5c01d8ac10052000416c84e914b612ba014cb7b00320074014800316e6008401d8b7d152a2b5c560825916f2159c2c780c3067e07cc03088c7041600c45bc867d06ea052c2e3403b803200a45bc856700062dec5b98021018600745be8517006100e60ca824302f100c63ca8b73067e000c6488a9515ae2ecc50088d10516231c4f8803f09d21c0423882030a8e0ecc0cd898703e500a67188d1b0dea2dcc6dc87e5148e00646f8882b17ca1b3c6fc8f1d16f6000c6978333127206dc383803100722dd4703869f03320ce411d8171031206e41528ecb00b61b8c01481bf01ae3b040a982db0de200f402c801916f600c436686bb0d8a00ea01ecf1d1f363d1c0a3403980322dcc5bd8003004200f40258019007a2df400e8a95008e10645b9800316f600c40e686b90d860eb401c404b8a3e2dda010cb710c0225a40da876706321d1c223858f16f2012c1ba867d167624943b483cf0ee2008202ccb71036a18045e8876706322dec2c786bb0d8a05ac157842d0e86128c4a4838706e20e9c0fa81fb084614b432a403d96f6006401886cd0d761b1401dc01d15ae2df454a800305b22dcc2c78b79013219f40f9828703fe2b0442b8c52805300a47db403994b62dcc30e8003114e0e3c2058b79103a321c630840d07b20f54492849d074a088c3e0818f011d00c67188d1b0dea2dcc6dc87e5148e00646f8882b17ca1b3c6fc8d2f066624e40db87071e3a3e6c5bd803b00623d1c02c8b711b4a210c3c88ec1007a2d54666815305b61bc45bc8b3301963edc01c405980622dcc00c801d16fa000c5bd8ad7152a163c3ca83af16f20dd402f800316f62df454a80590831017e5bb8b1d1402259414588d113e2027c667870080b30734139404796fa2a543ca8a010f922ecc53f89f113e6294452f805f13562bb45758973101a08a2018c03b16e62dec001804716e206d418c8031060d011e3ca803b16e6006400e8b7b16fa000c5bc84e3047a011c5bb8a7f00b2000c5bd851716e5016654a8ad7118e2b2446887b715da018c660872914962c8c5948b2b14a225cc40389a10abe1dd43418700808f000c5bc8b7316f6055c23e403b9c62346c37a8b731b721f9452380191be220ac5f28df91a5e0ccc49c81b700b22dc4421823b1c0a06e45ba8da5182e3b045aa8069007a0b6c3678707199a3c740a986f11e8e28841bc8be31f362dec0018b79166600e46018fb7076617dc40b8047007609c412f81771c3601ea034c05900060abc5bd406396e62dd411a819906720ac4491405980320914121801d16fa000c54a8ad700b21e5403183db072e2b045bb885710ba29fc2c6406380062dec5b98019003a2b5c02c8b7916fa2a5431288170772106202dcb771d9614ba02cc019048a090c5f18b73003a2dec00182d9109e21f44a7814b11f20cc41a08b7d16f62a541d78b7900e60d2c46384db0b5211b423584bc807b000c28f88d68077090c122800316e61e5458d8a2700ca204c4b8403185b20b8a014c0c116e60ce45bd81cd0392177436a87d080472dcc5bd869f03320ac4438401996e62dec5be801916ee008c124889116ea08d434f819906720ab428f802916f609245b9889116ea0ce40cc869f055a08d444e8add0556231c46887dd124500a65b881b504aa0c845bc8b7316e206d419c8b7b03321a7c5be8003086600a456a8a95118e240c491874b070e03f41b78b61025613f428389b4804700645bb851f16e6008c001808316f500a65bd82eb0005008e5bc801916ee147c5be8a95004600ec5b98b7d152a02cc01180290006138c3b18a13006100ee1b18b7080630dd418c804b124900a65be8a9506c5008e5b98b7b0a2e000a00ccb7316fa0064448817116e900665bc8003082238c468d86f516e636e43f28a470db62dec00c8c911a5e0ccc49c890b0bb22f9415484651d9a00a40b889e3037e30747c480231f6e2df4018800305d62dea018cb71105e00c448d871f000604840358a5b019a221c064829516be1d42018cf4706f900a65bc8b7d152a1d8c5098b7b16622bfc5b980b30006006430e838f00522dec0018b73192218741c781210a0a23cc634806b05c2031c0c78a3908ea195419e807c8053120c40e8b050b6e31e402e81f9031e298a011cb7b00062dcc00c861d071e0eb4293851710c6120c0d28a5b16f2101424f865b06ea31841ec807f172900665bd801916e62dec00185170a3d006600c8b7316fa2cc40c58a9501662bfc4d389ab0ec62de4509802316e618741c780030482147c1d588f31456141463480c7093611d4203833d0b11008e2148b7080332de45be801916f60bac001401996e20f02001cb79000600645f480308007000c1fd8b7a8007008c5bb800306fe00a2018c0030052008c5bb837f16f9000e01480030022)))) (q (q (ReplayFast.packedGroup 6 0x21ac33e88f6803f36e40298df1175a018c71887a10061004e0108b77168a14140148b7b071e000c3508057014a22c42458b05003e012c0068013040209140388b730c3a298c05480b916e2035a05cc2e1063603dc5bb8add02c6236c46881e719521304103871f084a0ff44348980809702940108b450d42012c5b9401f8d422dec5a2802116ee029400b801f0b5e037c5b940a987ce00d44f3404b96f62ddc5318195031e1874282838f0096206c41440a580421a845b98b7716f60acc61f8a6280af2d14350802116ee14145bd86110a4e23741df838f0b4a20a42198b7880972dec5bb838f05662142014c54500422ddc350802904fe2dca014cb7900522c2c00180070cfa029c18d80ab153e00845bb8a5b0096196c40d8201048a1da45b8877f0cae2dca025ca5b09ae196a014c003000e0c6c05380ab161600845bd86250096000c0ff829500422ddc38e8b0b119a1f340bf8a5b086610c44b680570051012e40b81f30d1e08045b88295019a296c035865b09ba2dca014c59d16e10086025802116e200a453f877901332c2c214404d96f6063c30e806704ba034c106404b8042000c0258b7115ba2de4053867d01a20ddc2b0404b9696000a023c23b0cc9008e56e800301ee0c6c5bd823b01e206643328339158208bc2a2835d004500ae6018735008e012c1784021809a00a401581ff01320084001802b0b3a01ac5b980e70086013418d8b79014e139c219871f141e29fc4b688110f8625ca04cca7f05160a542148778805700845bd802b0c4a2de2015c003000e205c3478b788043000c0c28b7b16e606d418d86a1004201244ef85ff0bf6147c26b84cb0fda02a2010cb73009a00a45bc800316f600840158b0b085100ae3bc8a7e8043008421984e7000e061433e831b014e0a0c0da851912760324165875f0932010c01581ed061633b2026cb7900061a845a28b730052038407180a516022c0c5d78243048a1a0405c81b500060c6c5bd81851552013404c8743183102e60da800306362dec0c2804d0e8603fc05c878a809b001c053831b0506127c4b58085009a010c466811c814b310c0528a1308662abc16b40a5800602940c2831b16e606d407180290202000c273851e82030404001854501fe2112080c75f127e21146358bd10a96026207fc0030cfa06d418d8b7b0e8621243c58c4d0086030207ec00306362dec5318bcd031e2122052c00316e6310c05284e70a3d029600181b5152a0b5c053831b0149038e621809316e61a8407d849b16f60e1c00180a70d022c0c0718b0308661de453f40e3916223bc07140fb800619f40b48c7b0a8a183a071c37308d1038600180070d1e2de206fcb7b18d232fc12e40d98092087401c40d78006001c3478b7881a32de427389648197000c5bd85790183001c06040c9800e2de465a80c18d1e0db440b40bd96f20db465a40a981ee001c18d8b79014e139c219867d0506047406c893a80ab2dec293801902d20152014c0bd00522dc442e80a916e502f65b9802916e22014054c02916e2310c62980a9154215ca054cb7b0006147c28b831b01ee1b3405e874f015200a45b88a5b10de1b4205ec1cd16e502a628f800301522de2014c51f018200a435080bd0006061418d83c7078a0b0405d80c916e502f65bd80bd171e2dca064c5f116f6149c0018cd502d20412060c0290386000c18d8b7b18861a8407b80ef01e60fc45138001071a2ebc3d88a7f1426290c5bc8a5d014e11645b987b50336029453f87a709d22a744028a5680532dec0148b72817f001c1218996817b1b3428f40bb902e0e4203ccb4516f61a842468079116102d6068828281671ae419640af96f6184c29f89a2815b2dec309800301de03cc1f88a27134502ae1218b9680ab01540fc405f975a017a054c43309ce1b343c183c7078a251c5b940a596f22dc42b681850ea501561e381d100a9027e2ad893e813b1bbc36d86031be203b204ccb7100062dec56088c70376218c420409381262ddc5878a7f1649025e5b68c2116e5024e049843716f1024e0018007161e2dec5b9861d16f2233400184b916f2288c2b2861a80e708b4039408f949e29c2003c00716e5021e5a6866d010d023656f8add04e9021e0d58b47166a20c45a4404b8d3a057c025401196f63e6c244801081071ec44ec408194b6285a03fcb7b0c22173203ecf1d09422ee203dc49f091d01d660a85f280e708940fc400b85aa002a030c1b500c101a6111808080c707bc6738c751545016e0328210807b381c5ba81890ddd00465b586fd008e012c28a4009894200f2001cb7b0012000c52a8b7880072dec0018b790012091c0c9400380c6016c3ca810f00c62dec004805b0c921914320800316e6004430e827f071e207427d85b70d4e017407040638012018c3648b7b0a7628a45bc406380122de40018b7b0d9600441b480630a862d42031c0090d962de45148b7a80c3073c6338b7080bf07bc15e405b96f62fbc0048be916f61adc004869280b3112c122809680a72dcc5fa849080973ebc40f40479f6e1b6201ec5690e2500ee0d48052807307ac5b8403387c62df2010c6bb02e500765ce8b7680232ddc01c802116ee147c00e8b7316f2000c27180090d9600445bd82470bae15042a1887d03ce0a041ba8c9a803b00245bd801d048e064c5bc4021827a) (q (ReplayFast.packedGroup 6 0x2ddc04c824904762dd40058027191631ec0fc409996f2007c3478002812b000c01380888127007c0018a1316f60acc01ac31b16f202f401a403380662dca046c09316f901e6542810b0319017e1238b7d049208ec049808a806700cc5bd403f96462df2019c033044e0e1c02f800310862dc46e68dcb045608c456e8b79011a2de44218b7100f2000c019822710ba215c01f88cd00f502365fc822f0a8a01ec0b483a10d32234a03ccb7d0d2200cc66f82268067000c6e68dcb045608c400f803300f2023409d8135189101e602f800310862dc40508205011a37346e582210a06166c5bc8b4b0cfa0e9404a8429142627c45508295136222f4344403396fa1a445be824701420c6c281859b16f20e9421b828906b600cc03c82cf0d7e31f204aca5b0cb5023604680028127002c5ba406786362de40338bc6811b140c2cd807f8dee2de203ec9e916f901ee32c8b7880f32de4337843708c501de18d80e880e3140431a4067814e02aa031c63100822bd202fc0030b362de428183a5014e19f402f8965135a284c466405f96f2001c0538b4b063602ac1bb836d06e6089c102805b03aa236402f884b16f20dcc113820506ee2d2c1cd8add14e9017e0ea88d910962dcc5bb8617078601944eb812f15ba29d202dc3f1167602ea02bc9a512c9014e1f7864c80a32b845bd404d800623d45b9404b85760bbc5ba404196fa002c631403186360232014c02916f900be5be89f3115a18c2014c00b08bd009e003831b014e009c33e896e804f00a454a80070636029c473800b049200c40038b73005e072c03280290636029c009802704222a2437c40318d020e72017c007102e09145b9831b014e19f461c802716f618743b8863a8053001c18d80a70036005c0c1867d1642004c61c80270052091433e8b730a8a15ec5bd8817129e187402d402980520c6c5b98065039608446358a89159100a640b836d085e2dea013c0b701620a0a010c0b1003e02dc33e8282803f001c0014013818a02d2005cb79000601045bd800b005200bc018802f0026009c5bd802100162dcc3d68b770c3a000c0538029071e310c3508765009628fc410801f017e2dc2025c003000e0c6c5bd8c39031e0972017cb7316f6000c010800b004e01043508b77071e02bc053802f0026187400f88d480832de45bd8003004e0444009800b005200845bb838f16862cfc62186a10082000c0108b77008a2dca020c92d0f5a1f54025882115ba216c012852715960b0c46e8909074a074c19b8a7514ba0ddc49f4027800601040138013001600a40108b770832012e0798b710086287c5b94041804e000c005802916f6310c0188803004e000c003801300520104122899308322dc2020c003000e0c6c0058b7b0082000c0538b78808300ac3128b78806b205c5904031800e2de4312881708523252015c817133e07ca013cb730d4200845bd8b77071e004c0058611015e009c2ee88dd16f2007c40e402796f21a840108b7700562dec1c780af039a184400580030a4e0e841b5889507e2009c13685e6805f000c18d8b7b11ba00bc1228a2680570d0c0998114804f1a845bd802116ee0e3c057800b0a02126415f80791825007e27d8c8711d6230c01a8b3b162d002e001800b000e009c00f801314b6196a013c00b16f600845bb838f0d420f0c1de802703e602bc5b9402796f600845bb86a10a4e01fc00180070636004c0148c430136009c40182850aca196c27c893e804f000c00380ef16f600845bb86a10a4e01fc2d488dd0c220c6c5098297012a2de41c2867d16420c8c2b289ad08de2dcc0e6805d0061007e04c8c9516f1002e00f802116ee024c5a2800318861a8418d8245048618ac5b9800b14262c0c04c8b7916e2029c33e80fb030a03f4141401f800e000a005c01300422ddc3508b7316f618741c7800b0006196c27c893f013e152c2d2400b8052310c0058803002600845bb862b16e610640018b7b16e207840c280270ee220fa005cb730d4200845bb800b0056007c1de8b7b071e02b4057862b000617845d1402b8bbe01fa00fc0130d422d140108b7716f60e3c5bc800b015e18ac00180a700560ef41e18817005e02b40e68b3b00f60104350802116ee2dec1c780290126002c057862b003e1ca44f882010efd01065b880b3151e31e44648651093212742e581270f820c42018c115008100be001800716f6063c12e80cf01aa0a32015c31b0005007e0098b0314b6196a005cb790016296c630400b8042000c005802916f22dec5a2802116ee0e3c00186a116e636e4003861d1be2012c69785130d56019c24683fd025a2b540268ad911a2084a005c01f0016119200fcb4516f2128478e8f090f0e00a40018b73168a2d2c56a8b790cfa1dcc5bd86a100422ddc531818f0c3a0e3c00f8d2f0a262cbc3558067091a0ff4096806f11a2084a00fc00300423b3475b8ad500262e4c0498b7916e6001c0538b7716f618747848f47168a0e3c7cd86a1090612344588b0513aa089c489802f00ba01441fe8a2108420de4015803100fa007c498400b9b72001c6f882d500160aa41aa8e3110562c4413b404b85aa014c4158be51c622c445b88da51086017a017c003000e2dec30e838f1d6e0c6c5ad84871dc21c0c48983e9158e063c12e8afb019e034c4ab821100ee00ba018cda31b4a) (ReplayFast.packedGroup 6 0x15a017c59f018900b60148b7110b602ba00dc02916e2006c0038b79014e127c33e802d14261cec04c89ad06ee285a016c00716ee2de433e831b093e029c52089a502aa1cec22e8b7b087203745bb80db00b618ac03282be8053263c5b98007030a0082003c00700522dec0618b7280532dcc5bd80290006029c5bc4029819a007c0018b71030a0c9c1f2800b16f219f454182830052217c430809717be025407a82cd00b100a60788003019a2dc40148b7907ca001c016854500c2026c01780cd005200b4030854516f219f45b88003064e001c5ef851f01d6139c5e28a370e2a050401d402f934a2e9c03a8b7900060c9c02080eb086624ec0a083a5010e2a24431402d80062dc45bc88af03c2010c0654029800e03345b8806d006a0104047807100160f940278029005e01dc01f806b052603945758aed1712249c016890480e303345b88b7900e2000a01acb7315aa031c0618b7a800f03345b88003000e2de419380a701f601ec5b98a7f16f21e940018725000e029c0668b71064e002c1f2892d0e8219f40da8a0508c6042c3a58a7d006a2de40538b71064e06145a5884114f208cc07c40fb94fa2dd2063c00b00da031c027802f00ee0a4a07cc39b11ed01ee53f8b790f4a000c39280cd16e20c9c0c2807b16e61d7c0da8c6a819b2dcc00180cd000a147a066c73f00c2216406640f596f2269403d40f194ee01f452d8a4a81df1afc31081fc81d30c6c06c8cb880c7002c03140e581ca2df204bc85b012d00ae06c802a81cf0c6c42440e38016161203ccac500f1020e07b808316f9038618d800281bf002c10740278006009c5be40db81b202aa04ec0d90ed1001e0038002807b027401e40d9800e000a06bc007000500860108b7c801f003c5be40d588ee2df2005c00b16f9034e2148b7c819f0e2c5be40cd98a62df2063c91516f903162618b7c809b013435b40bf82fe2df205dcb9316f902e662e8b7c816f33045be40b5809a2dba059cb2b16f902c62668b7c815f2fdc5be40ad955e2df2052c70d16f9028e3908b7c81372a7c5be407793e22df2039c9f316f901b654a8b7c80d72ca45be406195422df201acb750ede00d4346405996ea24b43ba868c803b01b400e403996e21d0c01c40558006018403b405392de281a026c05500a60134051405380960154029800316f2091c3478b71009a106202ac2470096000c5bc80a70cd61a3c18d8285030e0f72029cb7914aa2dea025c007000500d60ba855e800b00144138b74800b209c002843316f1001653f80a5039a007c1a8800b00a60c6c07b86cd0e9e02f401a800d1746091404d86d300b21e3c4a38a651146181c063806b0e560cc42e9868d033a066c0b6804b05a6001402a820100822dc41da871f14b6129c3bf405589c21f043048073042100d600f8055078e1cf40be803480ab02f436680f7003e0c6c5bc84e7014e19f4653884508c600ac2368054814b01445be405380a609240528b75015a228c5be86c70ff902b602982490f621b3449e8b72814b014c12487ad15a62dca050c47b16f9014e0298b75104e2dca029c0530d42002c5be86c7089214c417e409f872a02f204aca1916f9014e0288b7d147a18c45508a9f1179010600180410a3a070c02880f70d9a2dd45be89350016014c51e863115422a7c60a405396f601040018095142628e40e189db0486091439e86cd01ee2de4460850709ce1e0c27080a710e60cf43a08bf316e6118c1368053093a289c1f78894812b010400181c313b6090c122873d00a22df428e8b7500161b3407b89350c6225445b9404180822dca042cb770c2206ca029c4e70eb2014c17f407196ea007c19380a714f90106001807100820322038c003195e0f1c04287ad0eb2230c035897300e22de2042c82716e901c6273805381ea010c19380a7185501060018a1309a2134c22489510082209c5ba404f96fa2a54020402193d22ddc0298243001e09140278b7900060c6c0538021003e01c43408013010901c65bb8053001e013c044800b16f2000c18d80a7049227cc00f8a2300e218da042c617039a214c032821080a72de400f800306362c82027c01f16f2000c053831b013e013c00f8b790006003c18d8b2116f22dc406c83a501662ddc30b81cd014e284c121824504c2262431584630712238404a84f105960b1c04280530875027e33e828280a7144453480528133024c17c409596f2029c5bb83a503f21184470843501f1024e5bb86170e11013e00f8b7700060c6c5bc80a713e6003c038861713e2288c509836b1642161c33e80ab18f60fc4124823b048a205c5ba862b03fe00940328a1f0062002c2c281f913ae013c2b98205025e23da038cb79052a19f40ff828506d6205a007c09313e627c45bc8003014e0c6c5bb801f142602540078295154219f40ff8b7b050a0a0c2c380ab18f618741c78245102e28541b680db18de2b6c42481f90e2e017447b842107fa13ec661400f93e627c4001831b16f2284c007867d085231b40188c6b16e203043a589ac801f27cc4f8801f16f2000c5bb8a13158213a41498b710132241c5ba800b0d1e2de424f8b7111a2000c053831b003e09241218c8b19260a0c2308a5d09ee13c416382cf010a2f341bb8bcb0072087c53480710f8204c4249800f09bd02664f989f1000613a45b880d916f2))) (q (q (ReplayFast.packedGroup 5 0x3c614808110d20ddc21b896101de26b427b8119023601a2007c003008a003a00fc31b01b500760018b79087a02f200dc00306362de405380db0396027c4a7401380062de4053801300022dc400e803112ca004c5b9800316f2029c00d801d01c215d400f82850042017a018c06d0006034c466401d8cfa2de200dc01300da00045b88ad7158200045b8885d10ae2dcc0098ad700da006c5ba800316f202dc06f80e314ce00ec3db88cd15da29fc5d080a313421e5405989728037000c18d8ac1008e02dc5d7401380262dec123804c802710dc5bc400f96f2029c18d80db0726161a000c0010096000c5bc82470d1d002e04d8061003900060098003003603240c28b790cfa00045b98b790062000c06c8c7700be003c28f40018006000402480d900260c9c5bc80a70036061433e80c1013a00ac005842f16f500c6001800100920364009832716f2029c00d8037003600c40018b79014e00d42738a850d020c9c06c8001009201e4029807d00bd00de0c2867d01820274015800b085e2dea01ac07d04f500c603680350006020c19387cf049200c4187807d16e61ca45454035836a2dca018c06d15aa0d8447f81db0141002e637828280032de400180d9030a19f4009801b014e0274193802b018226b453e8b75001600c43a0828318de00d40008003119a01f403980d309d232c4402800f16e500d601c8b7280631a3c63d8117006a02e42bd401394b62de433e81850006006c2c38043064e029c06c80f30062070401f84e7196a24ec08e837706e602444be8a1714f200dc009403f96e60614058865b0902003a01dc00b00da013c045824900a900d634780a7064e092453e808d011500763d9800680372de4219800316f20364347823b16ea002c1248a13015a2a4a003c01b000e2ddc0b88b7280372dcc01d8b7116ea00d40038b7716f2009c00d800316f619f45bc80a7064e2ddc30e84e70a0a0e3c2198bc508c60e94054804900ba136400e811c80772dd405240358036001c5bb83bf16f614140428b730006006403f402f96ee017430b809313ae10841c1401b80362dca014ca130b0e000a00dc01b000600a45b8885b000e2b7406a80bb17f20c045bc8061014e19f45a5898f14262f7c38b88f703ae00d452e8a43005e06b40f8802d059100d60018a5b12d900b629087d68027004c0fc401b80062de433e802d0112006c01a800700522dc40fc809300760ddc040403b800e2ddc00d803503f201740168b7516f2029c30b896514ba13c427b8a4318c213ec4d6849d0076185c2f085e304f2326201dc9d7083a01bc19a81cd074500d65bc80a7006a0dcc5bc403598b6) (ReplayFast.packedGroup 4 0x7141418c3501cd002e5bc80010006002c5bb800516e5002e00186530001002652d865a800f1e8400380b50003003c5bb851f16e600240008b7116f61a7c01140098036005c0008da312b6381401e800300660024000801516e2002c7184009969600046d1895b01da00540078ecb16ee004c7c48f0916f23adc2ea8485024a36e4385888f10562f945ad863300120c7c1a68011020e033a00dc017002a00045b8801b001638c200dcdb91c0a00046d1895b000600cc44787bf169600045bc867d0006029c0078ecb16ee2dc475b8add109a2cf428f814d15ca0e6c23380d0802f03646f84015801e2ddc0288480801f0054007800116e22b740098b790cfa000c053871f14b602fc00b8061013602b465884e9182a284c0148b650ac606b4561812911ee07c416481d70059005e20c8b7c802b000c0008b71001e0c6c5b98b79014e139c07b801516e6005c007800300022dc406b801d16f2139c053801f06362dcc56e867d004e296c00d831b16f2029c05581ff00ce0e542cf83771969006e65882010036206c0158cef1281005e0b88b74802b034c5fc885710ba011c5ba806301c6134c21285870101002e0058820801f00545b9800f16f2000c074800116e219f40408377170d00565b9800116e22b745bc867d0006029c00a801700ba)) (q (ReplayFast.packedGroup 2 0x194c5bc400796e6000400c800f000e002c28f40079426000c000800716f20c6c05380db039a2ddc1b583f1001a009433c85e1005e0002006c00316f200041b5831b014e036c33e8773039a07e4465805b023600341e180651399003e0018001039a03645bc80a714260c6c5b881850cfa1dcc06d809d19c2) (ReplayFast.packedGroup 0 0x4003800880030004001800b16ee00145b9400b8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400810240000004000a000000000000020008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400810240000004000a000000000000020008000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400810240000004000a000000000000020008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 157, 159, 174, 202, 205, 212, 219, 230, 235, 250] 0x40008400810240000004000a000000000000020008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j9.mp hpred)
