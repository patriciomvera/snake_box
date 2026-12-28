import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be33c6388f)) (.fork (leaf 0xc217c2b81f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x15222414809)) (.fork (leaf 0x1762744d893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf21d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc6d8623e)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17e2ec578ab)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea15422815) (leaf 0x12781e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1bc33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba15426845)) (.fork (leaf 0x15629451883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd5da4246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb6565234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x16625449883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xee5d53a8)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e434839) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xce595242)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678cb)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe75c738c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61b43584b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2022043f861) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b1360)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbf57723a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12d82a)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21dc39857) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x13683c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13a2444688b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c124e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021fc3d83f) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd95ab248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61d439863) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2644a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf25dd256)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844e899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd1d9c336)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb255d2b8)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14224447889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeadce252)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2ec4e89b)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4768e9)) (.fork (leaf 0x18624c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xc357f23c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfadee25c)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be33c4784f)) (.fork (leaf 0xbe16c2781f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ea1d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646a899)) (.fork (leaf 0x1da1b43584d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19623c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe2dbe37a)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x104a07) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124898)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8569236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a62cc49883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf05d9256)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619c31843) (leaf 0x131832))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x15a29416825)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x122894)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x10d18f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1298a2)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ba3344e88d)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x12622c41803) (leaf 0x145683504))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdd5b3364)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1141df)) (.fork (leaf 0xf61cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc157b2f4)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf85e925a)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021842e859) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2844e895) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x121812)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1101d9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1a233c668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe65c5250)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdb5af24a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61d439833) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbd5732e4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x87)) (.fork (leaf 0x1aa25449815) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf45e1258)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c22844e891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x123896)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10616f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb4561234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xecdd2254)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe05b924c)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc4d82302)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfbdf03de)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e31c4784f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc758730c)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1722dc5a8b3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13623c45883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe25bd24e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x1662ac51883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x102a03) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c437831) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11b806)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023f4768dd)) (.fork (leaf 0x1a625c49883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12b826)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xd619c31843) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c728a9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcf597242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe7dc838e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c678af)) (.fork (leaf 0x20220438861) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdcdb2362)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61cc31853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc05792f0)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x6a054)) (.fork (leaf 0x10f195) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf75e725a)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 12 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1be17c2781f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde14427847) (leaf 0xcb58f240)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de39c678c7)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2744688b) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1288a0)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12581a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbc5712e0)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x85)) (.fork (leaf 0x1aa2744a893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12c8a8)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635469853)) (.fork (leaf 0x105163) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422744c821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x10116f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12a824)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1da394568a5)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13224444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdfdb824c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xc3d802fe)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x11620c05803)) (.fork (leaf 0x1422644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xbe15c2781f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d81b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1962ac45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc024e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea35469895)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd85a9248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1d439863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb956b236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13a2644a893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf15db256)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469893)) (.fork (leaf 0xe61ac31843) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd159b244)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb155b2b4)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x11318f) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c63897)) (.fork (leaf 0x1d61bc3582b) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba3544e895)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c5786f)) (.fork (leaf 0x18622c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12689c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec39833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e88c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2402803004003004)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf95eb25a)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021842c821) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2744a81d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43a859) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xcd593242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be3746d85b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2444788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe6dc6250)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61b43584b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043f87d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11d80a)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf55e3258)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822844e821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd4da2246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x108a0f) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5563234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e4748d9)) (.fork (leaf 0x12e25449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeddd4254)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2ec568ab)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe0dba24c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11f88e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfcdf225c)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be33c6384f)) (.fork (leaf 0xc217c2781f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x19222424809)) (.fork (leaf 0x1b62744d893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1d439855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43584d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3ac578ab)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12789e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbe15c27847)) (.fork (leaf 0x16629451883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c437851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb6d66234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x110a1f)) (.fork (leaf 0x13625c49883) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234467891)) (.fork (leaf 0xe61ac33863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2744681d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xced96242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c698cb)) (.fork (leaf 0xde1ac2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe7dc8250)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c63857)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2022043f841) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xbfd782ee)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x6704e)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12d8aa)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe17c2781f) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646a859)) (.fork (leaf 0xe21bc3582f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1be35c678c7)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x128820)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd9dac248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61d439853) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd702de)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5)) (.fork (leaf 0x16a2744a893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12c828)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x103163) (leaf 0x106605262))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844e899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd259d338)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16224447889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xeb5cf252)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba36c4e89b)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4768b1)) (.fork (leaf 0x18628c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xc357f2fc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfb5ef25c)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d81b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b42682d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17e2ec5b8b3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15626c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235469855)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394668ad)) (.fork (leaf 0x10817b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf0dda256)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c31823) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x11218f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe95cb252)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de33c5788f)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14622c41803) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12681c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x116a2b)) (.fork (leaf 0x1e61ec39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11e80c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf8dea25a)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021842e851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x106a0b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x121892)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3746d8cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba36c668cb)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e18d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe65c5388)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdbdb024a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61dc39863) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbdd742e6)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744c895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf4de2258)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227448821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd45a1246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x10716f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x112a23)) (.fork (leaf 0x1a22c448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xed5d3254)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13583a))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1622bc568ab)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe05b9370)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11f80e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfc5f13e0)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de37c6784f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc7d8830e)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15623c45883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe2dbe24e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1bc33847) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee19c2b847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x10317b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe214426849) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c428831) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb7d68236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f4768bd)) (.fork (leaf 0x16626c49883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12b8a6)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31823) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x122814)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be36c6b8d3)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x129822)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x20220430841) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdd5b324a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1e61ec39863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x79072)) (.fork (leaf 0x16e2644b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf7de825a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021842f851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea1541a815)) (.fork (leaf 0x13a26c4a81d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xcbd9031e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xe21bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2344580d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe5dc4250)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021fc3783f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12589a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbcd722e2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf3de0258)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822844e891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x123816)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10416f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a8a4)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ec3584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10413f) (leaf 0x1de39c578a7)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15224444809) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc4581300)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfbdf025c)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe17c2b81f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x420740c815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3a473867)) (.fork (leaf 0xf21dc39867) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235464859)) (.fork (leaf 0x1da1b42682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba354668c5)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea35469855)) (.fork (leaf 0x1ce1dc33827) (leaf 0x133836))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd8daa248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb9d6c236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2644a893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf1ddc256)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31823) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd1d9c244)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x138840))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb1d5c2b6)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x11518f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61ec35863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee35c5b897)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x114a27)) (.fork (leaf 0x14624c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc2d7e23c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12e8ac)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c66851)) (.fork (leaf 0x10218428821) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e434859) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1be36c678cb)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e2444788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe6dc638a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac678af)) (.fork (leaf 0x2022043f879) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdc5b124a)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1cc31853) (leaf 0x128649276))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11d88a)) (leaf 0x1161b1))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x5b036)) (.fork (leaf 0x1aa2744a815) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf5de4258)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c69893)) (.fork (leaf 0xde19c31847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x20230440841)) (.fork (leaf 0x1c22844e821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd55a3246)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10c16f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13625449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee5d5254)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21b43584d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac568ab)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe0dba372)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc658523e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfcdf23e2)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0e331870886e321141b8437f935227ca1bdc6fb0df208421bac7c706810dce33f893e86e3210c108436f83ba08ea1b4c6b314f61ad211cc23913c10d0e42486fb0c06172a1a0c83d11c222f219fc9df0dea26b4384433d908e084219dc6f513cd0ce61198524848727841358242866f090c4f0433589ee279a18ec2e106390cce11386ef0c96191a198c66104210cbe4f0824d03ba08fa196c243147608f2195c3c1077a08520e6c32b13e207340de86b4865707040e986b4865300244b089a7139d0c9e4c189e6864b26ac4f343238c56276a190c36f06e2083218fc62f13b50c3617f830d063b0b64106431b8cbe191a18cc113022a085218bc7991246241a18ac4f306270db41b5820c8623204c4f141e393ca214c0f18856861b276c17f83f7041a0a8c18342ff93b60fdc04180e885fb0d8c1b0820c8533209c14c42fb9cae399a141c28319910be61418cc685ef0a0c66242f58506330a179c283198104e609c8bde85e304e45ee42ef82722f6a174c13917b10b9e09c8bd684d309a45e842e584d22f3a171c26917990b561348bca85a709a45e4426d84da2eca168c26d17610b3e1368bae859709b45d642c984da2eaa163c00b17450b161478b5085870a3c5a742c1851e2d3215fc28f16950af61408b2e850f0a1c58f42b9850e2c72144c28916210a461448b0e84f32c04148827915e50ade1488aee856b27542f142b193b2169a157c8b5153e22e2154c9ab05431ebc489429b907a0a6647088b2852f1af453586ba852b0da4106406780ce0832084c10913b90a2e66d8cdd050b1ec44f14283997a000465f427f810601ea022c307008a0c3a13bcb27165202462ef809113c909b65d38227175109a65e28665178d08de5da8a29176d05ce5f0817317c504e65e9822d17a9034e30580d313c103f65ca8b9316d628945b6400b80162e0c5c8400b852a03f41478b53051a2d141458b35050e2c9409c826904da09dc13f8237001639947318ab48017002c5614237846e2b4213fc28315b509de13f8ae884db09dc57c426984d22c2209cc285162d03f6147828d05020a1c1448b6716d22d545ab8b5116822d0c59b8b31163e2c4407e827904da2bc45798aed15c204e456f40fd96022bec07e89dc852b0a3c146828116fa2dfc5b58b6d05262d8c5a88b43165e2c9c50a8b2885272db45b58b55143e2d5a148c29115ba087c56f429184da2b82147cb4704562d22146c28105162cca140c28d051e0a0413c826d16062c1457e8af115e62bb4570813715bd0a3e1448b12851b0a1c590428b85160a241428b1485170a1c59142899616000c58642879632089458d428584d20a04583426984ee09a457b427784fe09dc573427f850609fc56c428385060a147318e6115650a160058ac0850708dc567428184d209e457a426984ee09a4572427784fe09dc56b427f84fe0a047308e5f15610a060058abe84ff08dc566427984d209b4571426984ee09a456a427784ee09e472f8e5d155d09e60058abc84ef08dc565426d84d22b4c13682771cb63964555427780162ae2136c237158d09a6134826d1cba396c556426d80162aea134cac9046f275c562400b93a62ada004c00914ca002a11ac00914c6002a119c00914c2002a118c00914be002a117c00914ae002a003c009147e002a002c0051406001a116c0051402001a115c00513fe001a001c00513fa001a000c00113f6000a113c00113f2000a112c00113ee000a10fc00113ea000a10dc9d913aa27ba10ac9d713a627b2108c9d513b227aa106c9d313ae27a2105c9c5001508264de800a83f723b400541f38f82001a0f1c7bd000d07163dd800683731e1400141af8f02000a0d6c675000d06a63398006831f19c4003418d8cd6001a0c5c645000506262fe8006830f17e400341858be2001a0c0c5c9000505ee2e3800282c31714001415f8b86000a0aec5c10005056e2df800282b316ec00341578b72001a0aac5b7000d054e2da800682a316cc003414f8b62001a0a6c58b000504e62c18002826f16040014135800e15fc0024133800e15f40024131800e15ec002412f800e15e4002412d800e15dc002412b800e15d40024129800615cc0004127800615c40004121800615bc000411d800615b40004111800615ac000410b800615a400041058aae002207fc553001103962a7800881c7148c00440db898e002206cc4c50011031e26180088167130400440b1883e0022057c41d001102b620d80088157105c00440a985960012053c2c900090296163800481470b1400240a18586001204fc2c10009027614d800080ff0a5400040798516002203bc287001101d6142800880e70a0c004407182ba0012037c159000901b60ab800480d70554002406982a60012033c1390001019609b800080c704cc00040618262000202fc0b300090176057800480b702b400240598156001202bc0a900090156053800480a70294002405181420012027c0730001012e0378004809301b4002404780d60012022c069000900ae033800480530194002402780c20012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xba416a82cb17750a460b98be684ef0afc261827705720a4415b84e08823365c6ca84111b2a0fe46cb4411919a279214ec41113b90286000830f008a028414e431593ce145c18a458780021f5c3d48788893b27840b882c2887f08942e885ca810308942ec85ca80f70894040807a887b00ec24e43e3844e0f8a0bbc91f124210fc21e413b844e05dc0a5813a801300244e74343844a0d0a13ac27104e90c6e113831a8b0b0ecc52383b489770324112809906b2076c25d43b1876e28641d8458393b618a4536831e89fb065c513819889ef279c27e8a3b09ed02d611580b489f713ec4f344f389e6279a2c0c4fd13cd15fe38889de8afb1c3c4ef4389871227922bdc0010f1115e611889748aef08cc4df454d901a278a11ac2350a9903b607689da8aeb189c4ed45738e8a27822b8c74113c10ca647283288adf000414e456d90ae27922b5c81113c51086113813a870f0e1c4f2438b871627921c6c38d13c90e461c889e4845f08bc210438f871e27922b4c22d0ced159e112807a81cf039c4ed40f181e2276a074c0e913b503ae07589da81df03bc4ed402d843e00b2166c0050599159611386468ac708d44e445619306279a2afc009139d15764be89e68ab71d1c4f04559930a279a2abc97f13cd041e08389dc89eb13d44f3423f847e2782120c24113c10cb619689e08aab08942e545538e862782167c73f13c10b06004855a85130b3c1608b9d172a2e4c2a982c1173a03f45cf89dd17062e1c5b8828916aa034c5ab455393b6046c4ee42c197060b022a8c9e10e822a043a2454f91961824157454b819e032c106454998261b2460a4547801214dc2ad4543911222444f944e189c22bfa160c2c1171513462688e2a8a4b1344714427784ee2caa261c4c316750efe01d804b06110b7e16d82df077e24d21bfc941128a0dfa291ce0512b2381a1afc22506be12ea290cc650e3a319a28fcd73110235d228ecc650e42319a20ac8d1082a22d43e98210814b0c1c05283088a271b5c0e8821b000a0852287cca304e23282284cd2f103e34c227cc70913bd13c64ed80e91436039a277c30f140e0c2a274c9e506a60fa41c844e581a214fc122448192be116449a43bf92be278a1ddc9db01e2281c07643a393c205c41258240858f1a0c344821084e31dd44f0827113b90b0e4f0825108050af60f481e704190a4e1d189e6851f12040e98196851b198c359428182e2100a136c14504b20652134c6990d36084211bc21f0b1d04e634a868d0421043e419882f042104264ee81091432043a07ac3bf077627c206ec8b7154622ca005c23709ca04e41348287178609b416182bd00160a04146828f17462e9414980f516ae2d545ca8b93164e2ca406e861513b503d65978b43058e2d545c98b3701ea2772163cb51167e2d3c5b28b7917062e3215ec2bd16be0b1c07e8b7485870b1c07e82c316f22e3c0058ba489cb05cc5f6423797fe2ff4272823717dd13961438bbf05ca0bc4168c17317d50a1e16884e505822e3c14382c316f513965d082c117062e2a160c28716ee2dd4149828984f22d6a143c279057a2d8213cc2c109ca13a4143828909c209e2274c277165913962618b3c89c32bec20d8afc800f32bc0038cb089bf33a40028cea89b733dc3f28cf889af27746d184111b41134e6fd848f1bf9134671384831c49133e72382351c910b1672780091ca10b0e15e8b65058a130c1468b40857b0b0c26782770579133e2618b3e84ef2c9c13b89db011e2ca20b9cbe102e6278434e8be28997022c04389e51196276a264c33d04221f5c45944c793be198c3b787108433319410c8c66898b279c1bd833d12f9130e59b809b167113065c98b950c7618d410d44bd9a5234f46918d18867f277c331876f067d12ee042807a896f27941aa82a3072112ce4f38983130a211c1bd44ad843608ac10a44ab93ce263c3738982895324ec5508936894f252449c44a58f92251c49c44559bc211546f144a392122a44485449f86a20d2410a449d83a2064a1b2c9e712fa2a944c1429586ca0a5224cc937150624f224bc4f913cd12564f389ab12f9028e1d680a3076512460b88487032d120e4c8850913cd0286050821488f311fc24189f088cf18b44ed446582d2050c0dd819a88c30c6410a803901e511663ec87df0421114e06080c304191146217842d0419113e4f2879b118e20c44c6844a889b279442b8a9110b108ee11d8245147a1d2a225c85313c9110e04680e8887f18dc31c89f2887b2494490891f1246086c318863313e510de6f089271bc510ce44788950435107e4f0826b02ca0cb220ec8df11ca27ca20dc5a513c51066424860f1165105e31e863f13e50cf6424833c882b211c3e688b48827180c42488b4881b3064617410d821a2772205c9e10cf61d22204c85b13c90dfe4d0837e880b17341a14403847627821ffc915152a24621f1c64d0c8d0f8670782311c210f666b983c31ae90f5e1ab84f68137026c4ee43d59a9a357a1e7cdad045e36ba1e3c95f127d0e9e71883a68773108c27943ab8e26277a1d4c7a304350e661cc8e3a874f0e6471c43a59242247c4f943338cf2197c19943a389fa28e4279423d93c208f451b8238870b0e144ef439f8dd2191a1cdc50709f10e0e4db8382873338d41198e36872f198c48943958dfe1bf41084385935a)) (q (ReplayFast.packedGroup 6 0x26b44c3473785661cd61de83b08e472e5408d8b92838b071448c471f87d60f9238ec5dd0895126e24d847c801326a4004471b93c205f4135823c87f30fe446d89e48e3300d40164095812a01f20e2c1c512251c5613589dc8e2726b471746c18d82086a388cc650e4a319a148cd5704f3359c6bc40fd84f203f4148470f811217ea386c2dd05ae1b0a385c2fb007e09da384cd0d1a4500a6076802901d11c1660981c3182919666b983d31ae906a632c891903521aea380cdc71ba91bbe16882f082a30a3433181508dd730ec621418f93be195c35d818f07551ba64ef86570afe063c35d46dd830a086a368c11513b91b26632872918cd10ce6b984331ae900264ad8008830f10240c3844a8d8f1e3c2bd46c383b2076c10646bd98261b3c60a46b18cc6255c146815182a21aea354c7150d511ab62b282108d531c6c4f946a79ad635f203ec07d0acd1a9666582a719991a8e4f0826b02fa08e234fc95705191a766e586899bb2379a342c5e309ae0e642ce82d1074e0bc2341c68313c1157e4ae855e8d07094420f46819886316233bc9e30b42257c2b546758ba6155211fc9e1047228b411f418d835a06342bf467393ce0774338c50709e919be34b82c28c971d6432542a78f3a0a9c4f2466d918a234c1d2466b929e250449e4669890e00f41834667842218fc11b45198a2e14642ae46558ea2192e33d874a8c931a4c0b882ce8c8f0b3c53e85728c8b259414645958b2a08da321c25d049615ca320c045065518fe347868b042118f60b6820c8c731e343cf857a8c6f101c05e83e482c705040b184208c671a444af89348bef152c2fb46318d020f8a317c7910af515f61d58a790af918b649189250435024604889da837f06fc315c03b09f918a650b838e8c4f141c24185568c3b1a1c4a4893e8c2b1e4c2c3444393b60964221460b854615ba300c2bb0add17fe4f28507010a0e220ddc1bb037e0caa131c25104c615ca215c42b085208322fec193145606522fdc1bb037e08522fcc0d10bef101c1f245f584b217ce0a081948be3279c4c6855685db00cc0bf802c85d70bac176820c8bdf02344f245ed8f4e15ea2d7c8cd07f227922d4c9e10cf61d442ad45a593c21a3c30882ce8b37276c0788a1301d516666e28dd685eb36ec6cc82f48b2f35dc6c3458f9aaa35a22c6cd551ac9162e6998d46800f001c68f45899a12347a26dcd091a490bce17984da8a8b31ac640451b98d6321a173c2e718a9144e61f8c548a1f30fc62d42d385a630ba0b9c1731815137e5f98c0a85ab05cc60242b997e63012145c28b0a1e34d2145c00709be3482003c28b05720b540038cd285170a2c68542b98a260ae42cc8c988a2712b42cb8c82895b0d442c78c6c86a30b9c2c68c5685cf0b9c2c58c4085cf0b4c2c48c3085a70b241738c1a859305cc1698c0684ff089400982fd04fd05ce164817317e90d261a88821104a0d2425644d38d9e0724289439f8d16089c32f864f073d101611285e70809133e47585ae84fb270c44c427b84fa09ea21ac51b0869075e2a281d684f309e42d4429184f22e1c14884d317350b2613c82c9099e2e22268c59b09a10f861f085a48bc7166c2d245e19bbe37b22efcddd1bd917666ef8dea8baf37746f545d19b8237422e6cdc11b9d172e6c882f88b9335c46c145c79ade360a2e2cd711b01170e6b78d808b8335346b045bf9a9e35822decd2b1a7d16ee6968d408b730bbc68a4283991a0a0a2dbcc8f050516d66308c768b67318c63c45b1986e312a2d6cc391899002e0058c268b57002c61245a9970e0b2213cc5a904f22d722d4cb5916e50b1671f82c485e338f416242e59c7e390a168ce3d1c850a1e1438c0e856f0a1c606400b850e002c6084289856e2fda143c5a905a20bc41728289050e2f022d4c2b717f5169e15b8bf8858b390416243999c660e62268ce2309a1169671084d08a4b387c292459d9c3a14921f0cdf907c1166e6fb83e089c337d427044d79be61382261cdf109850be66cf82f885ef367417b43cf9b360f3c26b8da6879f0f3c6d9450f9a3a137e1458d0685df336417742e999ae0ba2171ccd505c5136e66882d48517001c26d84df199e0a2c66f44df89be33b226dc4db19f50a0e64f82828597327416542bf99360afa179cc970571001e2cc82f3000e32542878ca4800f001c659459998fe165e634858f98a6163661e858b985a162660b82e798060b4e0b98bf085932e64148417389a605cc17382d317722e5c164417382e62f92269cb85099f2d645b7427795da09da17dcaeb04ed0b1617d82c5099e3932162c2c51ca90bee17d84d3099e392a269c2c51ca50f861f08e0d09a6380a1f0c3e11c2d13862708e0b09a63802270c3e11c29130e2618e0909a637fa261c3e11c250be617c84d71b550be61e78db685ef0bdc26b8da885ef0f3c6da42f585ea135c6d242f5879e36c2177c2ef05ea0a2c67342f589be33d2177c4db1a050ba617482ef05163392177c4df19e50ba626d8d0085c70b8c174828b19c50ba626f8cf085c7136c67f42d585aa0b8c1458ce085c7137c67742d589b633f2141c28305aa143c65642d5800e32ea165c2f90596143c65542cb800e32e215fc2f7057e143c65442bf800e32da15cc2f50572143c65342b9800e32d215bc2b705de0a245de82e2856f05cc5f442918522) (q (ReplayFast.packedGroup 6 0x17c101405780ae0174101484593b60c8c53384668d831b1436047678d0e1d643a587458de61bc4108411f972a2e4c08f89dc8bc3370c6e38ddb0bc2178c1cc8745074e16743b384d69073278412e882d8aa62a2c2b8481f8fb6201a1a7cd2f069e34c22cbc7930af50d36698834d1a5d0bd62cb82f4903b20d41ab89e489f7279c27a8a5309f5206e34c893490330674504819a902f27841678a710ab5046e08d863513b50a864aa82a08ba7180c2e986e50ffd20560b5816f041903b607689da9027255c408c1391269203e1ab89e5106a153a406c0a90429202e0ff805904091a764ef8c4f0a423164637460d856e32242de82cb07aa0ba42e18d110822349c2e68d3b0bae352c2f18d5b073235ac3a28d7d074e36342ce82f709ae1e3c34e40778c1a01da404c29b14e60d02403c8bd14e622ca38ec71d13c9201628384fe87070e0c4ef4803907620fc10847ff907e17ac2aa47fd98ca319c28e872b13e51fe60c1800d05c200cc3fc47fb98ea313c62c476190621d823fcc20d08a600b233ec5a30cfa164c11b47f58e221b2410d445788ae27c23f7c8310fdb232c45a47138e26277a3f5c251032d0c261858a4106111fa61e883388397072c0e789f08acf02642b347e7816e02e410647d3814a0efc10a47578f1e372a3a8c7510eae1f360b6875e8bdf231c2f787b48f7f0a9410a47bb94820e323dcc6110c1e08423dac5af118e0e32022c4eb09ba135429e89e1008a089c3dc87b513ba184430787bb0f7d1f0e37a87c1935e261a3dfc22704221efc3f0857a8f7f1eb43dec28507611eae3eb857b0f4e1eac1d847bb8c22089c30782110c12276c153879301211ee629e89e10f721bd44ef47b993c2277c3b78691059d02464f2839114260e2a022c53d008a2794418898d13c216ac4ef408f811e02423afc4870991184e3af89e08b571bd44d689868b53225431684ef80060f3410a44c9807a0652084c319021111d604d833e86ef27943c9898d0811095e05380a909dd06664c7898680c30a6c47087dd0991011624380450a7a149c29884d509ce13b403040398c12184c23a8038827b050412c81fe81df182403bc8d1116901a61fb86688073276c01c83f701dd01860b6806900c20504210406b93c21bb43a8855080cb072c0e780f480c3278403082570ea204f2030c06500c208040ff806b00ee097419580f5027a073c01d819884af278437685a90eae154209ec9e10d0e15c44ab861d0fc61f841ca406993c218244ed85ab00c201a4376825903fd01a64f0860913b601843dc806100ca278430489db06ee04f45028257033203d403481cf06550dde1bb85a88f7309640ff45ab82da050421045a980ca0184015819b00d20caa22fc76f13bd105620a89e086ef278420a89de808b117c022413d93c216a43b789de808b14f426a84e709da04f429d853d13c201141bb85ab02da0de21bbc9e1044e0ddc04682d513b504f604689db027a0caa3afc76f0b491b462d2821086f309741bc44758c121b444ed44158ede16a21bcc14100550dde37f897b011a276c3048414808b14f426a84e709da01143dc847506ee0de429e84d509ce13b43dd803b0a7a2784182804b0f7a1d7c2d581968f7b0b5437a89de8f7704f419547b9811a276a022c37706f20c3c02280a9042a04f404689da827b2784304813d0dea277a09ec9e102da04f4210806b0aa21d4c3af82048f6f0e341c88085054608323dac611067902fe05f89dc8f6734644f18d371a72142468285888f6326b42ae47a181d2015c07541d1982630540e481d1042912de1aa82a30c5212da3cfc19500da065a3cec9e7135a12ca3ccc1ff00de080a385c2a5061d052609f814908411a161aa82bb0c15172e01a816f03290e1e4f28387149e0e222dcc50707110bee116821a85ab2784304855085a70bec60089db0e162db416a840d0e820b4a291c5230d09134629184d0882310442e542f59b72104417a44c38a46130a1e7c411079d169e17d85a685e71a9417942e38d4a0b8a174c6a505d10ade35285b885130bec15b427785f60a220b9c27705f605ca143c2fb050d001e13b82fb0d4a001a173c2fb04ee0b9a1a8c2fb04ee0d42145c27705f61a941458d468f2f09dc17d82d4895b09dc17d84ad19011e5617d827705a50b2617d8277059103f617d827701f916c600585b08b5b002c2d645e38a46178a1f0c52307c1138629184e089af148c26b45d19b7217422e6cdb90b990bde20882f685f310446c982f88f2336e46de478f9b7236fa3c6c9db022a00dc078402b832a00ac0cd478b93c2090451183368f131a5c2404787928225144f94785843618b43d189168f0709440b8819481db03bc50280ec8d8f1ea43634781906e20e4108477f9a5e0d24698477d806603a238ec8cb0e391dee632821718cd1de616b82dd04191dd64f386f50ee726bc2ae477193be26b4331857e852327946a983d905211dae31683fe8ecf10dc6f3476591c222fa3b1c08d011e112a3b0c8c711691d6e4ed80eb142203ba3aac9db007a0fdc221474d873216741d387448e9314fc1b24747928e24f22d5c759011a276a005c2fb0b56002c3828c0080170adc00542fb976a05145db427785f6010413b47459c8a0b123a1c9e7135a0c9a3a0c54917dd195e32b86cf0d751cfe4bc89128d07278405d86828e73) (ReplayFast.packedGroup 6 0x341410588490c4e27841258c2b16aa03f44778c3317de31f42478713125e358c6f789410ffa139c28c83b7075a026c33a85551876023c30c861f18862e545b58c591b86217c63787570a2632142a282bf05e6343426d8d371a920a4442a85e11c32077419688910f3209bc29589a70655139e39c89ad0cc623d41ff443b92be24d434a80f113be0dec40888490c6622cc45f85af11960f4e42489e513c2092c1a9869713ba041c29f89ad0ab9041e4f085f90e1a100a013c03b09fa009c023810686ef21546e3433986720eb2078c499128e03c219cca4f075d0b2e4c2855c83e30cac10a82b3075d03c635289dd0932257c479863313c2049c0948789108e04744ef88e7133a092c0ee889109aa1374275852b09ce14d4078884711fe161a078c0f1108e201c404829d03ba092c247884705960774125848f108e000409384bb1352267c01d802b134e13f43de83b1009622042cb830507160fc40f881cb08760ce2165c9e511961e4c1bb844b05961eac1e683d107920f4c0478799042a00ec4d840f193b602ec01e8755065a27943c988a90d0a0a1407880f701f60eb2078c9db0eb603c42d787629363072c27e49a98f3e052401a820c934f00ec03284fc9347276c05d8755131a27924cfc32b0e6e0ecc04b8214933b1ea44ca48f18cc62472473c9df108e173424c88ff108e161a352c499108e23c442385870c66049c09487890d4a126424782a711ce00d416e830707d21e4c4f248e793ba2784068853f0002239a478c8f113be23fc2e6499188361532478c8470b0d1a964a38498859727942ee8990857f1a9415f42838d4a16cc62f828318e60adc64485bd05960f543c885c31a4e218469d85d71a9623c429142f38d4a0bca4ccc6a5059516de35285b6932f1a9414140078d4a001a145c6a5051526564d688d8932327944c9844a930b2a242ac438f93ca085419582a5071d0bee17d82149307048440842ab855615ba4c0c95f027224fa4bfc3f713c925f64aa893c92eb033c026802c92e703444ee470f87220e34152870e92e327840ee824d112108d6281823492df276c01b859a9023257c408460d8d4a31242d98c5d05061bac30647c1907a1f0202ac3b700aa0eb24b6c3e906a60f921adc35306b60aba4b5c03d0f0525a60f2836d013201ea4b3c51f1ac51bae63987fb0a421baa4b1c66113bd25862d783ef07ee22d441889e48d8b1684362418f93be063c53786e8904b34bc4128d3092bb141411a44158dc2105221cc4391ba5256e2d788c70cd10186088810b0c2201824acc0050435217602b885c8cf3021c079464d8222048433c864d0cba1ab24a9c69713c2092c448495193b609344a7c9db022621724a1c6610ac924e6373873886831f6c1a042998fb60a6249bc9e711921572499c8a313cd1a96649825d19210a1e352828712623022143c287184124c66098c15146a3002497cd451a860d6c41a89e4925b18142ca49038ede240c4f0418b890626341c6417b82f6062c108492b8d22205a494c9db049a1e82491c9e10ede1a4c1674921918e16bc3da80a707110ab6156856e923f1f444ab8947127d24564f382fd0ce1243e4ed83f7007a13c2486c7e704fd07060e081bd13e124262ea8554920703444ee48f3927a29fc49a48f19ab6379c6b58dd91afa21cc3ab48ef97de137c60e8c1f0e0a300415c48ed93ca23342b647ed821e1fb2475c357103a1fb44f248e9935a1b9c4c7898691cf278412586c30805238e4dc851712252376443833d1165236e42a8d791af6147c6b1858c8d83255c360867f0d7d23663318957122523560208236919f02340ff48c986b620c44f248c387da27c2458c9e1049a031420148a98f02165a453cde509c1228e418888c914331941098c66913f27941c78a170721226e3f087e306f522664a4895706e522464f0840314420902446c98d0b9916ce2d98c4f18b91e3e29e845109e519063f189368c5309342e8c1dd048917364f38557151a1562274c9e50c82279431484e8847708ec2b844118822174217cc2f90ba10b8e17c85cc857f0afc171428985123082352c287184517463c785d0879f1e3c6e642ef879e35dc6c542e985d21a941778d1691170ba4689479185d234421e7c3cf0f210bde6c782f690df03544374889817e2772443c0bf13b9221605f89dc9107047408587e3102522060948459054e15ea43fc9e703be1ec2407c367101d1b1e3e286c68cdf1a4433748438dc2277a342c8430bd90bb617082ec84ff003413f442585b2109434244579042127c41282fa88ab37846f1845508ad173e37285cf0bce1552323c64713c118564178614856b023c15a44df8b4e137a1a1c5eb068521f63f187e1042104364d58558820f27740868a21020d031e06389f090f7279c22884f490f326344f348758c121dbc37a864a90e7363417b4871842204e432e86e30c9d21be06b820c90db0314079464f8c9e1592435c1c5043521a64f3853f092d1b1636286b890cf05440d4821a90cb1b9c3e048638a7e201a2c8c591046d034e06480cd041902fe05f80d313b5218620885cc869f27843b787e30d2221421a6c34d069e27c242fc2c90f2a10343828c0080a70144029820290bb276c04383ba90b71f5c3ee874490b3255430e48579af221563c88d89079d214e3ac882c90a31d14167484d80b6)))) (q (q (ReplayFast.packedGroup 6 0xfe4191402d805e00b2003c0070b1503c63e8869501e11c76142856e8ddf1e4c38e46a59042086a187c82711c222ea055c1c713e20c3c05583e48b3b168c46a40e181c219a2185cd6710e635e43ab88551bb2371c6f38dd507c237941cc84e10dde031e2ce83a6815b0c1c18580ad018d14660ca875f0a3119d612e824b0ae1115e33a84568c1b24bc352860c817f19d405f885e850724bc35282828bc31a942f042d3817e19d416945238d4a148a2c5c92f0b15170649785c087ab24bc1ea4173817e05ca003c0bf0cea001a173c0bf0cea0b9a1a8c0bf0cea0d423cbc0bf0f2d12b605f867509591e5605f86750f290b2605f82c881fb02fc07e440d8cea10322d8c6750b61002e33a800b186e31321ccc6a507310e9e35283a6925324bc6a449098cea30d2479c6751865239e4978d4a8b2f1ea42cb48dd8d22251c3e483c691b71a443a5876f13bd210e134893e8ecb1f6c3b2404390861d4c419882f04d21dbc44e402d808600b2461c8cb0c1222d21fcc3f9060d22a601a89748ecb232c3048764913b18243a5488187de19a2145c675125e02fc68c828a8e9b1a941f0874c908b050c40c880b80e20812404c4830ec60e1a3f8c6a51b86163c6bf88730eae236c2f047d798e230ec28947d586ae24da3e7c48f032d1326247894909911d8e4c6808d13c91d6e4f388310be11d263ed88b68e27083c4f8470d8a360afa37bc071040d1a964ef8e2d137238ba2d6c675186a16b218fcc5f0ff5085e1918a69063d084e10b8213042919f628b89b911b119d66148c2b03bf077c4f086f713bd0dde6f28d671baa35e41bb46518a7e156231ec7571bb1189e3eb87dd0421187e099812f0c5918660ba863c8b7f15141794595805e0c2228cc0410ae913a630387dd0cf9139e2c682f4898b0cac1ab839288af02fc0e8811f10bd10ee05f89dd17061c8c16444098422200c2bd43dd90fa24d21a5c34b017f2d545ab80bf13b90efe3c88d26876f1f3c3ea8210873b277c331895703890d2e5c180fc86732794463840885f714fc4584281828a2412117c6510945082e4f0824b13c20774140412382460d2c11741ef88ce0c8c422804104ba06520e3c3e7118505261e6888f05f503c62d180f0820f276c08a896e81f701244b740f18c0e1652051cd2f093e34c2040c2bf18de3212015cd2f08ae34c2013c0f11306257c24c863311e624d440889e10d2e1a5442489df06f60204273824b13be0dec424851903de276c44380a30136277406880cd11ba1fb414e89e506720aec06986271092146419c82bb13ba089424780270d860504015898f0aae0d5c2158149133d028e0f789db110e028c44381ef13b619d428c820b110e155404781c701f605043138107054624241c3420b8c4e00aa051c90913c902064af89350d2a03c44ef837b1022212431989e10102180c4ee80a31346155a0f7c0bb13b9071e44385af07ba0aba083c0d313b903ee48789dc814703c440889df12be24d434a837b0c661a5c040860302be27844ed8251065a09c41c2408192be24d434a80f113be0dec40888490d2e23cc31984990102257c49a869501e2277c1bd88111092089434b88f30c66278424c848f020e265428c83b70c4e071c01581430282251c0f7829d13ba028c6b184990c66257c47980f1102224d434b89df0d2a0dec0838995076e0f644f088490a32189c0e3802b128e341463e8c4f17de09dc1438c2b186a30ec6238c5d091e08940a1814103de237c4a2894111ca1ff46398c8913321e445aa8b8301fa23bc6198c4318b231bc64282bf1a1a12f42d685b3132e0adc69485bb125e352c2df85c3053a370c44e88cb1b0a354c4308d5b1ad635f443980fb11d626b42ae40fb919616bc5c189dd1092189c28c89e1091e267c01d802709fa026c02585551a5e023c105839d0719028e157835b0ef20fa44cf803b077e13f2040c4e706f6212428c89e113b60944247875513ca258401e80eb01d224a427e879f032a02040f6804701360cdc201821513ba03ec45184eb01450d561aa820c83df22cc45f83530ef20fa446584e90546083438c89908057092c247802b032a066c0f7824b053a277421d809b0aaa023c0ff81fd00e2267c1aa80350d8510ee14e824b06720acc15d80350d86202c21d820483df22cc45f83530b5e232c01a81ef011e07fc262838883df0d4c2aa809b13ba101c0f744c585461b0a21dc071042907be19c82bb0496267c0388205006a1b0a0e3c849076e27841258519091e19d44ee809b038e27744f0824b0a32123c0a181ef1122263c2ab835710c60a74013899e838f00ac0cd843b13c2092c0ee835705220cb444888b304de099c295829d0b0a267c0e380f48877263c2ab43d386ae267a1dbc84913ca1fbc4ee89e1049617c4148c9e103ba14fc448410792be24d434a80f113be0dec34b863313c2260c14883d908761fc46988d190c6631f44af88f317de09dc14389350d2a03c44ef837b185630d42d68b55170603f44778c33189216cc4cb8c4f18ba1bac644899905d216f44ee88df11ca0a74142881110921a5c24c892f1ac6260c1db83e906a6278412589dd0d2e041c29f88a307a50ede6c282af0fda23446a98d0507aa1e442e18d271a76352c6ad8d6b1afa21cc17c820b11d626b42ae429193ca1fbc12589ad098a1d241b7420b91a2) (q (ReplayFast.packedGroup 6 0x31646378c8b13321e4469385bb13ce0a4c28b8dd308ca1dfc1858d3b04aa2fbc13b82871212311c62e8c7301fa23bc4798c4318b231bc64589990f22349c232877f1a76239c1508513017e2dac01e81aa84ab239c2eb85c10b8621820d5c1ab09f90686125883882ab010c4f3802f08d2082c2a789e281c329e41ce404393ba00bc0aa882f1066279c41a89df1112118c23489570526095413489e30fb60374191895708d2279c0aa8835005e209c4ee8255106620bc13489df08c60a4c4f181571a0a313c44487db01ba237c49f8945128223943fe845b170603f42d382870b5a16d430e88ef11e611ac0708b6b0a2e26e41ce81b909822fbc05f8c451212312418f85b7056e31646378c8b13321e4468c8d270b7610dc6e98d631b0a370c02180fd0b4e0a1c2d685b511de23cc5f780bf188a2424624831f0b6e0adc62c8c6f191626643c88d191a4e16ec4f182691112386c4f3846308d2077c37086f10e8a13ec61d85070a26354428d83d5057e343425e88e71ab635ac2e488610bae07bc21981a105e6151463d82210356167424840438cea1194185877f1a76239c2e085c310c2175c1508513008630ea191c6630cfa1dbc40086b28543386c28d82bf1a1a348c69b89291aba35ac6be88730eae37646f3874d09c237946ea8dc710aa35e46b38d571ab235442c586730b1231ec2df425593c22884223415593ce00bc23489e30a9e27844ee8a21088d02ae6008154805f02ac418802e82a7054c191402f805e02ac4ef846904aa082c4994255931a16aa11bc1df0dea100c12589e08157279c017846904161824017846913ce02ac10542178d1a197432741bd919615d2055c9e706ce06f405589e703ba277c348876f102d06f64ef846308d213cc01780ab13c6279c23689570a2e26e446d86910ede198c263825d059e13e40c2824503c606dc35841b584d613920d8c30309f905563cb81548303168c11b40ab93ce0d9c055802f08d2279c105869103be118c4ab84f313c6277c545867d05420a320b1c7930bd9037e270874c8157116c231846b08da11a44f184a10926077c4f3802f12ae082c055802f08d2279c304820a815702ac39d824b02ae09140d88265036a058c38c831309f6141406f40ab88d2118c0ef802f13ce082c22d846b08da278c250849312ae085c41a818109ea141428089df0de21164417810f10b204e40ab80ab037a167427e421788d2118c0ef83f9005e279c105845b08d611b424d89e312ae277c37886f3151611640d9813906ce13ec24189dd080e232c1f28255127e154c45f85db128a25043a788e5042d037e28080aa805f00bc06f84ef11920d9c2f844ef81be0d9c4f340df805e037c4c684ef1062261a277c0df135a277a233c659042a11266b983cd1ae9055e4a387c9127d037e23380df08d2118c1498449005e255c34889df1372198c481815102ad119e4f080d113b9055e37484c7038a1b7427c4155881a1d0405f40df88d2118c149844913ce00bc444845b08d611b44ab89e3036e06ac4ef89b911b2198c481839d050a15fc27c856f030a078c2d086c109fa037c223846d08b6255c34886bf02aa055c2c1825d0336050443782ce888f27840ee83a287b7209c3b2439d825e04cc0f141a19a32343c25e8d2311ce1ecc6ad81a08643107445f430b9ae635d432c84ef086506e6096813103c500be01789e101a227720d9c7930f5215ea017c02f0dea277a0c4c6cf0dae086a017c1df08c611a4017848309f504de12e8759108900be1ce81b30d2211a42318889005e20d40c481df09e6255c4ef89b906162a2c46c8663051a176c0dc89190e8a04dc4ee80bd119622942af8467064215d21cec9e101a22772150c7a905410c863ae8176836711a4231846b005e20d40c4883513be077c27989b913ba06cc46c8163050a15bc2a5418983be13cc28b89e6805f279c1b3802e82bb31941098c66805f00bc0ae85db031211a4231888912ae278c12a89e101a22772185c9b915160e74433418993ce077c231846906ce0622150c5a30e8909560ef84f313be1bc44dc845903c608bc08e81ee845f165c3a241ef8b3e09a42c8821083c718b448d83ff0f46196c10d41a19ad624a46be8d57061506264f3851709e503fe0a08420805f00bc06889dc819f0d9c149402f83be118c234802f11ae1e6c1fc844a805f27844ee88cb019e11a423181df07f211ac4f3844b0f2603fc234846303be0fe42b6844b03c6033c235888113ce116c23689570936278c0c481410a960c842b784f3050a00bc39989df0de61bc44dc845907b5062622d846308d611b4234849b13c6033c44089e703be22244ab81ef031208bc2ba825d0eb21ccc0cd81a10842277c2a583210de61bc42b784f308b20a144dc83da81ff03fc0a0854b064213cc2b78285088e277c4dc88d8829f26dc15040ff8d2211a423181df07f215b40f1846b1102222422d846d12ae07bc0c480ff04ba1d64398819b029e086c32b89de81ff222422d846b110211b40ef846308d215d4020830707da03fc12a85190b261d144ef414f829e055c35b402f911200bc2ba8189045d0f6e49f88f7123508be020815307b6086c31686ab045d19c632d83fe87b70c1c27e83ed037a03fe4f3830707b613d4279850101fe02b21fcc9e706ba19c210bc54311d900be2c18041042e) (ReplayFast.packedGroup 6 0x4bc099878486231f6c49a42bf879e3762124c249048909ee37183ee84eb2dac5f783d7081a001422b425b8d7a1dfa119cd2f1a622094352415382a615d20ffc9290f65075e27684d503fd07566b98d7507920f444f840cf93ce145c06741cb836e30020d1c22d042902b64ab80ad0fa21d1a0adcc89133104ee0e5862b08cd04166f089271bc5036637087530ae502b6056895701b21a4449a40d98fb6278a06ac52907da096a059c76f0e8a205a056c0ad13ce009c4f140ad93c61f6c4ab80ad0d2e24d2056c9e3015a04144f081dd01660bec01e824b032e0fe419b81a3004e03644ab840301ca12c425f827b096a075c5f782770fb624d434a879f0a56072c03982711b86361428b8d1918fa34141438def13be313c13a844101aa1c8c62789df0fb624d434686951b86361468c8d051ac62fbc13b8287121216b46f7804b03aa1abc36c86cf0da61dfc1a483110ad62e0c142829d11ca03f447788f3189216cc62e89970dd60adc64485bd13321e446938d3b11ce17042e1886102760d5c2758d511c36356c6b58d7d10e61d5c2f088551af2359c6ab89291a6e348c68682bf190a146c16988cb0fda176c30b81390932113431c894506cd03566978305119a0fcc1fb82af117a27c422a8b8311be2394119850101fa23bc47980d508721854331893d102605ec3c3815f02b60eac22687210fd1009e3ed802686cf150c0c4413b87620154025880c820b123c4f189570fb624f206bcc1d11e503566b189090b5a386c1b285188167278c4ef80d5075a02b44ab80b30d2e1f6c49a40d593b6232c4f187db116a180c30a88108167278429f836703ba092c4ab878b0806041406a80d708560f7c0a0813b0166157c2a984b087bf035443787790c010f5e5b589db17de103405f86bd09810eb644689e6873b140427f436d86da0eb21b2c50707ad0cbe2698c14850734dc494425f807a1faa056c0ad04bd09964f389ad06f60d9212fc93313bd088e2f3843e8373231c3dc82ae815b278c05686330fb6278a0d4c1e103ca08320b5c29d07be22f2056c26512ae17b44f180ad02d61a5c252416b92e22772056c9e104ca17b414189e304ca17b401e85f10d2e27840b289571276123c0b7816b06260774235845b015a346470d84371b86341463e8dd31ac62fbc13b8287121216b46f78271020a088c25784b9086a10c414984fb122a277c4dc867d0906354433186b10c8a0e740dc87f313ba2e0c0d483ff0fea10cc698872312d203f447b877911de061c6c288f311963124169825e85070cbc05d89dc84bf311414140ad84be27843068105015a099c4ee460d865e02ec4ee45f184ca27842f681dd07f20b0a2f6c9570bda1f443a345ed886e370c132803d1a0a278429f8d850a56039463e82591ba6358c5f78277050e24242d689571bde220c4f187db08d60fe430a893d126a386c09c848f0d2e1a340cb879f039627745c180fd13be313c47788f31a32176c4a887551aa2028c30645db8c061fb2218c09d0861072e6b98d7508ce0f441e481ca875b02641d645c98dea205a2cfc65b124a194c38b85688403080451382028947123c251459d8282160a292c40d1889130e2068512829335cc6ba865902910e9e2618525074d165e2c4802b0b15052644a81488b27359c2c8cd371252355a059c0b301b2066a2c1c24b02ca20622bdc15d000a1fd22b6cc13182a074411581888abf2244120881900e609d228dcc450a35154e13d84be8a8b077c0ee89df13c213be3b7892a84cb09944ed88cb09de22d430188130c2a278a291c2bf188a321428dcc4f0d3a31643eb45199aa21832277c7db13c5131e4c689868937321415f446d881a311462c446b8fb6009a22dc5110a02125a12dc25b12b90ff64a28787074a269448c41a9835221aa176c5d70eae1a2429142919366157a132c9e30fb60a444ee89e304ca278c4ab86970fb624d2148c02713cd099611787db0c6506d612581dd036908be4f0824b052100be01789db08d611a4132849b13c608bc36388c70fb6255c0ab86990f7222d412389dc845f08bc24d84a104ca00bc4ed846308b611ac236846913be277405c82ed13c61f6c24d89570c390bb6334803d07e60ff417643ef8cc2193a176c4fd0bea0fbc0e083130a220a4a05cc04d01720bb2117c49b098e08ba272c9931271131e348891e845f116c01789db0936277c3b786910d3e11ac236822f0936255c4f187db0c3908be440895b007a09b44f187db0b460abc0d9822f12861ee21f7c98d0b550f961b383ef018a0f9225ec8e10fb622f212fc25f07fa257224dc9e104ca0774234846d13c200bc4ed825111222772223c5890b150fe605d89dc86471b8c372821085431f4449f426593be228c4f3425583ba21fc4ef424786ce0fbc31b423b8cba15920d5c265048e09020aac76f0e95010e1b388ea805f11a40178043131a277c499815511121824105415590621fbc44d8738808711a44f3804302aa18241054155805e05544138d63105e20cc4f3883513be010c6c28dc308c6116c236846912ae082c14982691372145c21b81ab0fb6278a0d5c61d127e03744a28941128e34140d089e31a3206e41ce88e511be2e0c26087fd064606ac61d86e10ea615c40ee823a835716c45f78277050e242462385b3189e317463985b7056e03f447788f31886))) (q (ReplayFast.packedGroup 6 0x1c3c4f282a313c6135429e853b0e1e279438b808d13b6022c00084eb09da2974390807f0d9e16bc4688487060e028402089e10c121c4437f86fd072a189c2d186668d9f0a144f089db0c120abc4bc82bb0d9d1c862758a5d05b215ba388c9e10aa209743ac871110891c5e38789e509d6135429e853b14ba1c5c15189e48e2f0e244f185af002e00544f0831d07ee15bc4ed82850c120abc4bc84250d9d1c4e304888713b609643cc878d04291b3e4b286cf12251c4649189de80d72784376855100d609743cf449f8cbe127a387c53d13c2105c4ef44c5854a1312386c25d0ea6243a372c9e70a2e10ac27b46e393b60fdc3d043b392ae24ea028c05b00a20eca36ec6e304750e2e4f287bb07151b664f2805f0f761b3236bcc4313be317c37546cf8cc6277a04bc01f0032025c19583b2825f259409746cd80be01641c5451b8696169c60480d70a350fb631f83ec85e73144179462f8f5218ba365c9e70dea1ec2363c6f50ab912564f3883d09291b061a985f68d7323241de80908a730b1c49f452f8a5e14e44f846b793ce14f433946b593b6023412c890e833f050c405819e8c8f077c0ee86468d63279c4c68556882f20c420b46ab87aa170a2bbc7270aed1a7613982c08b2721542c98d7882ff05fc34e46a58fb62162314c51513e110e629e80bb0c510eee37a8438809f276c3f3820d00f6013c3cc831907751a760bc820c8c5305f413586288d13251c42145718ea618242b8467d98de15d2109c72512b2084a33bc48f127919d631f84be8cb7246c53c89168caf09a4188457d8afa277a21dc9db16da10ea327cd3b0b8105362df8521029914262848d048c9b14f441889e68c7309643af463193be198c0a8818d89f206342bf438593be26b433183850ee205440c6c185031918ae1e889348c2f1b243bd832e8c1b04ac219460584e208f20e2c76f0d2218120c6c919038a063410d42e593c2092c3618890800b27745c18004858b0b94162415993c619dc2d081588c0b1d4c44e46018dae1ad22c7c5a312590bde6bc82f6869b02ec1a6458b86ae19ca2b3c88b1a4d140601b84fc84c3098411a40ad885e11441898566805f02b4017449f8c7e1ab2234c16d01fd105e4c685aa800b313c4ef8c3b18022fbc5b5834b057200144ed4275972a105c5c9400584ea144c002415982b21ae2105c9e102e2082c51084ae88af120c4c684fa883307741cd428d8c7e0a34108406191c2018420c816304210a362d1876f0519110e3cf821485e3221c4a789dc85a30a4c2af89df0cc6244a0fbc2d105e104be33181f681c3038409742d593c21bb43a982d4888300d4228436783ba092c069836687370d5c1cd4439931a1f0221ac69d0935104636586cd13e5049652d84f4800b16fc388877b0c0a2e545c984c1024a00140ae434d84a205941b342d381fa0ae2101cd3b0b5902b6056869113c6255c18840e58a0e023410140ad93c20774056825112ae03944f187db07f2115c49a40ad85a60d34056898d0f86277a1a6c2d313b6255c056834d13c6277c4c689af130e1be437d8459126a1a5c11789dc869b02b425889e285a70b4c220843485a70b4c21a80e5019d06d60b281b485a702b44ed84b113c5039623480e483970e7c0e541f7936e1ebc48941cb8c2a1ee20dbcd6d1af9053661d8c4f05e50396072869112ae0c444f140eb98ca319c10c871281cb278429f80ad13c623843ed88bd0872276c4ab8299110e09442d7803d01ca03a449a81f70d2e0654247849881cb277c056851f13c214fc4f188e10fb622f42d784390532221c4ed88c7007a110c6a88d0518fa2fbc13b82871876311c5b6834b09be09444ab89350d2e0cb40e582b90ad6310c62f87fb02b61e4400585b30732346469385bb07aa039451d852b0f4203ac03a814d1a5e34c41a6849f0a0221120a6cd3b0b5a17140a68d851bde06dc4ee8b830e460b4c627851b0a26126c3028d0d09b61624141858b1aae163c6b68d791afe0bdc20887f11c361f6c4c6860102c60dea302cbef0b7e0bcc364832f865e304a300c9af130d06266098189182915a6329856883df181408581ee8be327941fb870e8027004c00a890c8793042c1e442fb93c2077417d45ed82521be432645b78022003c3fc42e98b6e0ba22f0c99705d10ade2db82b68733265c15b42e587320b92168c39905a1170647385c08bb7239c6ae45ad91ce356a144c28912110a1e14389088aeb322c4cc456b983e23ca2afc9b913bd02ce05989e08aa71e3c4f344bf897e278206cc0d913c10a463bb829088b7116c4f3436586ca279a0b1c82902c50d3e3f0834e8a87228c4f344b7896e279206ac48d01a9085e37182168a5302dc4b44415882a278228cc6f10cc218c2158c41b056105ee0a6817a895b1a4425f416785ba059a179c4ad05e5059e0b388a88a1f1d743a783a486031f6c49a41b1860206c225fc76f0dc20b3a25ccc6f0e1912d63018607042112c6470881e895f278412581dd0481115e34b8402881b1034287443f8a2615b4206443991c21f6c4314435815a277c331814f13c509e613c82f6820f041c195443191de23ca1f7cd3912510fb63b7881682ab1a440aa43df8ef21c621ebcb95024a2e4a1e8c7e30fc221c21e4c1210bb50eae46088df11790d9e1358244833b06740a2890486932054201412f826a) (q (ReplayFast.packedGroup 6 0x1c363e887468d131f44344470b8a2e20121dcc3b913cd162e2c589e68b07209c2c189e480df01bc038819a8b0f161c4f34673891e121c49d4583907a210433941558e8a055200fc023003e050c2fd8582860309a4180405993ca2134045805901691bfe2478949037d0c1e247803d060d1b664f2808d0a0e0ad21dbc3b7030d158e4a2875d11a6262c2b146338fb618ca368c8b7154e22d2367c803096109ee34c827a8bdf17bc4f346cd83822062180c95506011b1e3ed858e8d732794195838a8d631a44356c957126901de3e8807680fb01f40cb46a38ede2142105c9e10a7a082a0dcc10f03710ee628b83b88cef05d417087188c8315fc0c284f8858f211c424833d058e190232fc2110f4e10222f4c1690c71063e4ef83830bd226dc331818f02a2086c31687a5123918a62f682108beb023405045f18a2e0d5c39b45ef931e0ef22a3c40f0a8d128624984a113e117962f2853d110a05c44ee826b09a9179639e89e70402279441886b08ba3121c01e80a4878f1f6c1e342c393c2205416145c9891e24fa2cac7dd0f5e23844aa85a30a99163e4aa89348b0f26ac0868a890ab915c64f0824d0d860cda2b7c27104d619122abc989064d146e1a9871e8a03221c39e8336898f26bc26341638fb2058a092c9e7024a125a263c82b098d13be34883b289db19fc1d944eb8abe145c4b183fe89bb157c28b891289ab092c2e840cf93ce108c29d80ce8997144431444ad8dea0552253c0350f3d127e36489de8913101c4b642d582220b52144c28918260a1c13b8bef1466305222fc111093d0d9e0b28366826f1d4c09b407f8f2a01fa1f6c3ed13c10f9629f83e483df04740f7425784ae2792227c57113c11066347858e87f7121c33b426187f609821e6c41913cd0e6e1cd89e685e3182417841c58dc207121e0c4ad13c10ef64f385611552155a049c68b0125016e05b805a877720b44f042138e52084a1cac08b0715043608689e68727007400c81d08723008c00f81d086eb19fc2534341807a17d20abc9e5054a0ef444f409d92aa055a033c483131e1d8c09e4025813a009403342b5856a279219cc6c713cd0c6e3ed89e285570a7c15542d58cbe127c47e891881bf379470c80de85771bb44c7856081532794152870b0152227a15ac2a307110ab60a286ac850317244f0427d890e0c22131c9550601095e04583c10719082637a89de8403221c304875483f7121c12f41f393ce20f43ba41d793c20af406986a2833f120c283856083330a7420388b6830f251c24c416b81ae1524218410782e21a4c4f040ef849a141c0ee88ce814307742838798813f279c37389ad064d025e4b2891281271bf418d4091853e0ab203fc51b093501466bd8854809f1bb40cc4045863a16541064031806214f44f089df0dea13ba018c9dd00fe276c018805109aa13b40228087027900c601889db0a520c72018c0310a521862018c9db13ba01fc3f3853b0062276c01e8487009e13b402884d504b2067c42e8215014a16bc12b89dd09d613744f1834107621ef4159899513bd013e02889db04b2277403f84eb09aa13b400c801d008a013c3f3817505c200b2035c08b0db2080202fc5af13ca0cac1c5839109961efa018c7d100a21354276853d13c214ec01880ef13b6096403580510a7614f44f0803101de276c27584d509ba13b4046805f13ba0244028853b0a7a278407789db011a096444389dd09da13543cc810681231ed40b58091011a1ed41ba89e281230ec404b89df0e26105c04f809080bf13b426a80510a7614f44f0803101de276c12c808d0f32039427588b50bde248402f809313b901ae4f2844f131a231c3b0879b011e0ce445e81870c1e08040eb81fb13ba0ad40a289070bca07cc104827d00d6225c02f83cd0e2501ae1dd89de8063277401882a700d621244bd88470a7a27841f689de80d720c44f2805109d6135427689db04b2023407286b90f321b340494031907a20c44f2897700a201fc27584d509ba13b44ee80310a7a21244f0897b108e0fb44ef403193b6096404680ed0a5204f43cc82810c3208343f38489129600c4035810701421ae20ddc501042903b612c88ce80d7276c3cf80ec80a314f44f0805113ca105c4ef40518a7a01444ee89e3054e27841cf806b0c22183c073406b8a7a0b544ed803d00a20a94243807f09da004c30c89e10dda1544035825d0e1a022404940ed8632166a073c211067a161a050c09f0761016602c86d881270c6403f8045042a1f9c4b7407d837617c2028c05113c5018619e88e880b7024c03e40518a7602843f2853d13c20aec4f282d513b61bb427584dd007a016c113804500c216bc028876f13bd018629d89e5106214f44f081cb055d016e16a89db13ba14a418e405193c201844ed89dd0226016c06e8263053a0144073405b93b6044c41888870f7203b43c9805b0f550aee050853d05aa276c27584d509da0fdc15d808907820e4a15dc045063a004c4ee40a18a7a0b544ed82bb014201a215dc53d13c214ec4f2883105aa276c4ad81cb055d028629e88dd13c1004e04c801280ff0b6452e853b0a7a1354275870f00fe02844f189e10dda00042b7828505760e5442489650e7e197c22f86d0872b1b3c4f08395071202344f246cf85aa276a1cac5af055e00041cf87b881431c3c15189e480ff) (ReplayFast.packedGroup 6 0x844134894286bf0ae426185bf1a32278c223802b0515026604c835e89b7343c26d479383a21492073c9e30f520474093812912ca1e4c4f0833d01ce277c4d686630b5623ec48e47938f4a1eac3c987a68f571d744f247a793c60474093812901cd1e964f187a912ca277c1cbc9ad072d1b064d6858886b30fa4360435586b20d523c8c53b1165102e20589e0837f05a424381be8eeb121c3ba477d93c21cbc37883ec846708cc4f1464d869619345f745b1980216c22d6c5ad1a32348a2b5c7e311a909160b8824b048911364f2810f08990d2e1a580d70ad624c415c474d8b7e0744261411b935a046a3a3c40d0dd6126a086c37102191cce38280d68e5b1c1426143cb83f601b43af43c5806a13f42fd83c507960702043c7b9055e16bc0dc854f13b6121c31c803d032e050c27880870fa5070e0e1861288171d64205471f93ce145c1b24719821e153a0e1c76f0f721bcc3a2885b0c7e168c1dd86670d7e01043508487038613f237ec29d11c20f4a375cc4f09851ba64ef876f09f11b164f080390dea0b3a351c691059d03f607e80d70ad624c416945b1884230242b5864d17de0b4a2a4c4df0a4a15245f743518b620d4232fc3570e310b5609482d482e710840b945ad9a7a16b22edcd3d0bb5170669e85c08c5f222c69445bb8f2216ea2bacc710ae9126e638849a85130a246244287850e311a289c2871891002e143800a817f02fc28944df817e31121a5c34b09bd169e1a585a681fb03f426f4395872a27922f0c0150e3d047e08f89e6866b0cd44f0428d8de61bc414645a98c4e197a22fc6a313c10e76094845e830b11441ce417f8d2206120bcc40f02fd04fe0bc813e89cb20c427245478e9a278207fc16d01fd090e12189e08a03150439640d981b22782183c947060d0aee15d89e6871326341c4426f84de151a1fac1df0a0107be08881ee85970b2c4f3402d819a0b840c1802c84cf099c4f3423587ea08d2299c7c50c5d10663e5841886a316cc1a844318efa31f42998c490bc216d40ad43518b5217820b5c16b17de09dc1438351056e1b140b58351056e1ba41a584308dd32fbc13b8287189216d2362cc3b188e1b5c1a5843089571a4439b435182d62fbc13b828706a105ae0b582870696169a0b5c9e300161b144ef8c3b06a20e6415b8c7d189e05ac25546c5988e16cc1cc86a518f9108607e85a682d70d2c2d3842102d5187e4f283f7054a0e1a2dac9df189e14843994089822602240794533801631242d944ab989231743754421838a2db44ee8b830e4605ca1cec4ab13cd0dbe18c80f286a3313c4ef800b0b6a16cc2908c3b188d0bce4f0824b06dd0b064aa8746850314441ce414d86a20532139c9650d8906163b78280827b0234283813c80cf1d8c033879b041904f60f0813c829b0534179403781da09640a18215063200da01cc9dd00721bf20bfc2730a2a14cc1604039807218244ed40398f4a061405c89e507ee0d5c294808d0db206a40bf820d00721c8409f832a830b278c4ef86630ede1bd421086910c8225943b786f5030a1ba40a8861f04351e9620b89de8e5f259414646fd8d62255c348893b0842183c39787e111561bf422f8901130d10864d689de828f27941a98156827f04fc0a3842f0841110e152848708850ea640e833f9192279a11cc8870c1208e20c2c96513be0cfc3b889ad0cc605440c286e9075224722c4c663012d12f641384bc87df0fbc68c85888e831d044f247a193ca1d040d4479b92fe0ad23cac127021604844f086910f721a8a3c7c24b09211b964f385070dc91e364f086870ec11df6143834b0b4d1dd616d853b08f91d964ed808d07ee09343be475d884614f43ae40ff885e03fa3b0c9e10c12214a3aec1dd0e151d362a088b0823f26bc08dc37b0ab900ae5ca8b93023e046c01547258e4a277a385c3570e15112e3ed897c805f2794225802e8e830fdc36c43b393ce082c1d9473d822a00de01b80f280f71b0c03d444b854e112a121c165048519e608986788e771f9c079401d803a1312326cc010a921cf22d4c6d702b50d262a0864d0a9d06f64ed860903790cd61258348860314ec45c4267892e297419a4249823a042c180420584ce0922037c14300de08121cac32b072a0852251c3fd127d02ae0558512891b35cc6ba865908ce16a400184a2862b005c00889e708520c52150c68d05411026348891e84a71eb4204423584a614ac24682348bff27941b185fe8b7716ec68c8d2687a7145c1e9452393ba15141a584310a46276c3918bef0e750ae61a582b88d9b035436640d98c12036239fc1c30d7d196e142865a8347047c1eb81a309811cf660480d68e7715145c18b6d017d148e0ee8c7b0a451ce64f3835d10d11cbe43e86b089c7157c27189368e5b05c4068823713bd06f60de89da8483077c37a82408e530fdc39446538a820b3a269c7a109a506b632981ad0e5e1cb43c3890a861f232c187473792be0c42399cc5d18e513de4f3851706ae13da398c3d70af5061e3e881868dcb279c1ab86e48477240411d4729931a2022393c357126d1c864f283570a0e0e2a334c2a30cd11c7e46589e5063a182a38cc507003e1bfc02f44a38cb211240a485fb007620640cb814509451c5e37a8560895726b4255438989061d8c1c4471392ae23c2388c62d0cb51c3e4aa87db1279))))) (q (q (q (ReplayFast.packedGroup 6 0x80c2e186a710e60be42eb82d5058a098426b8de71b8618f205ac9e10976279c1ec824b086e374c6f781dd18fa278c2c58891004a277c2f0812f0eea358c6e182ed1b0a0344244402d93ba001410589e6800b27744ef89e313b600b405a802708ee11bc14587db0416121c4f0817113ca12ec125811b13ca278c4ed80b5004e1094145820b090e27841258663000a077c43f86c3108e212410f85cb02720ab2002c9db13ca00b44f089e318762dac2d98c430b4e0a1c36b8c7d02b6354c1a884df07aa02d40138541041614b429b80f9086e358c1ec8c0105162fbc15c85e10eea1a9c2e18d8510e60be462787db1a32037c42388490c0234145c1800503fe355c6b38857079e040c2c682f51b9213646f3834d058a031c2708de51b86166206fc9db13ca00b44f089e318762dac2d98c430b4e0a1c36b8c7d02b6354c1a884df07aa02d40138541041614b429b80f9135a10dc6b183d918020a2c5f782b90bc21dd435385c31b0a21cc17c8c4f0fb605c41258d190b9a157424186fb108a2e0c0028dc303fe355c6b388571b8e13646f380df0b320bd42c681011a0a14cc300411b8d8226b433182850f520ffc08d88c91092182c4c0813911ea1e7410f85a303de056208dc5cd023623d434a83c682b317cc1064103980204041c8835e820334644f18c01088e096c1af40f98cc626b44f187db12be3194633851d0d921cac07c88471092260409c8941128a10740ac87f50c5a040207ccc6518ce1cac3ed85cd100e0a744c588e511be03e2080c7a30e2503e64af8c6518ce147410c87fd041e1e1c11880f513e20fc4091815d04260a94159834510461b5416689270af102d64f1837113bd00b64f289e313b60dcc4f0802702e2092c44889df03be082c3ed828b06f627841258171112207640ef8487084a0b940698677005a129c2e5823d01f20404081832b03d607b42c280b509c607c21bdc6c10e8626b433182550f520ffc42488f513010dce4ef8371907a047c4d789dd107a27843ed895f096225cc1b889350d2e1a3434a822f046e178a08fc9af13ba2784258811f06e3278410585010ab90a2e4af87db047725241b9411f8a7e26bc11d868d0d2a0dc4328811f0fb21a1447f84988477257c49a84a90fbe1f6408f837b06e208ec1de40079a32278c003828a8c0f13a43144601928e26022fec5ed0bf90e5e4b283968b2f215c02886590b2e1632258c83d096117f620282108bcb168430045e3867a1dcc23545e1989e31644ef80810c2e1d1a2d9c5a70c9914e64a485388b0f379c6e38dd501bf135406f456b93261b9c4d687aa886b1dd4101843500421e4a14ac9df0b66279c4c7809e812b0314361820d052a0252276c9e7107a161a1bbc94909d90a0e68688731a4618f41418de71aae0ddc2b545038a56140c24b45d99bde135a2c7c7db0b1d171e6f384e08ad713842b545b99bce3754453856b855615aa2d9c9dd00721a0a2d5c261058915ae13081f68257359c095859081af1c1406b42ed8b861a9c43082ec890b371c24244df9a32278c2de85090b750bbe6bc82ee879f0f3c2ec44d9879e376a26ac7570bb112163ab8dda883335b46bf43e19ad6171a1efcd6b1afd002e00585b2869b38641f040c79c32031a16ace1b0bc50aae70d83e084c3386c0634253811e1552110c9490cbd019e241898d00cd07ee09082d483f3094c108400d801a0f7a0f7c6070ad5046e08d89e6821b04344f34059802e1782029c05300ae01620f0c5b913c9069e2938260827f078409f417f82fe278207fc1e101fd05ce3ef81ee82130d2c26f40d782e6035a03ec941129a24f2021c419087501061fb838e8073277c15d804300821e8401c8031085a10bc1b389dc808700e43d0804113ce10b42178a5d06ce2772020c041063618744af89e28083010437689dd090a1e8401c817d13be0aec20b89ad13ca1c9c243804313be07144ed404384a20d3426c807c8083279c01c89dd04d612143d0817d0082276c05d8251069a079c0f48487079607ec05c831d057a0c4c084847c8083279c24287a1063600e42f28043034e13ec0fc8221008107e601c89dd090a279c3d0826b02fa1352020c7a1090e1d4c01c86b703f2279402085fc834f077401c4109834e0aac08444858f4200e429e89e7090a277a026c04d0ced032e45a8413108e18fa01cc0cb13be263c2d5809f1092211c01c8674890b00c415d427b8e061dc2065c0cb082a277a130c48504c1032e4ef89e704f627941ab87b10f4205a424380ca84f70f0413d87b90c2a278a3d8c9df038a276a31dcb950c762e4a065c9e50a0e1ec204cc0cb01311ec612c807c8f43278c34887368eeb34644f185670e651c963ed83aa833b1f3c0ce41ff9a1e348c0ff40078a12001a03ec9e5007a01f209acc670e4a3192010c0230042028a095c12b025a08ca00dc133026a08ca00cc0190036028a399c2030a12149215dc9e7135a0aea317c9e503c20bf43d044e793ca354c1ec84e685db21cc70d82ec8bbb05a43ba43ef87de355a2edcc090e6501062ee80408b5b0a0c2ed45259a1a16b2206c525081916b631785ac853b0a7420388068bf30b6c1f485f8837b255440d4041807a01040de458193ce145c21185808f5720c44c347a798761d1a28fc51f1ac6359a2dcc08d0b710e76090839c875f0ebc52983b48f4b) (ReplayFast.packedGroup 6 0x37a427042ab9bce0aaa1b4cde70bb10d8e6e48dd486bf37bc1d342d59bde0b521a7cdef09a10d362e083e086930f541f043458c9e170a18fc5c10b850c462e085c48213042418f40d781ae1782139c0d704e50c2e3a287a4839b07344f042218d22254a055c72d0155035e06b854883ab08844f2413b8276122c0ea42e985d2137a180c15b06a2137a17ac16701320832063c53d018e2782176c507066a0d8c09242e5838e0334168c4bb0dc90a9e35785170dfa0cac3de854c84a71f843f1876f0c121d9a0cdc69b0d32276c3048253042216a400082a70335094e11285eb107e1bcc10682530569036629e80d884b7096c10842c193ca266c41786ee8567257c09c862a829718244ed40d781ae16ca026c0cd0099034e069842702950ab64f289e10496059413581670f160fa425b86c28297052c0ec846881a7034c026820c83df2dac0f742939112182420f4061842e018213ccd6307b21a9a0fdc3270aba07ec19e42738e0a1e9a137cd6309cd096e32e83e280132e0c4ee8393001102d62d3834b0a26042418f815b0a4a080c05a807e8487042462c42398e2a08e211bc9e7131e027a118cd6307b209e2111c7c90581086648f869500c103664f0876f01b1084e1ec81b6841f2494338418d93be1dbc33189650319081630a872e83ff2fbc0848c3b0bc107d62fe876a835706ac4f041f193c2034c38d4091812208320f7cb83017d071e0e389e083d7226c2ae41d39ace00642c841cd8eb21a1c1dd403598762e0c07e8c43189e31644ef8b6b0b4e0a1c36b89dd13b619f42ba8035017d071e125824283630d5c1ca419b8bfe08320c7c9df0dea277c3b7838482b30a1c005413780ae085209ac25d0eb2066a08fc34f0d6100361ec800d13c9040e61d8659089200343a6403b804210fa006c13511420c2a002c9db13c6001401d89e7001a2784081853f0a7a1f6c1e487370d1a1a5409c810f0365040e4ee800d0076040c10589e68207003401d89e313ce27840ee824b11221a5c39b41018ede1854146818e816b008400d856c801b1a444ed89e3000a040c00683490076279c29d854f106620bc3be89de801b040c01d89e713c6276c00684230a2e203c149400d93b600ec4f389e3101e278c4ef876f0c8a168c4b289db0076182408180050c2a1d1431889a5119600341e381550e9225044a2874f0839003616d876f0c8a168c20d89dd0cc60a5c4b2815113ce1824080846308e610b421785f70a961514352861508b602d422f84cd04960034102826f015a071c0fa81d3103104063b786450b46259408082d08237043c11141079b8e0f3c15f85b88207278c4af86910621040614987a90abe1d1431840f98c120c3a06fcd1913c6056c1df87330406020409a877e805f175401740cb83fe355a01dc03b13c600144ed89df0dea26343d589a10ede1a4446587db0ac60f1c44e89410e9e1824418832080df1684331827300b21a5c302405992ca198c1b4403b93c200144f189db13be016401d806f1056131c08f89730df61be43c4823680df016401389e280b300144ef89dd041620c41d64045886e379201dc4b108d500d631d873080130f5c0a6400593c60014004895f0d220c42004c9dd0012279c4ed854513c6032c4b289db000a279400489e70c1201bc28380350a7629741ab836513be157c33180c70b120a143d48487051a1df43748551124608940b08137055e234402f805900760de4022804b09f900d64f180cb12ca276c00289e50012279c304806f0a0e0d5c1cd89df0abe1dbc33188e30f520a340c6863108161794083863f090e13f4112803510f5032e4ed800513ca00244f3860900de141c4f1842306ae10942c0871f13be06a4298852703be1dbc06586470aa2248c2f8825d090e00d425384fd032a0e540f680650e41032e29d88e10c121dbc06588e10c12216c37986f1116e201c41d88030c7e060431083ba8197169440b85510d16200c3c883010c4e186c3ff40c78cf61d8205ac9df0cc625943b789e704ce157c26e87a90e8a0632037c9dd0012279c29e81dd13ca141c00289e313b618241cd84bb06ae1d744ef855f10f61dbc2c4821f12ca198c3d487450c9606342f280350f1d002600289e30012257c34883108013277c004817f13b5002600289db0c121bd43b788750c92190c24389e513c601bc4ee89e30fb6276c4f1800513ca1d7406388c5001101be360812f12ca198c4d6828513ba1c9c48c819f005a11d449380b503ba08d403780cb00060632065c32b072a017c1d783b1054a055c16683450196103c28881b10fee0732065c76f0c1222dc06588010c8902d636087a9135a259437a86cb064e21240fd872e80131bd43b786090d2212b43a780b511ca0022063c9e513b6001401689e30eba1bd43b78609019622dc3a588e511be1d3c05ac95f127e0dfc2ab8786805b0d4c2a085f8800b27744f1802d1bde278400289e703ba27942838d530b4e30ec14385b318fa0d4436b815b09be0f5468c8c431802276c05a89e3005a1f6c4af89e1000a279c0ee89e50a0e276c38f83570976145c214842b024a140c39c8375043e14d439b84990496205401a868d091e21140cb86cf0be20e540328445076102d66e9843706ee2fbc12582b907b20d5c05a853f030e1cdc4418d851a0a1a5c346884500a60efc36780a31ac6)) (q (ReplayFast.packedGroup 6 0x1d2406e83c901921b5c5c188df04d21a2468c84510aa624fc682858b0abe25044a282b71aa2313c01a820f0ffa1a0426f83bf09821dfc3558203017e218435384b90bae0a0a08fc9dd0416002a086c9db09d2198c4d681f481bb1f6c47280dc816b1a4c00584870ede259433181510bca18fc27e82250881022e4ef89dd0016276c10581c5000901f63db813f036101461ab85070d2213d43858957031d001e42b80511ae635d432c858d112a0cbc003406b90921cba029c375051100ae0a281348017002c4ed89df0056014c304811e80a7014c1bb801e801700ac00589e106ee007a005c00b0009014e4ed8609045a277c4ab83770cc618cc35884ef0d221dbc44187e11282054434f86bb02aa07243a786db0dbe133c158402b86ee00aa022c08b00d60ad40d4402b805618cc4f1402b93c6277402280b500fa2774015800b000901164ef87af136e1c4c225858f0722220c47a86970d1a08bc086402b93c2092c4ed802b0526009c4f3402b93c2059422586ff065612ec3ed89df13b600ac207829d080206641d485af03aa017c25b89e70906142c28689ad0966070410f859d041900ae099800b13c2059422586ff06560ab46c28b6b0b4e30ec1438bef06961b5c63e815b1a32088c68283bf128a1f6c33583d91aa6358c18086ab0496277c28381dd06ae07541e98053170622dc6e9802b189e028c16481ff017e239446f82030e121ff413c85910b7e21cc6b3844705f2215c15f80448267009c4f340b593ba002c4ef893313c200140da837a8137103405a407d93ba276c4f288cb0016277c49989e3000a25543ed861502661c3c407860907b6195c124807d037a25142ea88330de60f24203844d0aaa22fc0da809b11ca237c0108321074a224c2c2865b076904ce005800513ca278c30a87db13be24cc4f081b506f102d6375849a804327843b4874f0ae50066010801902b9027e2af89ad073502666a882c08017276c00581c513bd002e00589df13b6174c10b83d100ff26dc4418813093207e43d688f70e25002e1bb800b13be027c38389e7135a1b9c2ae8849108e255c09c835e80c3370c1ec8d63068a0622015cb9513b62e4c31a863b12aa038438881e303460a142af87348017370c68c89e300c22dac2d38bef0696144c0058b8304420f646b189dd18fa27844ed80990a7e088c6c2837b1a0a354c1cc802b0d5621840a3813102661304084815b077e02d45c18bef16d6051c09989db0262130411589e1013228ec03089dd044231f42f881d102ee01fc1728c0082ef051c11089dd18fa2dac2d38bef0696144c5c1813313b604c4260810902b6278404c853f1b0a370c1ec8d6313c60dec6a9800b044634141cc802b0d562184225848f0b1e1a5c21b8d1900c21c243ba827910e609bc42b8d670b221dfc12584a705a102d66e982d510e609e410180b50efe007c600414793c2026429f8d851b8608841ec8d6313c60dec6a98c7d13ba2e0c5f785a70696144c00582231a0a0e6401586ab10c234640308357028e2dac2d38bef0696144c0058c7d13c602641118d050732278429f837b1aa6112c4a28d850fb619ac2c789df052210dc6e189551a3201845c1822107b2358c4ee85210be20a9c2de86ab10c216d40ad83bf040609e4439826f10ae359c2c88709010208c44ed8b95034609d40bb87a3134a1c4a118cc4f0485051e6e982d510e609e428382310406051c1df423180420064119822d0729051e2da815a805734644f18b6b0b4e0d2c28984df0b7a056c01581088133370c68c80610442169c5f7834b0a26002c5c183d91ac627744ef852118fa27844ed85b502b60ba40a38131026613041188dd30572159c1738099028e278c3ed861506f2276c4ef821713c6185425a89dd04422784068837f0912173c16e82d710e204e415e85a30ade08fa04ccd530eea09e417182d510e63614068848905ba0b5c15e809906690b9e68c89e3063e0d14284870885732fbc5b58081189e090a118c22100c2278428b83cc828f27744f0814704d60594257418990c216b41a7414796d6169c5f7834b0a26002c11080610b6a31f40ad82e91b86278c4aa8b8307b2358c4ee89df0a42276c60082b906d2354c3558147044201844f085170799051e6e980e103120d8c040877504f20b8c16a823110e6032c6c285bf07d2313c173814703450a9e1ab8019046608b4153859e86d3278c30a87db13ba163c1bc8697045d018603089de869f09e41a74363989e11b2030c88300c109be26a848504dd0d3e43982d59b8610dc26a863d04df0b541b48261058901161ec885704de0d8c022834e8723220c4ed858f0d1a1b3a1c2c847109222b4409437b8fb618541bc434d89b60fba188c31112ce0d321bcc9db0792204a160c37b02620de2110c9e304421f6c4ed89e507921f6c4ed82c110210dfe4f18833105e04e439b40cb9a32032a148c8e5052108864f0837f13ce278c0ee837f13ce27744f0853f0442163a1bfc9e509ca277a1bdcd5113ca215c30683799a32165c4f143738e7e1aca0d6c411035a15a21afc6dd07b906ce2408459036604e21a7c5df06e60d3a054c0a904290d3e1af834f05890dc66f2837084b71d1412d40d79876035a0e1cd67083221cc082863d09aa0aac1b485aa823b04444f0811d03850dd62d884210bb50dce6f485d886e3) (q (ReplayFast.packedGroup 6 0x1b4c2f2857d0b3e179c3c240b381160dda056cd631aa2279435383df03a6052204cc171090e00f412883f70a7a02ec448808903ce07a404bc31d0fa5022e4f381710a7a25c44ee407d828a25aa03bcd510a4a1c246a889e50d4e0f7c095843280ab279c0ee805506c20bb2037c2170431016605d89e70a7a162c04681dd015901564f3850703ba0492028c39f0409013605d89dc806b06dc28f84188043278c001800b01ce165419882a88007000c4f1401f93c2092c0b88890800f30045f780068007276c00f89e10006279c4ef86cb1092211c37a83ec8033164400c85be803f0a2c005806f000a000c02c81bf003e277c4ee805100ee022c0378c3b17de0d2c62786811b86277c331800313ce26b402c800513ba01dc1ff8927003e083c3bf8397050a374c135800b02fa01446a9802d1b0a00d42d382870dae06fc195824b07b2358c4ed8c7d02b60c043558861009a077c12083f50a6e14b4010851d02ba19b415282cd06b60d1c02a404d80de277c331800313ce26b402c800513ba01dc1ff8927072e0a14005817d00a2013400f81bf0656092c2438327090601f40ec86c306aa1edc15186b9072a07b41668303032901f66e1800b00b227740168d8507b2358c001806f000a05f40288d531876169c1438bef06961b5c63e83010d5621840ad8c4f0d02277c33189e7135a01dc1ff8927003e083c3bf8397050a374c0df832b0496224429b852d00421f540ae8055054a01f2045c00313ce0e5c14289ad065625944ed860908ea1bd43ea819f076a07ec02f87dd033101f61a382cc80ef12ec005842501a50086037800b00b200b46c2800507b2259468c800313ce358c4ed8c7d038e02043ba827910e6008442b8d670b221c2468280f100ee251c150833c80df000c11b89de80b3000c4f280518a86277a01dc6bd0efe119c2c940358eee0ca2017c0cb0b2200ec2df402b9aa2032c6b3809880430afc6e184370b0d000e00589db000614f44f0860913be07344f189db0a8a00ac4f2800b000614f4010803106ae141c29d8a5d0e3e0d942af89df13c216243d480508057278c00580030042277c0b48615001614f44f086910069008600189df0016276c06c80048007276c2a289e3005e00ac4ee800b000610b421786a503e1000e017802b13be00844ee8003004200bc01589dd0d4a0162001c7e500160b6c17082d913ca141c27d80e70d4a279428384fb0e16027c00581d7027e255433189e506ae141c4ed8539080a104c3b5800300bd01664f2850706ae13fc28a82810016278438d817d019a06ac448824f00de11f42498059094101be4f283570a0e002c23f847900b303d420083f10246055c03e402f805e278a02ac9e502ba03ac1f88156805f002c4ee820b0056277c01089e5013e0d5c283866312ca00bc1cd84fb09ba10b421787a905ea0d9c028c9650ede198c4ed8609001605a424381bf023a00d43a2863f09f2190c0b0846500be0aba01ac9650cc6002c4ed811d016500be005820b0ede198c4ed8609090e06fc4f283570a0e1bd423a864308ca017c0d8832b0be2025c14283af06360662015c9df00422774017802b006900be4ef802113ca277401789e2806b27941ab8507001627843ae89e313c212ec005802d0cc6027c4ed896509d2025c3d480350cc6025c3d483ff13b6181c08686031092168402c87770eda19b4157403590f6060c066806f047a078c138864106460012017c00b04161dbc331809f12ca014421189130f520a340c680b50c6100ae4ed8253113100864f1803513be047c20b89db0c12022c30a88cb13ba002c3ed8955101e0ee407080210a0e027c27d820f085a10bc238802b04360d643a488c301ba0f2446f884f109609a41dd893f0e9e143c2bb87868043022c005811f0d4a05a40df89df082e276c407845b077218243ed89dd119606644aa80350c2a3544017842d085e11c4231802b0af6052402a802112aa277c00589db101e0ee40708131098231ec2d3803918760a1c3528bef06961b5c0ad8351090e374c30484371b86358c085869b0d1220e468284650b761dfc3558c4f0d0207bc04085bf0a4a0d343538d6705c60bdc2eb863d055607dc13085c71bca1c04177858d088e3462010c7450192008434c8943017e20e40a281790bee0f9c3664055801605a424383b903c61c442af82850f7a125c34e805506da14141e28450805f35442d3808b023e00e461d82870d4a2fbc1a586d70016121c4aa89df082e276c40783b901c2374c0df803518f6182430a84371b86358c22b84f31a320c04627855f0d02083c260802f021605cc34d868903c615ec0a488391a0a08ac0f784b90b7e1aac23280df0146032c22386a71ace163417182f705de041a017c6a512aa1f6c4ed86090c2a002c3a28021017e17740178699128613ac47c893e81931d1408d82108057002c2318471085e10b40b48487082e276c407845b0772182430a88cb02e61d1401080bf02ce03540bc85f70a9611441f380ad044a0704047830b0056054a017c9db11960844087802e817f25543ed89db0c121854465874901ba0f2438c88df04d21984251403593ba022c135800b02fa2dac2d3811f007230ec0ac828713be105c4ed86090c2a232c21b8dc31ac61f6c4aa880f0d4a0ee45f7801f1ba603840da804d049609141a5848d1b0a) (ReplayFast.packedGroup 6 0x4f4039801b13ba082c46e89e280e700f424383f7063a029433c8036809b006c4ee843913be082c0b8824d13c601f44f2863900d2051418e861512ca0a341ce872f021620cc04340058096001200dc08b00f200244f187db09310026004800b13c60134126894900260cb4247803d09fa06944a3800b07ee354403e85af07e6278c3ed804d0002077412689490026100c2958535065a123c01e84fd00e6370c3cf8c3b17de09dc1438d05128a250463e8d191b0a30042d987370dae1a543468301021e1c9445e88e111ca2e0c6b1846b13be0b4c09d8c4f0ffa1aac340886101be0204353870910e6006c0e18d671ba6215c22a826e8013002c126807d13c61f6c0268013065a09c4004807d0fb60f2430a88108013002414c81630e6e20440bd815f0705004e34b87368013358c68c89471a0a31f40058001187625245f78277050e2db41a586d702b60efc18089e3007a015c6a8848f00fa01341268d8513ba2e0c21d8723083e07fc60081050e121dd439b846b0622004c34b88730f3e0be46e1800904dd015e005804d000207741268507011a17d4079805713ba118439e84c480f3022c005800113ca023c2478949007a0fdc09e80790186114c17e86d880f3279411a83f7000209342fa808d03ba039428380f300ae01e41ab879b07160784161881501c602bc053853509fa27c40e78214811f278c3ed8498811712ac4f1407f8dea261a024c001011a0fac126830910da012409b407d93ba06d403e80d103ba14fc337840705be0f9203ec04b000901de4f389ad067101b603689e680e3255c43e823a80df1b5c180406d935a1c5a035c9e70dea26b4418855c80d3121c1a0406580da1bda02cc06d00b1018e05d867880c31d9401486c310ba085202cc07103f9015635189e080a7121c01e819280a3096401e848706821e7c04b84fc808b01144ed817f13bd011600580cf009600144f1800313b601141ed89e0809f000c41e89ab13ca276c1a185eb011e21dc1e1838c808b27744f089e5009e0d741f4800b05b6276c4ef878d02ce278c02589e50a0e01140058487037e000c0a7866501fe066c0d0809d08ca02a2027c60913b5012e005804b009e082c4ee402b8c7a00aa027c9db038a277a025c4ed000500ee00089e10d22247c017402b85561c04015402f805e00044f089df009600ec4ef800113c21a4425f89e50396278a025c9e711921b2a01dc357005d00ae1b8802a807309e4009402f8002278434889df0ede1b842ad803b13be00044f0803913c61e54025800113be278401c876f0d221b144f187db0dc2156c1e082630c8a106c20a88850cee00f412e89650b92113c4ee8663052e069c17f859b061a061408b8119002e05b43a8802f051e018c23b84cb09e5012e02889e48077279c13d8742805f00f4034827d05fe03ec37180248057098416240099a0a34643848b8313c63544015814d001200ea009c7091ac6004a012c6190885000600080250a7e15044f389df135a0e141654025805e00044f189dd080e00941f282db095500be0128001005e1a5c17d402f800203144f187db12be00bc24e8934805f000401281e703d21de412389dc804b00944f2893313bd00964f1802513ce009c000802d13b900964ef89e70dce17ba000c29512ae0004012869113c61f6c36385c9005e277c4d689e30576013c073806a805f0094000833300fa024a012c9dd0002278c017846b051609440b883cb007a124401289df0ad601bc04c89e4805f00044c7883d10ca277a012c23713bd004e03b812d015900064ee89e300021a4439b82950002277c3b786910c8a106c00985b700b1004e00080130956278a009c9dd13ca02ec14a80010d2200f412889df13c60e7c331876f0dc2185402882970f72042c41985cf0caa0abc38c84910b5e134a000c9df0116000405f85d307a2085c03f400193ce000429a802f06ae0fdc4ee80bb016600f41288089046a022c4ab870d0026278c2f885170e6e112c34b848f0f3e097c23082150096019418283b10702111427b40139ba6022c14a89570e1a34140b5802f07b2358c60080b317de2e0c16980530b620fdc4ee80bb007a09440448c7d1b0a278c68c8737089602d434b848f1aa61e7c05185b50b7a056c35583bf086a09e443982f905a900064f389dd017600bc009805513c60a5433189e70166277405d802f18022fbc5c182d30b620fdc01e82510112148463e80250a460204337823f05860d8c138856f00020cbc2d18323013e1902012c08b052a278c4ee8b830b6210c463e802f1802014c2da815b09be34644ab80bb07ee00f412880890ace00944f389dd01761a5c1794025894a3414384808b12ae19cc49d8dd3005e0fdc030881505460c1c012858a80c300bc059803d04a2022c6c2879f01460182009c1e9002502fe01786b513b9020e041827f01ee03ca059c08b06ed00be4ef89e3017e0a54331808b12ae277405d821713ca266c059825113ce1f6c30a8291005e28ec441858f0cd6112c159810f06461a5c247894509920eac19b825f028a1aa413885e5062e15fc2be89a51222179c0d6821a805f02fc4ee80bb13ce077429483150669006e2c8801b005d02fe05989e50116278c05ac295042e220c087866312ae1f6c30a82910e6e19ac22581b307560c8c34b848f128a0ff412f86a90eda)))) (q (q (ReplayFast.packedGroup 6 0xa43ba80390d4e00cc68280cb0f8e040c021843b0e8a0f241f64033806a084c4f24019987602ac02587090032032a00fc01f001100be30a80a6802b278c00a82d90116256c25e4015853e00544f1801b13c200cc00a801b005e278a019c1bf0bd209640a1821501160bc414c402f8d4a2782012c62f0066279404683f703ca00440ee89e113be28e40ef876f13ba012412c80e9005e02242058115004a0e1a024c60904b203a2023c62f0066279404683f704b21514074403b842a10ac048400993be003c004804700761a5405a80990b9900ee004803b01aa1ab2023c00f00120444094826480770344007400993c6003c255844b001100c628380ec802f005c4f0402f811a0fdc079402784b20bc4089804d0052016c14c89e28047006c4ee89e30a5201ea007c187001d005e34880308027279409e82fd00460832007c9e50076278c00783530016014405489e1019a0fe43aa400f801e077c01d89df01a6278c3ed855d012e020c408400f93be004c4f2800b07ee023401d800f043e096401780a5090601cc02a89dc8027277c01d800b04b2279404683f7007a009c02389df004e005401d801313ca002c02889e10182005c2b880f713b9011e07980c1111201344f04027801609644f280130076034c4f1806700da17342b089e100fa01fc02c875508060cdc01389e308b2004c005803b13ca20440d7824d011a0fac1db8047129202ca023c049007a21b4023819c80930934000808d06a60fac01e886d033a01d403280490322081c027883113cd0126126808d0002019401e83530682012416b82dd05be025409c80610081009e066802680b301b44f080bb13b900be01781430076004c005825913ca02344ef80d300b2002c12c89e30286004c264867f0951016640c806500b2077c2418326807700bc4f2850700160964046805f0f32002c01789e50a0e02341fb89dd00b60c641ab803a80bf151435a89dc8027002c01789e507ee004c008813d00be12ac4f1405f93c205bc40a82fd00462772009c9e500260146100804c8027278400989e2809b278c02880cf13ba014400188dd0d4a02144aa87db07f600f4051804d00d6277a026c9e500be023419f815700ee096401e82d908f61e7c034804c80ef19a403b408584b205043e64077811a09640268143015e1e7c3c1892313bd017e03b89de80a31f6c049808b095500764f1805f13c625543ed861d13ca00a404e89350a0e023409e83f700220d5c00e8257010a0794028405f800a277c3ed8955126a187404589e50402000c36881bf13b6203c33985070342119402f40518c320142042c9e507ee00f412c808d0f3201344ee407b808a000a02dc03d04b22794008808d07ee04f439d4045808a276c46584bc8047079402d80b7010a141c01d8036803b008c00e40178182005403d40118022005c04340a78cf6096a004c00913c1004e0b8801280c709340314073814e01cc4f340d581a60352025c273009502c612683ca814b034c259405d800203ba024c24d011a000403283eb10da0c2405280b101b60124285852e809f01741c7404b98021e5c06b40018002012a017c02f0095007e00f804e8057007c01540d583d6279a069c9ad13cd034641889e6819f11ac4f340cd8962279a064c01f0b01019e03389e6818b007c1d940c3803e099a05fc83d13cd02f639489e6816b26344f340b3858e279a057c20913cd02b600f8364815311ac4f34027804e279a053c76313cd028e4b089e6814317b44f3409f803e21ea04cc78113cd025e42389e681270a6c4f340839092279a03fc6f913cd01f637d89e680c320dc4f340579062279a027c9e700fa024c4f040079ace215c0068006803f013c4f2898d003e277c4d6889b0f55007e0308057003e013c4f284990011018602789e5106201fc4ef4057809e279441889e100fe277a027c01f0016013c4f083f7007a015a027c04f106201fc4ef404f803e013c25589e280ab1e6c01e804c809f00a400f800b0a0e0d5c04689dd009e00ec1c689e103ba093405080bb109a1182027c01f07ee002a026c7e706dd00ee027838c803f007c4ef89e10dea26b401d89e113be1dbc37a820100a900ee04b89e4803f277c00f89dd0976006a00fc9e5082e007a018c76f059d00a601d804a803f077401883a3005200c40ee801f13b900a60ee8229043a027c4f289dd04d600141fb804d13ba09ac4ef821d000a000404f89e507ee026404685f50a0e08a443a806100521312026c04d007a020a04fc83100fe277a04cc36b0db1025e4c687aa8117024c4f0808b02e2151c0ec81db05d601f44f3854104aa0ea441889e507d618dc4ee409393ba101c04580bd0126279c16d89df0ede1bd44d6855d00d6211c42488af13ca18fc329851a8127022c16d853b048e2772047c25902d211940dd408b800601144f3808b008a000c0f989de8117278424a850113b9011603e804480ff26344d6807e808301044f2408793ca0bf43a040738316029c1c4402183ba279c0ef80210ab9013e05381e0804326b44ef401b803614f44ee8073000a277c010842d085e0d9a010c9e30fb6278c29e800502fa255403e80030b06276c0ee82390f5e238418788bb13ca16bc283858b0eba0d5c027802080f31f6c4af861c80e7278c145804d800209340ee89dd0176006c0268507011a) (q (ReplayFast.packedGroup 5 0x286c2e88047006d004e00f80290012082c00387e505b20b844f180f913ca0fdc0094017803e001c0048027041500464f2808d06ae002400389e50e42141c1d080c2801b10244f0800d0a7a0022006c40913c2092c0ee89dd11221a5c4a380c4800f001c004820b13b9001e00889e3000e145c004842313be1dbc3318965002e0064348800d059e077c37880ad13ca185422f872f02d2047200cc6630ede1a4400189dd0a52184412c89e30012007430a87b90e8a089c2b28145063a17a417884870ebe014c14b843d02ea0724189803a802f1a944f1400793be00240018663000e19ec28c89e312ca00440068017110a18443dc802f0f52279426e850706ae009406140178cf600344b286630ede002432383bb0032168c00b845e8033146431389650cf6198c3b780090d7e1a840c08667002f00bc3d489e509ba141c1ab80c28023000c00d852913b9003608581270c1e117a003c0111b86007c6c2800710c200a461d8bef04ee0a1c00180091ac6008c01a8c7b1706354407e86d700de056c1a486ab0eea35cc6ba86590892121c447856d01360b4c0068c008023000c01489e5027a0d5c0468507001200441fb861f04ae27743f38025006d00362fd808e800f007c6c2800d10e62fbc21b8dd313be370c00480031ac600a461d85d70812255c0158d050d22278c68c801d0c2a008c01a89dd170631ec3ca8d51189e1c8c00b86090c222db421d830b003205142f48006802f1a443318009002e117c146816902390036001825913be198c3b7800913c625940188b83006a3544627801f0012008c63d89e30c2a25940148c3b17de09dc14389df0cc6000c6b180fd0d021b5c0ad80330102126c24f877b1142003419786a709860b4c243803d01be30046828169023a09b43a2839d037100c64f28d530a0e0d5c13c803113c625940148c3b17de09dc14386630f52137406181dd0a4631ec3ba815b06961b5a018c0310222042c308868f0fba06042d1872f007e0dcc0b48487032d00c600f80290a0e278c61d8bef04ee0a1c331876f00121d1401c802918762fbc13b82870cc604843458565028a00c402e852318f60fb43ba89dd17062db40ad8723021100e610887b9044a277400d8c7b0ae61ad431282af02c213e42af80c30a461dd40ad86d7170603f201ac9e30c2a00240118965000600a412c89df0cc61dbc283808d06ae04f401a81110216087c308868f0fba184c0c085a30e5e27741dd81df007e0dcc0b485290c46030c278819708a2083404f84dd06fa117438e40358046278c30a876f0e8a00d43458201059d00d600f87190d6a2772019cc7b1a32278c4ef8d63003e) (ReplayFast.packedGroup 3 0x141924029800a0132013c0050099009600280d280470014066401f800a02fa00ec0050179006e002875a803300140504017800a24ca00ac005067d004e002855880230014041400d800a0cea004c00500ad001e43c800593ba00240038005001a00444f18045087201e44f04011801a002400389e50a0e0d5c4ef8013000a0044004401393b6031c064812f13c50036004820b001a1a4400e4011817218bc008400d801a00140048007017214a404280150419003603d89e2800b00144f1800d0d6a2794004820b0d22277c00389650201003600b89e300260024105800707b60024006802913ca016c283808d07ee))) (q (ReplayFast.packedGroup 2 0xc00289e507ee00f4031400793ba00240028015000e00444ef801900e1001e00180bb13ca0fdc046800f049a05c401e873d01620224020400593c200141008026800b001400d89e4800b00344ef4003800627840a5802880072774011800b005a000c00f800513ca001c00940238006276c01189e2800b) (q (ReplayFast.packedGroup 1 0x843cc400d800e277c01284830025002e00b89de8013002400b89de8013000c4f283f7000a023405d8007049a277c012800908c20a9400e80128013) (ReplayFast.packedGroup 0 0x4ee80030012001c0028001049a002c4f2808d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a408000000000080004000000000000010008060000060200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a408000000000080004000000000000010008060000060200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a408000000000080004000000000000010008060000060200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 77, 78, 87, 100, 158, 175, 219, 226, 229, 231, 235, 250] 0x40008a408000000000080004000000000000010008060000060200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
