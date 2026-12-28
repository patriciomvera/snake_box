import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be3646b857)) (.fork (leaf 0xc217c2d857) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1aa2d44e895) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021c437851) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdc5b1360)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ce1bc33863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xbf57723a)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x79072)) (.fork (leaf 0x102a03) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf55e3258)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10e1dd)) (.fork (leaf 0xe619c31843) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728e3)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23dc738b7)) (.fork (leaf 0xf21d432855) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x109151) (leaf 0xe6dc638a)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xe21b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xce595242)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 4 3 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021842e821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12789e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xe21a432829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc6d8623e)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xba1340e80d)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfcdf23e2)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d639c728e3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb6565234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0xee1cc2b837) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd5da4246)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xee1cc1b833)) (.fork (leaf 0x14224447889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x108e0a264)) (leaf 0x3a43c86d0d61a834c61052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩,(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe17c2b84f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c440871)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1e61dc39863) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdf5b736c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da39452865)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f23c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x12620c09803)) (.fork (leaf 0x2022043f861) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12e8ac)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ca1b432863) (leaf 0x138840))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb255d2b8)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ea1d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21b42682d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd1d9c336)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x19e2bc4780f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x105603262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b23544c859)) (.fork (leaf 0xe61ac32863) (leaf 0x13683c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf21d439835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe45c124e)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c72869)) (.fork (leaf 0x1d61bc35863) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xca58d240)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x13623445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xffdf825e)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce1a433863) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba56d236)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x85)) (.fork (leaf 0x1021e434859) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf15db256)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd95ab248)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde19c27847)) (.fork (leaf 0x16a2644a893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10ae0e41a)) (leaf 0x1ea3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe17c2d857) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x20238440861)) (.fork (leaf 0x16e27c4c897) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e638c59873)) (.fork (leaf 0xf61d439863) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdd5b3364)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239462865)) (.fork (leaf 0x1ce19c31827) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x109147) (leaf 0xc157b2f4)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1021fc3b86f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf7de825a)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1a432863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738e3)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfa1d432835) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc838e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfa1b43582d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x122894)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7a0d416825)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x103e00260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23646a859)) (.fork (leaf 0xd619c32863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1422744d895) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1d21e434865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc8589310)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde13c1780f)) (.fork (leaf 0x15226444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xfedf625e)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d6394718c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb8569236)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x106a0b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12b826)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x124898)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba15426845)) (.fork (leaf 0x1a224446889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x109e0c416)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b22844c889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61ec39833) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe05b9370)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee39c63867)) (.fork (leaf 0xd219c32829) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4d82302)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1322240c809)) (.fork (leaf 0x14622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ca1d436865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x112a23)) (.fork (leaf 0xfe1dc39857) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12a824)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1da1b43284d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x123896)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1622b41882d)) (.fork (leaf 0x10d18f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x106e06262)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe619431823) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee39c6b8c7)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xea1cc32855) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe5dc4250)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d61ec35863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121812)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2744888d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1308b0)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x125e44486))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbd5732e4)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0xfa1ec3585b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c8a8)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac678af)) (.fork (leaf 0x10616f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3646b857)) (.fork (leaf 0xc217c2b81f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2644b893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdcdb2362)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3a472865)) (.fork (leaf 0xce18c23827) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc05792f0)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d82a)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf21d42a835) (leaf 0x14c691520))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c738c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0xda1ac3284d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xcf597242)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1422741081d)) (.fork (leaf 0x10f18d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1035ff260)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021842c821) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762744d81b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144858))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21a432849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc758730c)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xda1341680d)) (.fork (leaf 0x15224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12f8ae)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11b806)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023f4768dd)) (.fork (leaf 0xee19c2b837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee5d53a8)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x10e1ed)) (.fork (leaf 0xde1ac3384f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd65a5348)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1722dc1c837)) (.fork (leaf 0x14224446889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10960b414)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 17 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec39863) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdfdb836e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21a433865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc3d802fe)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x18620c21803)) (.fork (leaf 0x2022043c871) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x10d1df)) (.fork (leaf 0x1ca19431845) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf21dc39837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xeadce252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd2d9e33a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x620bc1682b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x105e04406)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23746689d)) (.fork (leaf 0xd619431823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be35c678c7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1d439855) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x128820)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcb58f240)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1962ac45883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d639c718a3)) (.fork (leaf 0xde1a433847) (leaf 0x125643484))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbc5712e0)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x87)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf25dd256)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12581a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2744a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be35c63857)) (.fork (leaf 0xfe17c2d84f) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda1ac32863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61dc39863) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ce1bc33847) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11e88c)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf8dea25a)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xd219431825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb155b2b4)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xea1942a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1298a2)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21b43284d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd159b244)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x131832)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23646a899)) (.fork (leaf 0xce19431843) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf21d439865) (leaf 0x148689510))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe3dc024e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d21a432829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x120890)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba1540e815)) (.fork (leaf 0x1922a444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xff5f725e)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb956b236)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021e43b839) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf05d9256)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd85a9248)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1942a845)) (.fork (leaf 0x16625c49883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10a60d418)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10aa13) (leaf 0x13583a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x13e2744d893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba372)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21a433829) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11f88e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x19222424809)) (.fork (leaf 0x14624c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x202384688a1)) (.fork (leaf 0x1ca1d432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xee1cc33857) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1da1b42682d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x720dc1a833)) (.fork (leaf 0x11218f) (leaf 0x150870))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10760740c)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746689d)) (.fork (leaf 0xd619c31843) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ea1d439865) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe65c5388)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcd593242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xba16c0e81b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee1bc33863) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d80a)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf45e1258)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x114a27)) (.fork (leaf 0x1021c43786d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb215c2a853)) (.fork (leaf 0x1aa2744c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3646b897)) (.fork (leaf 0xc217c2d84f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1aa2744a815) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c437831) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xdcdb224a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xee19c31827) (leaf 0x128649276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbfd782ee)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1021f42e83d) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf5de4258)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe619c31823) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac728e3)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf21d432835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe75c7250)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x10e1e9)) (.fork (leaf 0xfa1b435865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213425845) (leaf 0xced96242)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x10e18d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x102dfe3fa)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021842c851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762744d88b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe25bd24e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21c434865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758723e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13a2340e80d)) (.fork (leaf 0x13224444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12f82e)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e639c728e3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb6d66234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee5d5254)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xe21bc2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd5da4346)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1722d41c835)) (.fork (leaf 0x1a224447889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10960b264)) (leaf 0x1111d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xbe15c2781f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e440879)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc31833) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdfdb824c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21a433865) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc357f2fc)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x14620c11803)) (.fork (leaf 0x2022043e879) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfadee25c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xca18c22825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf21dc39857) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xea5cd252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1b43284d) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd259d338)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xde19c17827)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x105e04262)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746a89d)) (.fork (leaf 0xd619431843) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1d439865) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe45c1380)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcad8e240)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15623c45883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xffdf83ee)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1bc34867) (leaf 0x125643274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbbd702de)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7)) (.fork (leaf 0x1021e434839) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3ac738af)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd9dac248)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2644a893) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee35c69857)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd219c32863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e634c59873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12681c)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11e80c)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1021fc3785f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf85e925a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be35c6789f)) (.fork (leaf 0xd219431845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb0d5a2b2)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d42a835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x129822)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3ac5586b)) (.fork (leaf 0xda1ac2682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd0d9a244)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x103e003fe)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b235464859)) (.fork (leaf 0xe619c32863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe35bf37c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1d21a432849) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120810)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x19226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfedf63ea)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb8d6a236)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1021e43b869) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12b8a6)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1e23bc758cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd7da8248)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xda19426845)) (.fork (leaf 0x1a228448889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10a60d264)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe17c2781f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e61cc31853) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe0dba24c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f80e)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x15222414809)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfbdf03de)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023846e8a1)) (.fork (leaf 0xea19422825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47b8e9)) (.fork (leaf 0xfe1dc39837) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1b42682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd45a1246)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x11018f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x107607262)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe61ac33863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1a233c668cb)) (leaf 0x17e2844f897))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xea1cc32835) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe65c5250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121892)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x4207c0e81b)) (.fork (leaf 0x19a2744888d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x101dfc260)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ce1a433847) (leaf 0x126645274))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbdd742e6)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5d03a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x149862))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10a16f) (leaf 0x142854))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2744c895) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c4b857)) (.fork (leaf 0xbe16c2b84f) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ae2644b893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdd5b324a)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ce19c31847) (leaf 0x12964b276))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xc0d7a2f2)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf75e725a)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c237c6789f)) (.fork (leaf 0x105163) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738e3)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1d432855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe7dc8250)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3ac5586b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x122814)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x14227c1081f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1035ff3fc)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23646a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17627c4d893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21a432829) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc7d8830e)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfe5f525e)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb7d68236)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeedd63aa)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1121ed)) (.fork (leaf 0xde1ac3382f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124818)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x20230440841)) (.fork (leaf 0x16224446889) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x109e0c264)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1422644b889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc29833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe05b924c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3bc73867)) (.fork (leaf 0xd219c32849) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc4581300)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x12222408809)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfb5ef3dc)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1141df)) (.fork (leaf 0x1ca1a432845) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11a804)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0xf21dc2b837) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xda1942682d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xda17426845) (leaf 0x123816)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xde1ac1782b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x106605262)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3546689d)) (.fork (leaf 0xe619431843) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de39c678c7)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1d439835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1288a0)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcbd9031e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13e25c0f817)) (.fork (leaf 0x19a2744688b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130830)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d639c71863)) (.fork (leaf 0xde1a433827) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbcd722e2)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x4f01e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12c828)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12589a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xba16c2684b)) (.fork (leaf 0x1aa2744a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xbe16c2781f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1cc32863)) (.fork (leaf 0x16e27c4b893) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdf5b724c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da39462865)) (.fork (leaf 0x1ce19c23827) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc2d7e23c)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x2022043f879) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf95eb25a)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ca1a432863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb1d5c2b6)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ea1d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe95cb252)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d638c5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd1d9c244)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1941a825)) (.fork (leaf 0x19e27c4780f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1318b2)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23646a859)) (.fork (leaf 0xce19431823) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xf21d439855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc9d8c240)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x11e23445883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xff5f73ec)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6394718a3)) (.fork (leaf 0xde1a433863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb9d6c236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5)) (.fork (leaf 0x1021e43a869) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf0dda256)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe15c27847)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ae0e264)) (leaf 0x1ea35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021842f851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba3544e895)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12781e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21a432849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc658523e)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfcdf225c)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ca1d432825) (leaf 0x139842))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10ea1b)) (.fork (leaf 0xee1cc33837) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xd55a3246)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xea1cc1a833)) (.fork (leaf 0x12223c46889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1328b4)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0xd619c31823) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227c4781f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23dc738d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x102151) (leaf 0xe6dc6250)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c54869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcdd94242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19a2744680d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e63ac718a3)) (.fork (leaf 0xde19c31847) (leaf 0x13b846))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11d88a)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x6a054)) (.fork (leaf 0xf61cc3585b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf4de2258)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021c437869) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24bc1b844f590f221ec15e44f392fa1e0447887b289df251c4c044eb903613aa1b2c36506ce0aea14dc29b0ff213ae40f82d089cb0aac15d44e38abe134e051820289a315840538202899f278c36e44a38fa21f5415e449d86c60d8415d44578f7225f214dc97f0fea0a6c3fc445586a20d3415d4357855a0c921aac35706aa0aea228ce251c690c7618e8c6a88970c746344427863a319a212c31d18c9108e18e8c6285ff0bfc5c1442185fe2e0220fc2ff16fd106e17f8b7c882b0bfc5bd4305860a2dd2209c30516e510461828b70881f0c145b7440d860a2db2184c30916ad101e1848b54880b0c245a9440386122d421fdc309169d0f360058b46878f0c5457843c5862a2bba1dfc31515d90e3e18a8aea871b0c1c567430d861a2afa1c5c30d15790c3e1878ab086330c3c557430395420c641818a9287130c64547438792e21a021c2c9750bad0db64b885c0850f25cc143405d92e60172195c94706531d8444d43278fb6102c1ed432587da0f72191c35d057501ee03d82ba81f703ec4bb432198fe320418fc76312f90c7662f800118c1066e0cd8978805725dc07b802b01f90c5e43e887f05790116173804505dd0c4647888a486172b1c56480958c0602544bf430996960b6c5a6430596d22dac0a4c689029225e2180cb59139a2d6a17fcb7705c62de217ec62512f5094659b8b35138a2c2a073cb1f01ce2c82005c00b16622c7c59082fb00160c4c18a8b3104a22b845788b0300160c541838b3104a22ccc58b8b1916162bfc577831d15bd0bee57a89c315ed09465908b1f15ae26dc56c400b863e094418a8af306262b941888ad5061a2b1417f82fd06020c1418482fb001638cc7188a548017002c53142fb85f629c2184c30914f50c161828a8886030c0454c42fd85fa2aa217fc30b156d094618a8313060e0c341878b0716122bd457b8af115c22b8c56b8ad915a22afc558831706060bfc5488a93151a2a041288a7e862f2a8454d8a9d01d20c5a18fc31506260c1c58d8b1d16160c6c5818af115c60c765678ac7135e2b2218dcb0b15ea26fc57b4319863229f41698a7e86330bfc54043178c8e25da18acae705be2ba2189c30706222b4a183c313062a0c1c18182ff15462a9454e8a9115262a34540824f14fd0c561878ab286270c34560431186220c3c1858ab486230c34561430f9556000c556430d95720b5455d430b85fa0c1c55342fd86020bf454b4301860a0c04543430586120c1453c430986120c2c7188e2f14a50c2e0058a6086130bec537430785fa0c0c54a42fd86020bf45424301860a0c0453b4305860a0c1c7178e2d14a10c1e0058a5e860b0bec536430385fa0bfc54142fd86020bf453a430186020c0c7168e2b149d0c0e0058a5c86030bec53542ff85fa29cc17f83011c52389c52543018016296217fc2fb14cd0bf617e82ff1c5638a452642ff8016296a17eca6905f725cc532400b92de295a004c009142e002a17cc009142a002a17bc0091426002a17ac0091422002a179c0091412002a003c00913ce002a002c005133a001a171c0051336001a16fc0051332001a001c005132e001a000c001132a000a16dc0011326000a16ac0011322000a169c001131e000a168c97512e22622167c97312de261a15ec97112ea261215dc96f12e6260a15cc96b00150ade4b2800a856b258c00542a79202002a152c8ff00150a8e42d800a85432164005429d8ede001a14dc76d000d0a663b58006852f1da400342958e86000a149c73f00050a4639e8002851f1cec001428d8e72000a145c693000d0a1634880068507185c003427d8bda000a13dc5eb000d09de2f4800684eb179400342718bc6001a12cc5e1000d095e2ef800684ab16d400142538b66000a128c5b10005093e2d780028467001c2d68004845f001c2d580048457001c2d48004844f001c2d38004844b001c2d28004843b001c2d180048403000c2d0800083ff000c2cf800083fb000c2ce800083f7000c2cd800083f3000c2cc800083e7000c2cb8000834f00242ca800a832f00242c9800a831f00242c8800a831700242c7800a82bb162c004415b8b0e00220acc5730011055e2b8800882ab15bc00441538a0600220a8c5010011053e27f8008829b13f4004414b88460022090c41f0011047e14e8004823b0a6c002411b8532001208bc2970009045614a800482170a4c002410985220012072c28f0009037e146800481b70a2c00240d584ae000205fc255000102f612980008177094400440b9849e002205bc15d000902d60ad80048167056400240b182ae0012057c153000902b60a880048137053c00240898296001203ec121000101ee08f800080f304740004077817e0012039c0bd000901c605d800480df02e4002406d816e0012035c0b5000901a6059800480cf02c40024065815e0012031c0ad0009016e03e800080b301ec000405580f20002029c077000101460398004809b01c4002404980de0012022c06d000900c60358004805f01a4002402d80ce0012015c065000900a60318004804f00c4000402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cdc5a0866916422c94587830f15ea0bf457b40c590120efc5908b1f05f60efc58f8809018a0c3c5888af9071e1ebc185838b06321fd41c48a8b13462a3217dcb0b161e0bec18740c595ea031457b482992f628b43864827872e14041d1839f036e06e44c548259302252436887429047033406582ba90431c4c3008630903b25e409d81a90349206e4bb8247009e03da35ecbb70d7a2ee240cc3430a020dea409c435057503f607e8976901b209c416898c8feb1fd454f43bf877e2ca229ec53d1bf1202e29e8df690130efc595430b86162b2a3d7c7af15b5014601f805105d1130610a8213059e09a426082ee900f02a4402c2470405200e4be88eb11a60a9c22b48019ba623d46ea47ff826202dc0f847a985aa0d443d446fd980e1bf460447fd9a4a2084693473180560b3a396c2e702160ba2355cc45049a310a352cc15182e301c6048bfb13ca2fca350ccd30f8e335234dc8291319173e17789a105d5015e02b85cf12ed18e64bf85010c5325fc1a183ed06f1068e0d189788b4f249448f898c8aeb0d0c1f043cd87c227dc1ed43c584da1534231438d903a20644c6431b84d2125c233431584da14e4231431392261f4c4bf43098422082a183c69b0d420af2126c97b060e09343968978860f1cc44bb43058b4e2602180c6af0d620af217fc6ab0d4a0af203ec07d01aa0aea080c97701f626d408040e787460e7c4c540e385ee26e41be857480170c043fe82ff060a0c345b38309078a0e34005830706260c545a38b3516922bd418d80e315ee2cdc3148ac881c72b3c57180e715ee2bd459b8b3515ae2b64071863912ed039e5788adf15de2c1458b80e716590e361c68aff079a094458943c5879a09441e28b17165e002c5a447fd8d662e3a180cba1173e1ff41808b908ffb0c345b184130842101e3598b8c861b101c3fe83bf165e0c341e28b188ffb2d141df8b29163e2c845a18b37138e2cd21dfc30d162a2c4c18d830f86062bea186c303071a2c02181c3bf0ffa1ffc186830f0fea0c0a3ffc30b15991ff63d78adc8feb25f43fa89771536173c54e47f59536015c54e400798a2001c62947f3991a001464747db99360ac464e47bf8f7e25dc6b084191abd1efe6af85ab1ac1153e6e484dd1b9514f62a78df50a7a37ca2a7c54f13011eee70a82f91c2d0f1e70e80091c3d0f161c68b05078e1ebc1898ae0871b0f143dd830b07191eee3d78ade8d672e14359897a8f7304f40d481a28f6325e40d6804b033d1ebe56b80ab15b11eb659a8b370cea19bc16847ab999a338c6638cbc8f53022c03f47a792fe0d1413083788f470b443d0c2df059d1e66219826508d91e5e00082a904c6096a3cac8bd11491e063ec85f70bdd1dee31d86308edf052405586f104051db64bf876d147a1fea3b6c7f312fd1dae19d8331059d1da601f833b05d11d9e04d876581420b3a3b1cd251a4e175c417897e856f1c7415b85728e8726044868a3d12290c8e1ac83228e830b54031808300fd018e031806703d91cfe03b806f03d9149629289808e7b26044a3887112191cee1c880e5072d1ce6434886b05790a0e4bb865705061cde33182d0898308441098217059e0cb4260898a8e6b071c0e482ba8e470bbc022846b08c604743914733924e218c48b472381620b3a38dc3f507ee18ca38ac1650dff04b40d4817a8983130419782ee8ddb072403f45d18efa1dfc15e40578ba2015c4bc46e9898e10cc23146e5892e1264167428392ee195c14186528dc71fd44bf46db8a7210c429546d38426082a04dc2030412026c339c215059d19c63388673131919b645788ab115222b4168866b0cda263234acdad116236ba349c82b10620b42348c0030386054403a468983da26ac0f8456f825e15ba340c499025e119a33cc499025e11a22d0c3470b4117462e8897c8b3315842cc46778cee19e44c6467f8bee18b233dcdfb0ace37f22a7cdf31bea153c496897e8cb725ec39386d10e19195634a897a8c9715341b8464793a20682312c8b3116e263230cc5871219185e43a88730579180e5de8bd28bdb301c10c8c088bd7199433385a88bd3287432e40ff81fe25da2f3c7fd12fd17963af82bc8bc725e40d289d3033d178644f8a371145177e6ee82f51bbd175e69283a71a4d17566d68daf117a22fc16845d3868e148a2e6c3470a49170e67b8d0c8b8335b41798d6e8b5f37fc2d745b98a76148a2dac35b07b516ce4ff85268b631d7414688a08b2f165c70445af8b2e381a2cdc59b12fd16b645588a9131916ae428897c8b53250c49e898c8b4f14a44ef851e8b4b250c397896c8b4718742f745a18a72148a2cfc53f0b3b072c292459b86ea27b41bb449b9b5a126c6d7454f9be6153c6fa4599839614aa2cbce0305ee38122caca0507c516462c889768b1f25dc2e5858e8b271b6436b82bc8b0f1f7c2c345918ca6288c32a458f92ee1cac30f86528b171b5436982bc8b1321c419545878fba0af20d2c1a512f1160e3e187c5131915ce3168a230c5515c63ad87b28adf119c4f684688ab726040e5855a8adb25f43da8a3b0f6515ae1a183e285370a6c4bf455b8a76149a2aac2f70ae914d619589808a5f148c4c0451788c611ac0588497059d13964bc814709ce066a159c2b309c9140e09d820c8a030e941d082ce833f067c4bc44ff8f6e28dc3dd44fd9256) (ReplayFast.packedGroup 6 0x222448a8c13112e0c74612838f0fb624c45ff84111966227c4ad8c150846337c45585c3185233cc6838403083232d46658ce119ea34244b38d1f12da34cc4b78d4712e610944c38d870b2e36542098da5078e36d42d788c911e523966c68d9e883f36046aa841e918734ac69f48b9881e346a45bcd011a3522ce6808d149157336467748a9800e330a44fccad1985108e6568cc88823108c20847db88461f6a44bcc0d184122566068c2691271b2c5fb488997c62fda429cbe317f91ace3598bd287f70fec5d74841972a2eba3fac3fb17511f8e5ca8ba88f7f1efc3f188b91b051efe3df8d8e8fc71f8c20f88b71aad1f8e3dd88b31a811eee3d788ab1a591ebe20788a91a2d103e207889f1a05103e1c5889719e10e2e190889519b50c8600388931989001e190838b081e001c63a4321864232ba1c5c7950716222461c47958ec61fd461147638dda1eec60746ed8d961ebc5fc46cb8d961e545f246cb8d661d8c5ea46b3882a1acc5df441587f610545d543fb881a0fec5cb468f8626214a198c33b0f921f3c19887a28b471f7c2fa82d50d9618442d1468391fa1a3a2efc9590fc5176e4ac86828b0325842ed456992be230a2a7c95f11c910764af8840868310741a04289883a0a22030c41d00c1111e2b48446867f160419f43038606240218cc303164a0c643768b3c881b0c0c20685df164d14f62a7853c91c3238429e48f58a9e23d24c3c8e111e926166d58dba930736a46dd49759b5636e24b9cda91b7125c66c48d9a92df36246cc496d9a96109a4b5cd231a7125a66908d3892cf348c69b49659a4234da4b1ccf71a1d257667c8d0c92b7333c672493799a2339a498c41b19710c76616831c925f30bc18e492d980a306248acc031831244e6028c1a92232f6c5f7490d97ba2fc2005c00b1795240e0058bc892032c94206430392020c0c57e490195f22c421e3ce0d078d108670583c68827383470844079c163842062c0c517650e260628bb0801703140058bb4861b0e245cc40c59202101c2108413018a0c345b2490187122e7247fc38917350f1e70783c68b2f38042cb453d9be214f247acdef0a79202e6f6880a91e737ac405454f9b8e153a470cdc50a9d16ae6e185aa919337042d5444b9b7e112a3dfc8b91afd109e6ae8426884b356c21245c19ab217043df8d668b8317046ba48b9916e22e46a987bf1ac522e62e08d70916f34f4459cd291157344c454ccff113f33b444bccd7112b3304449c3211955106e63e841a883331ec20c441198f210423f9cc7708211f6e639840e8643001c3ed87f318e20c8464147f38fe632423edc7db193d0c76620831c880730fc201438f987a0e3a355cc3b071d108e61b838a800f22242118007186a1aac6234007800e3152444cc1f0feb302c3ddcbf50f5f2f843cacbd10ec72eec359cba7082b0fec5c9440d96760c621fdc6ed0d6610542068b5d16720fea359c6b3170d1bb659185df95f22c32185ca8d06151146545830a878f11441e387bb1c350f1e1e38e2288a311442ef87bb1c31177e1e38e208a9f177c6ed854f1ba1177e2ef8de48b5716ac6ec854f1b9d16ae2ef8de28897112c6eb854f1b99112e2ef8de0884f109c3df8d6a884f17046bc4425884a1efc6b444258b8235da20fc41f0f7e359220fc5c11ae5106e20d841f0642322a20fc7f31931106e3ed8ca68833106420d83211911106e3f98c9688331f6c6524411882210641908c8688331fcc64a44118fb6328a207c40f08220c8464244118fe6324a207c7db19410c7618e840f0d56313a207c00718b9100e22584030d563132201c00718b50e3e213838f0d56312a1c7c00718b10e2e212838b0d5631221c5c00718ad0e261c4841f018a2d8420843898d662e2a18cc3190836103c2018b5e86331acc5c4430b871e1ebc185838b06320e243fa43138b5610644bb42db8a7615442a6831282db0b5405186ec82470b6c0b6814102451a6e6928d270ec61a6a2f9c7570f2917be16a85f30bdd221e1af840b07990be617c89668f030b543c0461d85aa18743c045a18b42260203fc2d5014e01fa399c2d50dd915be24c856e8da71ccc4c0467182761b4a336c8a9115619c43364009801225b233fc6210cfd169616a85a2862300242d2428184fe0a04188897c90ff0e5c4f9839890f70e6c4da839490eb18bc50f86348217042c08e846682bf0b8c24c813d035204bc0af452782ee27240bc45239302149c502852281830b7c060486b8a4e260228fc51f130114a6294898086e30dc44bf474580021d1242fc2f512051dc617b895c800b00143b847b38f6625f22c2c2f90b091c36386897a8c370b7c30d47fb8ff625fa3fbc7f712fd1a2e0a489750d15096e000825a8ff31fe44bf42f385e6217a27fc4ff12f91ef63de897c8f6b1ed44be47b78f6e25f242ec2db02450dbe1b7897e86e70dcc4bf437586ea25fa1bcc37912fd0dde1bb897e90b70b5403f403385a600ca0d0c1a112f10a7e002829e90b30b8c0af450585ea14120cec19d12f101d6001807490a30be44b3484792222602417c915130120b6004896c901324344c0465d922e260232cc9131301195e487898081f303e44bb40f781ee25da290c5211301194e32c89768b1b0b542f744058cba25da1dfc65312ed0c3e32b897685f700242c640c5880a031459f8251166a))) (q (q (ReplayFast.packedGroup 6 0x118204cc53b01310dbe4bf809306de15344fe8370952f0b8c1684a798ad627e42ba47f7906a20f44c645e792fe179c3fb4801900229e237dc801152e2a646718cf519ba1bea186c451174a25e45c881b1061a2eb45e04a5590022952470c80111c125b654b896c883f2a6454b841e8897200422547bf88a22a6454b830b14be1efc6d145c1952e170247fc45111fd1f6e52f87da800f114452f830b000e33223f9ca5f0fe51d8e228830b0ec6309a20cca5f083124c652f8930871311441c44ad188a20c321fdc30b08a20fea062c4510189103e1858a5f08a2103c68a432188a2297c185832091530c2c2288a5f1151224e228830b11251bb6228830b0dd91ebe1858a5f08a21eba1c5c30b08a2297c1c58cee8feb0c2c22887f48f2b11441858794959f0c2c228876318411ace228830b0d651056228830b08291036228830b08190946228830b04a10e3e54c8a5f10022a5c1c746cb88a20c2c3658bfc9223002c488490d8016243245cc45114be0c2c45c49879002261a29ec8010a7923d640088f48b5720042d548c9900223224b8ca9912e125be54c896e884b2a5c2124427952e35342134acd95323612565ca991b0d2b26310862305792b1e41e8850958b18843118316828b051442e4ac385760c8c560c27f07212afe0ba803102f52af64bf826d07da0d0c1b84abb859e1b941348464957317b460a470391aa23644c647018e061c041684ab785a227bc3ab88a0956b20e44284a538eba294a559c7d70fb20af2423c949124e211a558c3ab022a0b3a4ebc19d13ae0692557c0410472265a556c97f068614042cd43b399a60cc466a43ab87560ecc4c54aab85520abc15d436f92fe024c2a6836e95532604368894b101115d61f885748b3b26042b0859c954f25fc1f8859a954b2cdc3348b34860725fc67e85d706052a8e2b281470409183e055860f0ace0822514c97b1452196a550c147034515ae1f8856a953f20046d38747130a23d44648a9d8b2e23cc2d78a94953723c444d875d0601240e46d88d280171144481800b03622e8a005c38900152a666bd88771af911465ac813516b50c2e228804306152a5e6a883ff1a9d2a5670983c695271af45c84037806e131c548c13302e9241e4838905113526be0d489ae951f023c50482ce951b2524438891889e313c427388d2951709e4544c3a110f529fe53f88a2950f194c12c83be943f1994333898c8bcf287c2f34a85812a18042cd428392ee0b442e3828285ff0bfc4bc4a8392ee19843048652808f00d402380329477135c099899708c600ec51d48f989ce12fa2d2c60f0b49229e3b088a685f3237c17c483b92fa23e42e587b287ff0ffc41d897e950300ec019462b84f609dc3154a7f852e226a53ec5530a5a14aa4a2c0b5059d1bee6798d0b1a3a1bea423c863108d02662af852a810302640404009928a002253dc0ab040529e66d3898514aa1d1e6da8db7093636746d045418e8e1d1219dc33b05c90c662a085548607341468c8d2e84a30c0c128831894ef32c4663408f92fe023c1d2859a83632edc0d88bb894eb34941db8d2694e70b3c4ca803d1421295e52b897c94e336446d04a6f92ee29b605480f694d7101c2104a6997be2f9a533c53b0a551a4e69286931a4d23de0998468801323dc0044a538e921d1251ac97d0f6e28d422b4495892a294a52dcc070e02302237dc96b082225b46a3896f084a296a37ac6f50df529963ae88a08a0b06e42824a6385a213ac3aa88168df71bec4c64a619a3a34ca040c08110b5297e636826f18dd29760a7898a94b725cc6c38a5514b336546d28db494af1d8447887bc94ab261c464859711e6101c2d7842094a7124c4c54a518df20b42527cbe717f529362fc858c949717d42c64a4792ee19843058652948714fc2904a3d8c22163251dc263057528de4038a2f1467052444d4a2f8aca051c4034a2d8f9a1f2c4c640c7818e032415d48eb91d623544694a23899601041734a21840e27441044a1791ee20b250ac8eb1427235c4694a1182ee272c0be4a0992fe09ac1d083788b3f26042b0859e8ef717dc3bd85a4940f132c0998a0702d605d2503c4cb0266098c34e8174940308f438649ff842604ec4e6469d82d20aea34cc69d0d320af2217c42f085a0aea4fdc2bb0e6a27d20a1c12702862172043c35d018e021a4fac12702c221724f9c2150142081a4f8c279132906de2b08567101106ce0d981b70a0127be45688af05a127b6126870c93cf06b44f1c03f0a4d277e4d88376939b082c4dc820c8c8f25e4323819e902710cc40949c7848609244c549c592fe26744ca808f0b35270e09984d704da0f145058460937f02ac3088394937b098412d49b7806e03240b18032936b09fc12d49af825e05ea2cfc59f130126ae4c085610a3e26a60ea81d30575268e01d89909343099412d470f8e421c3c386499d835206b4280499b84c60aec094843903a626660a0885c8883110c22082ba932f135c099817313aa05d24cac1a9035a0b3a4c9c09306e1264613684d705cd1cce21c853b0b31021e05380870e65088609d8221040d263e11e865a931300fc0d6817892c308e4093817492bf260449388670cad189e313858c857f0afc16082ba90df21b443782bc92b321b4480c75b0e8923f614a8291113510466998d350bae346467d8d04871f) (ReplayFast.packedGroup 6 0x27e41f0436f87fa0dba5ccc995172f04bc0bc4b9581860f8a5c9cb3f14692e3e2b08806824704ac0914af795ea25dc58f8aa508290836339820c881b103457acaf505fa2bda5afcbe917f62d7a2e6c5610b992e364eb8cca96372d0458d48f7898e23da5c5c0c307c11de63bb877905792e2615d80a707212e1e218857f06b6299a5c2ca0f0a492e0e36286c7057910362068251154a2c8251cc8a11472228a1b7c97f04da0dba583c2690636273c2354a978c6618c450c8043047a05d24f2c3e913c920ae1d8882b152d0a7e5838501053e0b3a5c0c97b0e2620a214fc6e5053d2dfe669876b19a92df667087ab19a633543e78cb10f920ba45bdc6ab182230925bcccd316ef22f466a4b758b8236424fec39113fa0e4a5b9c3030b812a2e2808a8b072e027c1674b7188461e9a5b7c12908c501be1b8806f06f11aae52986aa8fb7294c3ed440394a6100a497ca53125d0c76529831c8643294c19048a994a622a21c5ca5307150e3e529838e9417153409984611416118a5b6c539085611aa5b5c40901cd246e48d8a1e86ef25fc167850104ce0dda5b4c56501420e5254bca97059d096e139825a96cf21c447888d296cb0e5c1ca8313063e1ef252acd9d0836369440089851b2229546c586951b6900ce066804f0065296624e852e8923051c2484069873601a41c8495d996233343d5893719ea257468489651a3a2cec69989731682296452a4b63826212642344a959a0a347c4b58b3b12e6261c2cb8a950b5e23cc4648db51b4a2c4c5a08d3308222d863fe8d1094d3305435286fd14d11f3e66987cf19a92d7e2f68c108a6f14dc2c24a419136290444e4b5d88f236725adcdb11b661a546c588e496a736b46d788bf16a52b9e4938ae6951b07c40f6823d012a18b2058c0b108d50efe30883be8c0f085c108898a8bdf181c2f746c38d862a325acc35f10112d5e054840b0721294e619823d1861031652980c513b62eb2062c0c51789276e5db8bb9174a276c5d14b5599d60d7c6744b539b5a1b046d74b5191e225f205cc1eb017207b2283c61f12ed10fe2a88507105d05160e3843f02892d3e353897a969b27740f44b4b835e06ac4c5458d8bee1632515ca2b11a500ae4bb840b00552d261f6826d00892cae5c8884117822f0c0d88ba30fc5255e4ab855d11352b56393861f0ca52b2e6978d310ffa3444459430783f60c1a4f2c3f3131506e65598992836b06d40dc8500936315444b8492d92fe0ddc4d88378922724b44898c0718122ffc4f28bf2946315444938b1692e3260432b8a310cb925be4bb832308161cec398403188ce05ec0ba80310dc925b64b68970884f109c4b847f3884e25ba355c6ab0fe50e261c48bc494a703145e34971959625c220dcacb1b2d106620c8a5f083632ea526c419196d275e20c8cb4884b3524212499383fe2caa0fec1fd149916c6100887d0ba209bc3a2428d851a1d742d88a2711491d6e0ff875a92b325fc2a689928ee71dcc5294847908e2602387c70f12f5243e3ee89588bf31b1c2fc8626828705840a1443d9302249c431890e85570aac21e8ad4917b1f243b587cf152d1b0625688bc8c0b275c4bc45f18d8217c4302858c80132124004442d885a0d6413f8796908323fc4204b47928e19725a2c6c90cad2d0e49389809683351c2124b3f8ba225f259ec87710e2148241dc4db0b091d6e0fd87d10ebe2caa17fc97912fa0bfc41d432b90e223c419542ff8eb60bfa4d3c43708720aea07fc97701fa269c07f4b3b92da25ba59ccca919612cce19a833913152cc620a86b30c0606c45d14acd9a5e17065668d430b812cbe00f80170ce60274510410d821a19a44bb4a198c62286431946cd8d9e1b3415e4b2d966e2cd40868aa512ed24d6393897690a324d4428433999a60ce466a4b2b8e721d343a2433599aa0cd466948c39186107a594c6951b42280e6c58d9090d726042908a0310d52c9e4bd871f0e221c32592c77509b2234a279c97d0ec213ca0bec17d134a05ea525c6c10c26292a194c8f1065129362518a4c9647046c167406d83d601b40f84b1d97f6304258dc8c914b32b2c52c47b98f7225e258cc03d035a05fa339c2130ce52c5e4c0855f0396148a36dc3470ac21b6a4f4c86313de228a380c9470da50ba660387011811070e17589e905d107060e081c313152bce052885a917b12ac16788bd15e501463968051059d2c566998db51a8e36942128b1395963652588c16915f12c3e4f48374935b25fc13589ac937703dc4dd80f8961b1b444a589189613251c45249ad92fe0de44d68372960f09ac1674b0581520e5a581c7130c0218b257cc4cb15f12c06364892b12312bfe368894912312bf641889ef15f7000c1d882ce95f301040ba4af380060b42578c26d0e452bbe3af874495db24a448c49b3841626cc1034aeb92f206844d381a295d308e40f54ae790c6251c48c49df90c6277a024c049005e05e2572c0a901f12b8e097849908d92b86048837495bf03ec03280f6820b0414015873b059d277e4a3858712311e9e65e897d19ba337c3508ca9113d07164a48808820b25dc082809f01f906fe5db8bb9037e07141674345868a09844ef87a68e6f198439b4add84da13f256dc26d098a0b9a56cc26705dd2b5e2e5830e95ab0d1413f89bc95a7047c167405780ae25f254cc49704d2)) (q (ReplayFast.packedGroup 6 0x1ebc68887fd118530de4ff8766986b02741674a2d927a19723a9ccd3145a33522a0c7530a8130ce10b821113ca0112618c7570f921ed2309c6cf0c252fc65138bf0909b2e8c426897884eb09d43184c2f832a03da04dc73b0135062601d8a81031205e2616c5d11201184e309858c909b1fd442643df87fe0f7a480c74d10d22402613c74d1201308e2d58a9c85ff0bfc4be4c218bee18443134c1b945a160c38dc2ef0e360baa258c53d101612c2606ca75059e0ec669283b11a4d2fd60e7885c95cf1f4c573484d8c062a4c20f482d909a20b25f8c227045e2eea141ca8305052bee6928d2714ea2bec3494bdb8bee16925ecc74d0eba1d1250ec5670ac21b4a0dcc6d70db217442c9875d03710a5e14b8a54828b049c0a2490f8e9a243a059c23d0e2e02ca202c22f04561cdc2028a1d15052f4e4be85d104f60964180875d08ad2eee4f788a50bc21d5c34282d085ff174417f485d824e21725adc35b06092d564a9832896631a142f04a4393020d3c5214a6d881629b209fc13f10b12bd6099870a86af0d0c1ab4a1990ea010c31942ff92fa212c17f463394362fd431845bf943218cc2df81748e37010c38d48a9915222aa54ac8b51176263252fcc0d057902e605c897a94ab25f422b8a1d0f79294e3e482d092bb0eac1cb491591860c2c2adc5d719f514b618f88a1144e0a02258c5970b5e29aa1c5c911122a0c74498840d11fe03145d38beb17fe3054614840313ae32f4665893712c62f4c44488970fb61e9c5eb8d0b1a3a25ac2088b41084e0e2c6838d191a5e17044b9841b096112d66ce8da116b512c66d28d911b6a368447a8db10b2e16ac53584af91e616ba193c32713ca0bba193c15113ca262c09083e482ff14b4299898a817312bc258855b02661c2c25a80b905fa12cc30f8977064e2b140bf85b50cad1c2e2a8892708c505fe38580b98172156c364813302fe1f643eb83008173156c05c87d90fae0c0233dcb550cf625723ddc67b1529114633d8a54883f2eec57a8b3086172d5457a8bbb14a6107c52f830b08a21eec69f48018cf6200254fc67b153d1bee5aa867b0df51efe5aa8bbb15ea294c3df48ab96aa22aa003cbbb15ea294c003476395ea2eec3b1496396aa258a2e1cb550b850fee57a83fa881f2d5457a8bbb14a6103a190caf517760c82454caf5177622a2449caf51776224a376caf517761bb23d7cb5517762bd452987ae87172bd45aa8bbb07151fd657a87f48f2b2bd45dd8794959f2bd45dd8ace8d672bd45dd86b2882b2bd420a425195ea09421c7c67b16aa0e3a301cbbb0c051b2e5dd8af50d9524465dd891080172eec0058bdb17e122e65aa8bbb15ea294c45c45978cf6165a2d7c67b0b5d2f5e5aa8cf2974f2eec5ec44c197762f5a25bcb5519e907ae4f2898b08020f9205cc0b909be1a9c4bc40b983d61c1405c41eb8ab604cc25784b1096621c40ac810a8063119c61180308173156c099817f03d602e4353897883d71b64438897d0ee60c020bfc4b1095e12cc438810b02b3154429d86568217118c21e835b0b3101161778045023a19ca05cc10b012a073425a8133096212bc25b84b309d2266405c85490a861a7c60f89e513160b9c200803b06460f9205cc4e9096212bc25a84b708da07b40f580b90d3e056411d89e513121302085c1cd0ab61b4425a8133096212bc25b84b3174e042c25a84af039a156c3688b87026612c425b84b310ce249c34f865d0ace05fc5d384e91332262460f8c2108da04743398a2103e2018c11d82cf094e306a0bfc6a712f1042e231810b184e15445c3887109d2266432e8c210ace08d40d5824302fe27fc01f8766984f1a9c4bc4c2388ee27ca610c5490a86306a60fc235035605ea60dc98b13ca1004173803b06460f92528cc1914a20bba60cc8370b7e18b25d3c2ef07fe288c5d382ea982f04cc29d846c97ef1c4c4108bf710e9304e31e86410f65303e2f48652981b185c343889a8ff725f442585c90f65156e4c084b1096615842ad42998c5613ac16882990ff5302e4a9886113c31d844524529930214a44f08520980b18b417e83da9807187c39b863697fb0f744e0c9c107c929461ff8ba68def1bdc5284bf9813a03e25fbc04317eb0ffc1734bef85fa1c32019c03312ed2f9601d803297c704cc29d84628b6b102c2da4a5d92ee187c4258a47050505562338a5d08c605542334a2387ea288a5f0cbbb16aa2bd465e838a953b19ec47a8a9c97bb2eec57a8bdf0dda17b444a40b3825a05f405981f097ab0ea41674bd397762bd43fa81b10c052f4644a86aa979f21c44124bcd930224a45a24bcb82522f2626b8174978f047c05b82ce809b01cc0268b22978b051c4e641398272049442e4bbf89ae0b92486cbbb17b22432352cc010d492ef6126870c836b2604438882e836706cc0da80e6943718c450d86348d5b1ab40b38978933304a44cc4bbb979a07345e74ab997e62ffc55c4bb593020d6c2b08b8593022e1428f49cf88d6273c2334bb3822603e25bacd2f16e92e1e2b08b86976309b44d3802305cd2ebe20589768d3b2c4c6d245a1930215842d0416b82d61a725d5c8970fb52ea6136853908d52e9e021862c974302b405b89cc973f09b417749b99166230a1ccc39913720e6a5cec501068e0dea58ecbdf0bda2f9c58e4b9b886214ec47b49f987c6) (ReplayFast.packedGroup 6 0x62467d868d0a9d19ee20588230799062609984d7131215840e5853b07da0624053808b1442084c5ce418987da135c0c443d5995232c466689370f5612dc4b18d091a2234744b58b3b0846367444f83d519be36bc5eb88bf095a34142088afb1a322d046978c908313269c5558bb10311153e6548b9115a203144868ba71616103459584c117da244c55c892f12622fcc0d88af70c062d7c615840313ae32f466589370b8617b46888dbd09f21aac65887ab198e12dc6848d1d12d62cec4b98c1d0d4e2e9463888970fb61e9c5eb8d05082234645a08b131b4a36d4464853d0b2e29ac2d7880b089636c46d08d910b8234bc643855a89f33074612444788461bea222c3ed035a061c0c181a9103227340ed883b0c0d0b1e4118af2858b334c1d982c5058e06a40bc43d5999624dc2e18ca91a2232c433d8cc71a4a349c37d883119a6332c49b85c319523444658867b198e29d45bb86fa83df07b44e481ee8683180c5f44287992625ec5a88287130221c44128b45068220dc35686af0d6204cc4be877518922c9450a88d30602164c56488df0bee16340db86570e860564055891d03d3250c3ce8a970c5a17ac11e897703d205ec12389dd0306080a1a0cb5112f60a1c4be82890266142426b8d8b17222b440628ba71616103459584c117da2604438882515722fcc5a28b1d1856100c65489d7121a244c49784190bda2f7c6f3815b192606c469d8d9d1b7a1a9c3568ba513ce1f8c3018889112a1aac65887ab199a12dc49b896307aa0f3c1e1840b0802269465e8977163e05446638aa50f2a13dc3ed84fb0f4e0d045eb8c6f1b5a36bc08e88bf095a1bc21eac2891b1632a44c08871104a17b46f38d9d1b7a0f540e68c1d112e1f6c21187a717ae31bc3468dac87ab2d4414484d70266362c654898110e217b46f3815b1b3a36f4620815908c2053c1ea81c7183a225c3ed842309ee1e9c27c8bd7088e31bc2228daf06b202fc2568c7287ab2d44144813309ae2604438815908c2053c357882502b60f54158877d0ba230cc564854f0b190f5646983d5130221c43a189430cae248c35680ab015225dc30f861d06021d743a28a550fd21fbc1538c67152d0f565108c3f07aa30ca378c33106791a366d784ad095619cc16780a11441153e0558a208a130a2426b898110e220942b381b70cba1b6436b85511246174423086a711a60c043ae88a5113622fc45a868b087b238c2a7868c85132604438843d0db2223a143c15b192625ec5a8835b0aee1bc40e585610b721ab44be877518922c94632830117c60b542d28509086e04cc4d38c1f08c2053c14383d3079e100402386070eca262a143c14f16a20d6c2b081cb0b72312418085a50bee1abc56486ad09ee13ec1448287015602842c687051832149c0d68187132a042464142878e760e4418f8286992b240c46984dd08c51bc6649897b12fa1bc426b853b026615840e58c5d0aee0d6c0ad86ad13ce325c5108c95187d008e4d381630045325e35886ad09ae158405580a9014e25dc30f80230a46118c0dc858d111d008e26b8439134e2aac0c4802307960b9a64ac3cf078610044d281510c0d30fe510895d8e7619ca0a5ca21072e084410b814b0c0d1bce4f289a48de325f42b08c5d0aee0d6c0ad8c9312f62d442d286f10b4a223a378c1330a76135c230814f09ae04cc35686af0602279c60f85d10eba1d1414684a9095a12ac4c582cf080202844ae45a58c4217dc36785a50b1a25dc37986f116ae0c7c44d414b93ca052c4d2488f8d5e30fc180488d911e22343714c9392f61a9c4bc4c918b821142647c603111132366928d2714ea20aa3d1c4ad0f452f3e5e789808c131a1445f85e0880b18242024c8b8896322640585ae98c715846314c87972234946938a75076220c40df8c71112e1f6c455c89f16f222aa642ccb3198d320e5d08c72905720c44154c818b8232c46978cc718ff346463eccdd17ae341263dc03b0a4d31e6353897a98ef00ec0ba4c7595020aea637cd111a1631ba041c08310b531ce1cd806915a531c65858977163e2a944494c6f9a3a25ac2088b3b168225cc5898da518db36d44648a9c98d7313c2304c698152206a2dcc87710e216e2633cc67130107a60bd81e9030e060c04a82050b7e02a450f89768ecb288425284a70ec9319e2f58a1f123a1972019c23d0d620c042c982d50bee1e0450082bb183218cc31d803298cb218448145ad90c2289c4a785ac8a6f08ec29b49a585de26941764c63934e299a2d6c8d90e0616b44a088a298c314ec09984d7134e118a62fc7950fb5055e0ab89e498bb21dc4308c5b89ae2f8a62cc0cb014a03da62bc4dd17c5315605f873498a710e44d38c5195562f92627c4ab095a0b3a027c13316a221dc1808b2505aa1b3c2c689a70156013c07b824d030e28040bd4c4d90c223c4481455b9a0e3464565855b1a5d312e11b8176926721844994c4990e61dca4ddc1d3133124e60e789f48b8b16042e2489d8d0a22fc44e46c392561b0a499c92715fd184605489ba8bf324e4499898c8b970af41dfc6110bf10bfe4bb897912fa0bfc2e5884b077d311e1fc8584960321c44a38b00988b227c45547498e922bba621c3f505cd31064c08af50cad2d164c0892b16891fee2e887fa987f17445ec4c3d8d3e25ea61dc977109618543294c398616)))) (q (q (ReplayFast.packedGroup 6 0x135c1f9897b000e0a1c071844712fa06441be886917b106464bd800709ae0a1c07186b10d5a111c4e9855d032225f414381f710d22f620fbc6ad13ce1574180810b039627cc222419192ee12a40008993063e07dc0c88be50a9e24e415d44a98a121abc35689d306022b2416a81910951169635f87130e1914de1db882a86fb102c4bb861f08021ac427684e10aba0c0408581cb0c0e28845e280ab06fa271c2c685310aaa164c23785228a13072c517419193a60abc555854f1271052e14187370bd1038e003844712fa13b44e984e10aba135c4bd82b10efa0d6c284840b080225dc2d281cb07e6052c30380a7178a061c4e3853101c611bc4da89fb032231ea1f9c57707e614da2d2c10b0601163e2208b168a9f157423f81f70881142626b82b1000e111c4be897b0efa274c2ae86ad0d5e0c044f38ac90952072c4f9844489530b542ae810b0d9e25dc2c68be50156110449c8ac2888f25ec3538978888b10ac3728c1687ab010462143d188160f8a0a5c14b040e100430343918aba0aec24e8ac087172f042604363955626d2196c32317110c9e43b846f12e21544230428988fa11cc4e7428788562f8a0fbc363032507a629f85d283cf135c60b41c198de06de66e8bd6800f001c4bd86a7155e25e20cac1cb0ac216e20c6c32d0c0d013e3f186028093024c40c4033839e074415d40259a4a349c60683b5075a0702003cb5112f6324c0038837026606dc143835b0ac2009443b8871060900962b0897b1926001c1ad813316a225f43ba8c49017e234c26e8be3086e10e4012840b104600cc0f38c490d5e1ab4564804e8067072c12380a9171e026c0c68195009100964bd800712fa02fc5a8877511a613745f18c49050e14ec1ad8133106e25dc30f80330b3a1ab435883010b260b544d3802502ea08f43bd8a008067324c4bd89770c3e0a1c003897d017e2d443ba88d309ba2f8c21c8437026614ec624856106b6072c2ce86ad0d620c04019817b0b26169430e8187030629ea0dbc98110e220945a286ad0d5e1ac40f4898110e21ac40db897d1892164a0f4c97d0eea31245b38b2506022854564859311be17dc32b874302b2163448e80ab03d10126024810283cf042c1804193814a0e42085c6cf17b502fe3ba8c4c800f0a1c649897b03ee26044388825026614240038247015202fc0c68765100d02fe37d84d7026626240c980a908162d5c1e68c3f019a073439a8159017e042a003c97b192607dc585840d1a7604cc26b82891b1632a45c88ad1018a2e9c59584c117da2604438882515722d145f98b1d1856100c4eb890d122624bc4988bdf0bda379c1438dbd12ee2c7c27c8aa50d5632c43d58ccd096e24dc4b1897d000e079c6de8b0b1a76324c1438ca903ee379c4bd898110e220945f98b4517be17b420682891b162c7c4bb8aa51656130458e84f90d562e4456880c5174e2fb455c8c2b0806275c4868913125e24c40d8897d1b3a153467d8cbd0a9e1a9c6d68ba518be0f520f3c46103ce0d0c67d8dbd161632a45f985ed1b162c7c4bb8aa517222b44062890d174e103459584c117da244c55c892f126206c465e868c83cf2c2c2068d3b12f6324c0fb813309ae0a242308dbd050e379c4c08871104a2d145ef8b2b0982362c28481b117222bdc30185ed17e62c7427c86ab19522b440628ba717da2ae4615840313ae32c466687ab096e2434489892f126224dc4b1897d111225dc30f81e7039a195c60e88970fb6108c1938d3b1b3a1fb43f887a7152e2f5c378432799f60f5465e41e78266135c2308dbd17be2c2c2068b2b0982362c0d88b910bda2fcc58e84f90d5632a456880c5174e2fb455c8c2b0806275c6588ccd0f5612dc4868913125e24c449b896312fa25dc5528b1f1a76367465e8cc70fde04cc26b898912ee2a9458f85ed17be2fcc0d88d3b172236f40f382a9055e1a9c5d28327014e1ea41e88c3e864f0aec3ca81410fb627cc3d38bd70b3231ba0f3c3ed09ae04cc60f814f03ce01141f28daf03e20574254823b064d079e1f689a502a20f94200815d062632a45c88ad1018a24345d3840d165613045f68913157224bc4988bf303622bdc3018b5f1856100c4eb8cbd199624dc4bb8aa5163e17b469d8d111b7a0e2c4e4812d1076181c51080ab01420df42c7876b06f62e9466a81e719c22f7c5ee84b70f2a1aac4b187db1962111a1c5c3ed07ca057420089a502a211146548b9115a203145d3840d165613045f68ab91856100c4eb85d717e617b465e81b11a7634440be8c1d046a08ec61280e70d560dec65881e30f56331c5ef86a7096e2e941c547ef99f61a323b2c9dd04091bee0e383218282201a0c9c35d18a20c8a003c1b11a222e440c98c1d174a001c5f0832119be2f5c685855b1a3a17044b5841116762d0422846f18cc2198c2ea8c6e8d1b0f543ed87950d4e2e922cccc4f1b5d14265a8850912f90a26144897c83ef0a1c1ad853b0e66166421b867b0a760d6c14385990b3a1ccc2b081cb12fa324c4bd8d3b1b3a25dc30f868d09ae04cc49986c3131e11840f889970ffe01b40fb803f059e2f1c08483948d1b1a3462e86f105aa223a378c61f09ae31744d38aab05a600ec0dc82e7132e0ffc11e8a010ef6223a346c68d032206340b184d118c51a3609984d70a7611846c5835b0b321ccc2b081cb1312) (q (ReplayFast.packedGroup 6 0x1426b897b000e25f43b089c916a20ac43bf877d13fa03cc0e68b830b26316c099853b08c2053c53f815b0a1a014a079c00712f625f43be82b1000a272462d8437087203c41804053804630cc0298a2081e30b5461082bb14a625da002c97b000e25f44e48b5101e2278c4bd800712fa27245a8877f0efa272c53f815b01e60c04158877f13961d843be89fd14fe28142bb82d5156e231400240f392f625f45a8800713920ac43bf89cb0396223c3b082d50b1a30844bb82470ede294c49940f191a6137446a88d90eb603c416a81f304fa1ab43838705037203cc555814108722fd2079c5f70c260b543b08ab714322a0c332838d114903c646987610eb6163461089770396091c442876e800b09f43b0877f0efa27f435687070e0a21440e582b10ec22a0c51c88a5029225544a6893f000a091c4d98203042e03c407680f3034a0f8c1f48b4a800b212c52386530b222a1c50f879f10be0a140024ab7839625dc5298933147205245c74a83909617dc0e588af115a1cdc52e865f0b8e27bc275861b0ac208640548a2090a320e44284a7f83962ed21c6c84b129a24fc1c6898d143e20cc60d82f28edf28e445289550edd27f64a989fc94f7058c0b082ba94d72b3c3ed4a5b8ac208223adc75b0601294e0b18be494a31d04167475f92a628e445286870ebe2b22525c09101810f6e21c843710460f6c1b3836502c6314a2ccc5991b5922d645a8dae8bcb254c52585e51149282e4bb810d17f127f63098a5e93c71a9c4bd49cb83722b9a2cace13078d014e02981ec87ef0d9c4e543df87ee16541ef49cb86ca269c39c49c992f61a9c4bc42eb94a20baa4ddcc1117a121f643e8b5e831b0634339400589d627bc00282d085ff25e44bb872b05fd0c961a783248ec71d8c35549b18a720d5429449ab93de22924cfc7751469266629d89a70a411fee4be87610ff51d664bb861512a62a0c3298a8713de28e445286850eb21cda4b8c561186d1de63bc87490579257e4d38be29273180c4294897912617b444b4933930231844588903934e079a32ec9230cb912c66d888c9089612c23a7c8c90dc100163ac874f000923360bd899f02f1228e18684c09133337c5eb43b591b61abc35887790769224630f87270b492206448888111a522564c0831716891e9e66e87a707661f6c52d8896806332c4018487d8f96304241dc979174a06c45f0482b86860fb41f1471d91be1c74563481995562a02405c27910f51fc659b811316691fbe43389028dc314f422585971016104c2d783c688d711ac4e584648a671c8438643f989aa14cc1fc82410b091b7e37b86e10dbe29fa3f6ca1f14351f2e37e8bf28a1314243ed47a19b5a36bc2ea84ad09561e82308c61112ed1e5e0538aaa852f1d5c14b88a48f2b0524451477b915a1d5c452473982c226ea378c40b17291b3e2058b048d1b091c07b407d93020d6c5da89ab03aa01f2113c233044e08bc55b46819b4a2a7c4c28d911b161a5463645e988162e2a2e9c1ab189516e620d8da48b170bf430f8baf07990e1602b83848a9f334c3e58cd48a13323c44b44f98f7634142088dad1b5e34645a084ad117e2c4c57d8b75153d119e2338a0f08c1111e4d3879685132e4414484470fb608ac11788970f5a107c444444797220a2466e87db19a6335444b88bd11122cb420f432d99a633543e78a52851332a45b8427584ea18b20fbc31f13f9076645f86c082ab25e45d281b10dd9013e5c88979174a06c4027403597ae1e9a003c44710e2001a018ccc7036d001e003803112f6111c237850909f21a9c4bc897d0eea13b44e986b10d5a04cc144856516a2076459289cf03ee307c0aa8475092e07342c98401133227cc00086e5132a0cb401a85268a1312040034447800e2604215853b162d0c9e1cc806917a90a260038031088e11bc099832716a225f43ba8871051113e609984d50a92118a193cb5110ee10ac1938b2512f912a62f68c1088df2d4443389030eea25f2144c1d90511111e4c08007085614ec58b43b58e72234a0c9c40b03250eb66928d27075a0ed44c5439380822f221bec9810aba2d6a14bc29d052d0c6e17182ce861321f42c58bdb062d0a264d88c9483b3240c62b88d28383090c18441919852100a085c02513c63032071c091103100c6003897b09ae038c18d842d0322135c003831b141633ec21681330936111c1448d8b01c6379c4bd8ca917222b440628ba7121a36f435386ad0d6225e45d2830d1312274c0d884ed155e307c2608cbd16162fb420689131a761f8c3018be90d4a24bc498810b17e62d7c615840313ae332c49b85c3006207344f984f90dca1aac2308cb10a92150c3d58cc7166607020c8c977081604cc35386ad12f213844e984ed13ce307c0c88a2f039a00c20c8c13305122604368832703221a044e78463059e11d42a4809f07560e4a0e0c4b7038100c6099828903ee064443b868108c600c416781d913e5042e4c086d102150c6e18d80e3130225ec003895f124e219c36c865d0d620c0444c89928637135c071897b000e0c6c1be403182660a240ba803100761cd2223cb5d0902273a1bec9810d5e23340fb86d9167d0c6e4bd80e31302257c36c86d70ba225f20fbc1331302195c0ac8af508de11820c8c31b092e21dc0ac84608217257c4c0810b064e0c5c57a865681c7) (ReplayFast.packedGroup 6 0x25f226dc27f0a5910f62d2897a87f331644bb41e983d226021fbc5a512f50fce4328bd887b71f4461343d18b9a26021c9c1cb170d0e3e56a8976860f07cc183438d83f6264a0fec1f303f90e1e0ff85b0868b0d144bf437b8852059426388f886cf0ac43c1433b912225ea198c4390e710c362bb83f8854b136c1f9428d85fa2ef202ec05700b904d609a83868513156c1814285989e119a0c3c8970fb5053e30b8778829b05340a78466800b04cc00282390d5a0e4a011c0c3126a1c32002c00512f6001c01186210c46185c3578778804700144bd897d1892008c0c38023039a14ec142887710e21584291428592f600144be8c4900462d443ba88d30e0a20dc180879d0cfd061e4c086d90601008e011887118ba2602011c18716a2001c4bd800512fa1dd446984dd050a251c48c873d00462bd2142c00516a225f44bd8187000e26043ba88d309ba02fc5f18023887210dc3ba88d3189220dc180858d184219fc4f680ab12ee1e3c4118022830f061c43b8871130214ec0e585610a45061e4bd800512fa02fc3898133047a2d44003877511a61374142894705b61cf423081cb00da061a142c97b0e2600144be80bf130214ec11e813316a2001c0e5806d0eea234c26e8461030f2d443ba88d309ba04cc11e8c490ec21a9c18086ad12f216340bd8abf030e313c3b740f7952a36ba002c00510e231744c04023946a295c02b831301ed00164bd800716a200144c089470cba1b4c3a18aa90db21b5c26b897d0ec216242e888a50516234c353802284fb0fdc0efc2af14a503c64bb840b015203c440d89a8800b00144bd861f12ee18844be82fd000e1d844e48b5103be234c3ad84dd0d5a316c4f381330a76314c23081d106ce020c12380a3189e28e43af88a502920a120b6c08b02d908861ad867a83bf001c4be897b000a18842e8818913920bf430f81cb01e325dc20580f083131a1c5aa418383a60754555415d86b60f42002c005155e2722079c16112c103c64bb8247015230bc5c74053807e0cea011c68b054a10f2002c00509ae14ec099846118b610e421b80f1039a03cc6c58cbd19522e4456880c5121a2e9c4f1830d09822fb44898b0b081a013c5f486a5125e24c44bd800712fa34ec3b089c91b3a1ff45a886ad0e0e279c60e8c290806275c665893700460abc555836505aa0c042a08aef00a625ec21c82af06ca2aac60e8437039a272435f81df197a32a44f1830d09822c2c206804f17e62d7c61286ab1962331c5c88ad1018a24345d38bed12262fa4352892f126230a420189d7199624dc4be8bfb16fa12dc4b1800712f62c046f48439055e0d9426b89c90d5a279c0a7843707e634ec5d281b11b3a1ff45a8884b09e6171c3d0815d05c6158445f8b851472056c0a4818317ae33743d38cd318e206344d9405397be214c2548c250d5632c43d58cc7096e258c0c48bf3044217b44bb8b21048e208c05182890e82296c5eb85990ce6060c2558b091bd1008e078897b000a272462d8133039a008c078897b01e6001426b89c90d5a279c382853b0266118462d81cd12fa001c30086bf17ee0bac08e867300a61d845a88a550cc2158445e80a11441014e4bb824718a6028c52d402380a60b5436c8023176906265aa8685051a297425584ad104629420c1c4391b7a342c4b38b3b12e6261c2cb85950b5e23cc4648db51b4a2c4c5a08d331a3e34140c48cfa81e309f44bd897d000a316c21c80f11556074416a82af06ca135c29d813308c210dc0798d8b13c62c2c206804f000e1d844e48b510d5a0c044f38aef183a060c099828d095612b4167806d0e8228040658934830708844bb82471046028c0b68a5b0ce6076c255817d114a060c142c955040508862f68bf312f60b545a883010a82135c4e486ad13ce07444be89f713c60c342608be917be214c29d8133197a001c69d876117222b440628ba717da32a46ce87fd121a36f44258a5509e6171c3d0815d04560b8c2b088bf114a251c6f48b8507b21d0445e82cf19a6047c1c78cfb01160dea0aec84b055e14ec09987610e6e13ac16885610c1617f440b861b128e01f464b8219144103c613e800518b610e421b897b000e27240788053800a135c29d813308c2053c62d80f312f6001c4be89c916a21ab418089e70a822bbc0298b550d0a0a3425584ad059e0a1421c84370a7604cc529882318a60d940e8874080a7072c0ae81cb029e14ec09984d7000e25f43b089c916a2158445f88a5128e29fc0ad805282bb05740e5853b0266135c3b08b51109629543d985c70e6e13ac16885610c1617f440b861b0e36251c5da8c9704420cc20aec977048e314c0518a5b186615ec0ae83da83bf25dc123882303bd0a164bb872714b909f64bd8b5101e6234c002897d000e27243578285055e1ac4356871309ae2d44099853b13ce3184230870d05aa07441b3824d06022bbc13e85e5112212ac256897703720b3a13ec27d12ee032c0ef428592f603cc35787130c02001426b800712fa27245fb82eb0d621ab438984d70ec22d4462d81330a76279c21b843908c203c408e830117a6150414289530bca22743d1428593da072c3398a5b0e1a304c4bb80a318a5077e051816d03be296a13ec7611096295460987210e5e13cc15388210c9220cc41c87e7131a24fc40b41b98196020e04b808281e7))) (q (q (ReplayFast.packedGroup 6 0x2e023a5c74b15dd294e18f87610729294606f8ad88a2f0b3c134851694870c7c4d04a319a621702447c6c915d9173e109888e865f02541b84029805e00a407c42eb8b9e0baa0c6c213042a06341978337059d288e4bc8995059e04f45754a1993ce0b3a50bc1a90276068a505c13b0a0127f603787228d530594354897883e308d40f846e982661ba23a7cd9d1b26368425a8db70e9d2316462898093f701cc032839693c725fc587837293c32f9c55c8c0114d1274e00e8017013e14041cb49cb898e04cc4ca816511990f8618983e0939315941ce49c18dca04fe1678673027d21f64bb809f10fe01cc07c46cb881a23fc5d6838b17d21b2c43e84a8936736d44d8c8c91539264e4c0853b085614824b1c13b0426081c10281cd13d925863c7862e8bd30d0c2f44955810e1c0239cc6ed0e7125465f98a6a81ef03dc6d6460b9096182c40b468d92ee028c346470190261c021aac00d06aa201e045885a816f072c2888208815b02dc0568204838b04ec40340af93021b440e24089811202bc5754175847a04cc0ba493f87da2b6a49ac56701521cea499c97d0eea23c40874931872e180e18987b2806f08e401b42f98a0226745cb42458e32248417c410f92fa1d8442587b281f725dc37284950096091408780fa8953103447f8bad07161f8c30184a917be1bb42f68bd0918b157c29744998262126423244c39302249c46244138a86155211fc4c30af208fc209492f82662ba2462c86f0cad13d64c084f51189053e251814e816302c42314231849a08c248ac5930cad243e2e18964921b072c51049098ce6223a480c0c707b91b8643286e08cab19545d248f393021b244958294822725dc505811291b71d741c348c5928e1d0a091c1c70245030604680c08e030aec39a812289a7091c26946b793021f4c38045cb8946172a05ac0ad016a2baa118c1490d6e066a116c231045a0b3a447c13b041d073e123888e8287073c0a148b583620e2a44ec1150ce5225e2ac898a9123072c2b0852e911f157c0a3820290d3158452c485f89ea2bba344c2130d11206e45a8dac8d1304c4344477390f21dca14ac6591492195a082c977018625dc12380a908160412149c2950526234a402c98110c62092201cc1108050d8e1b182ba8d57094419d8b2085c3229451388a085971aac16582e113811aae16582e107b917162e283848cfb089433e86aa8fdf236c3ba88d2844f218411345bb8b76198c317460d8c461832089c113059d1f9e30f83f6850725dc393828287d70fac20089f88fb7160c52a47cf93021b444a481b48f97006400b801b14e51eae67084b68e9b1d344bb47a78eea1fba37ecbab0dfa0bda207c40f12291e8e4c0842b0aba14ba3cfc6a119511e0e0d4817c8ef31e74469476f84722be23b1cac907ed1d7e10e86928eb7102c53c475981060aea3a8c2391521152626381330a9a11b2209c549188d0f1e20983c68e9b212c3ac432186b60c8239ccbd10f961d8a002c0b900091c6e18f876116ad0c8620583208de734bc21246e3949a332a24ecd31084905a624e8af2828b05a40a243218ac22c120e9c56103a60c82370c74d15dd1b4e1568a228d571afc37b86dc8843251c4f04407880e1082113cbf1044d186e12380a90816026a306c8370b6e2c0a2ffc5ff0c1a186a1edc86907b514c612887e288df33842ca437d869e07061f68bfc800b001400481c108de25ea0e0c005000e0df44bd81c112f911be2378b51106e1d441da85f7039610ac5218a310dc50706355892710ce2c342af82a503961abc35886a706022b242c989790f02138427689d3038214c40558a21042e063437946ab8efa243a1bec00509020014004837c85d306dc44c87cf113e0ba45d540098966002232ecd931b4236dc464853d08260f1c644844b093636c22fec34701ce0e5a278c9530ec22902254cbdf17ce214c25444e39a3e34ca23bc823103511ce6d886e0850f10ac29d8b1680130014271842b001225ec5a88007050e14ec235847308ee25f459286b10d4e25e42788613062e2c5a278c1cb162e0c5c56289090b1a3084055880512ed138e00480bf12f90bde5ef86ed0bda2eaa0ccc1d50331079e4a88a16801300244bd82fd000e00140ad85e50d621a9c4bc84e112fa082c2bb83d9079607fc30989a50abe072c0c68a21015616342c981e6831b181c199818c84171abc61683008333091c27141218266118a004c0050bfa157c502857712f6001c0ad85e5039625f400486a712f500264bc89d309c2070435786b10d5a14c409081990c0e262c4338a211366082c17b80ab12ee0934425861f0012194c33286670e0613c43be85d10b261632298c2b1055e0aa4480830105aa11044fd41998abe274c0e581c109c20484303898b1442082c2988199162e2a04053844082430fa41f18121134917f64bd80070c2600142f2897d0bfa1df418046138c42184a2fec6af12020c04564861283cf10ac0f3853b08e6148a2f2c42b18b517361b283cc8b6307cc1804405880a25da20cc92f08310c7618e84188b5f24bc4984597863a24c2209c5970825101e2cb8406896f12dc4b145a5896e342a2cac4b71a110e261c48ba6818b03145d344039856100a260cbc309810a6614c897e80930fc4024414b829625da2c8c1cb18c5156e1ad858a8a5b26c44c04297852e) (ReplayFast.packedGroup 6 0x1f3a55ac50115da0b3a426c84d11111c6638c8ab4911f028403382088e331c4438c898c8887218c44741438886050a49bc937197a332a56bcad712ed23be3ba876100e223ba5ebc613029d1f8e20687e28cbf1854425865e84671c4c300893b0465036606c810097ab07343864571877e17442b845cd83be173202dc2a500b52f4e1ad8b56822b17d42b940db81b604541cd431b965a1fc418d87ac97a32eb41c5490195560fd44804bcd8e521bd2595c01f0042006c29c8b2a88270d6c38d41a7834e181c209457192fa212c2b885ca960f2c1c3394bc9973e135c5b78aaa890725ec393870c80ef2ffc60a406780ce01dc1cb447d88fa120c0cd4945868625125e3cbdf0bda317a09bc13703492f06300863689532e944bc8b910951122639b87bc890312042444ac790ee2d4424088a48fef27bc17045bb8fee16ea52fc5670ac220ba490c26106c521462c18921158d1ef63898bc08ef71c64428427184e21ef22afc8630ef5147e4c0855f0a3d283e13089a4929b05044fa48ef92a6224e3098a5e8dff137446e86fe908b137446e89e68ca725dc33388450ca5216e44985ed17a118be021862e905b253439788ef1059140e42d89808427084c281405b969605f202ac97f04da283c5d8805b00aa0dc2254c1b1095110fe2b3843e942304bc23049e389ae2842302c97f0a02278a016c9790a0200b402584e903661812508c9af133a140401f8a10978b02545564bc38aa214ec14a4bc18bf6286a5dec5fb05a12ece4bb804b17652ee626288f8976f17d43164baf8fbe28f25d3c5510a7228fa5cfc3fd00822642319ca810c652e5e1368628972b25fc1a18a0884bf0d6c2c8425b84be096a5c5c06d00f52e2629c831504da22c42364b878d3e25ea547c97f0a722a3a355ccc705d306dc1748cd4809f1aac02749b39b4a25d44d94b8584c61ba2561c56515852e062658813026631da4fcc31313f10dbe1b7897e8def0d1c280839c85d7180417545ff8856125423442058dee13ac2ff82d080e321cc3a4406580ca01c4102485b90ce216a5bec40b10551dbe0b2876e96ef25fc1f88aac90df21bc4c04b0d8b0e2c325bac3470cad130e4c087d7098500ae4bb80a5005521be437885b925228fa04bc085012e216a5b8c04b02012d8e2a8850b105d2d7e1ad8b58908f0d7c1a1884712fd2d764c08539085623125adc34f12fd2d1e47884208ecb25fc1a1893484071d9410141f383f607cc1804b3f839a2cfa244c48903350ba60db82e90f92334a5a2c5c10bae34ba59fc51d1011292e0508a4a87b71df41ed4b2b88560b3c3728a94964b25dc2b080a9048e1cec07c89fb059d2c762b3855d148125c60e58970962f1b2438989ec91f7045408f8460862323ec1884b0f907a14022aac57d0aa92c262fa8a1a909f0ab45a44311909e0c42550c97909ce2a82582c31f0ec20e62580c2fd0c3e2ebc4fc4a81808618d24ecc61f175e2a0a252c2170949155620482fa894b12942aa49cb8942039a44bc97f0686272c34f86a712f21ab426389d912fe153454045538aa6225a540c3f1151d272e4e5897e93b304bc0d488cc93971a7c353897906860fc4047801b1395238e4c08ab3168920fe4c085870e7907b62a681ec89332d8c4f584988b7b0c8c33d42db8b7a1c5c31b40b58a760b6c4c04089816a0224230438987122edc0628ad1172227645dc47e192fe0fb441f434b92fe0d2c3f044d989b2238a1b6c04306d902ce38980b28e731ce425441138cd2044a1b1c32306c51b2e353897a8133072c04c46b38d661b2a4ccc30112f51d8e3b1897a90d326644c0467d90d22602119c2330cf9217e0ff885e80470bf401145b183f616c206ac1c901a91fee0f987fa942f07cc1804935950225fa432c94712690d560e88354907b285c4bc41758e2e05d23a5c8650e95091641e8244912322444c04af9986225f232ec65d0e9d1d263e887488b671f4c58044f796a213da28fc9810b66147a51fc981105e28fc32b4917922e2602091c43502451dce3eb87728e3b249438e4287850e2602309c7d50c250efe3ea83be95e70fb44d14aed8122278a574cb4713012b862bf82ad06f918660fd82011302251c30c4adb8036005c0df4ad9804200740df4ad58e6a0832567c7911951099e4bf8267074224b2509c8e9142516fe318823d0b7d2b16634897692bb25dc1238ac4841f257410749458a020e6206ac0a70f5101ee234894502f5009e06a802700f52b164bb80a90055016602a805903dd2afe0998abe9583219c5e64abf89ae0f1248dc9211235245648a8980852b0a544c04ab78a9a09943744a9f9b62379c6114a9d9b3a364c25a8da11b6e308a54ac26b08d52a4610981a910b12866109815e8a9310a416786e504d615224f4c14913d11d564be87550ada1ed43e482ee81671c5c0598a18950f1b24494882e928b2afc4a2495992fe09b44ac45858af216120f6c09103d90f064bf854507822b823fdc97d11e21fea3f3c7e712f527564788861145500b60d1802d03351d4611c81330ea227540b94231846206764ea819c95070bf41f14a8181220e941ba4a7f898a2e7a501cde708361adc5018a9e94d702440f74a699a3e25ac59d8973130e0f1c25788c91b6a36945898b4114b7175c6994a598aa214fc417462f90ea18d4317809507fe0dc252bc97b0c3e)) (q (ReplayFast.packedGroup 6 0x24664d689188a132fcc2f68508962b2c544d84c2997f6309e2f68b7a93672cec5a089b2984b2f7c600461192ee102c3084c21823a0bc260dc50106860e72584c71316112a1e6588a8697831c4c5e045298a7214a258cc2390266131c0b28b1898331f8c6478bab197a25f46228b2d17c10d564bf853907da0d523d4c0a50f5109164be831111e214cc12287da92a332a45f98b910362061c4a886b3182b32cc2114be3935a0fca5b8c1c900fd12462738490841b30d41064b0782ca132c4f34aa989962f8a551cd11051129ae196897c903f26043ee8aa8900f0c6425b45338c3e1c442994595881a207c5c84557842a29aa1a4c595063332f4663421f81ce155c10f4223814e0d2440342098142155c1118208843f087c2538318945f08543728b06820f25dc0838b7093bb131c09989cf08c221dc2a88ae8805f2654167802f0a4d276e101839d0276013233cc0a9145e277455144c186b62604438834312fe0d64411897b179e2d7c2b386fa831321dc2158188881b10341c584c113b61f8a28bc6790a2d06760ce89789823021c555474589ae149a1dcc3b9132919f60438aaa88b7021c555445384de23c451586a706021ab44bc875d132a1d1446689ad08b6114c33e4c0f8d3e25ea600c9390bda2dea5f6c977163e2fb25fac58715d12fb655287f497d706c41c5468188361a025f4c5a70b5220ba5f2c1b1191d282e505820295cb25dc1238ae49017249c4d68afe875f265440583a9932a0ea41d78b4a977332f44be81bf16f2061c62241cf9352073a5d4c9810aba07a259fc8ff15712bd63f18c8e827b25e40d1819f027a012c28049eb92fe0d0c5568a0900d60b3a232c46913d61192569cba901622b4a488cbf30bda2fec201425184a20e2c26089db0a611af6420834117221af45f2474b92221d2a560c85311fe244c55c8c1087f72ffc1fd459599c616522d2cce30b4912de67184b6949b33842d24937949a24da55aca4d1999275e4eb8936950f275c666438987122fb2005c389001503160628bea91ff03145f64853818a002a20fc41f10a5222620f88889083107c5f4440d881a21023acc40d11fd09461288840834f208c3ac418b8316069a490cab512fd216e00989208d671acc42d49a180262682209c561082527ee2148bb88e731acc39c44178ac227ea1eec87307b9092e20b824a929b2a1c4c0484790e22bfa252c5430949130e1ad884683ff07fc2614099885602623eacac1130102be05789808bdf1f542f7416d819605b242fc69f12f50d766078976861f07ec42f42c786ba0b1a07ac057049a03d418745858fb21612325c00f0c951fee0e3894c8eef21dc59f40718eee01c20fcc1f90ff5285e0fd8a168dc31f44370431d85aa185a027cba50712228c57a8c1d063a0644600804f17e91d2e489874a9823064418e474b8e960c72600cbed15712ffe12888fe97eb2fb45f486a480ef2fcc2f6807695eb002c5f68912958b161c55440af90e202ba561c99b18c129264bd87e78e4e1f9a0dec97f069e0ff20ddc5510a76245a012c025037606f41d64145828a2b0a519c86314bd27ee2b381b482ef2d2c0bb49b592ee027c4fd80f8935b1f643eb830112f505860b0814103491a8e3518978934311044da4951836e22641d98ad9030d11ae23586ed91e231921a3c6ed068d241665e8cc7006905b61a8816c8ab31dac5df447b88f626821eec77d15dd0e363728c4f168d08c64bc824d029208c21aac97f04da0d3c4fe43478dfa254217dc5150a360f72078c0f10c3e25da078c0f112f9092e12585590af60bea090cbf90b81045e08b897e81e321c409080f112fe0d1c3ae87d715fe0e1c26b8af50a2a156a1a3c621060103c63578ac9068e0bf420583cd0a2a23c448282a90d5a03c43ae86a712f2077c1c682bb014a0d521c6c8710719241617e8b7c87430ac45be438d828628cc5fa4117874226b203dc11700f50486353897912fa23c4438856101e2104c0e58a3681e325f44a489470c3e25dc190862105fa0484078838d0afe156a1c6c121003a251c30f89770ace2f4c18f80a9081618844828a4905fa23c41c683010d4e28ac1c38979000e0cc4562816712f21584123883d12dd03c64bf83010d4e00044bc899d0d5a04ec0788aea871b1df41804121928e187c4bb856717a60c7c1ad83210c42241417e858b0afe145428581210a0225745ff412192fe04843be830082430c045b3838d070e13740904bff8d4e25e2172c76b05c9045e08b846294cf072c533428584de0a125fec97f0686099a42fc2010b0e217a5fccd11060509c613887b297e325ec30f8a2897cb06c44bc4a4b842a0e9452546db8afe1b6a3acc3230eb125664bc8b4b02ca2baa44fc9810a7610ac0e588c49133226465e889e87fb25fc1fe895897b7260429d87a28c97004c32546d583a200cc325c26318c1161636a8bda877b25fc045864a87730ef41dc8b4a8a97152c11d83ef0b092f8e156857f097d1ede3c3878d0f6d0b1e0098011058d2cb659b8b35165a19bc5bc40fd92ee102c07e4bdd89ae25fc1368b6f07da2bcc22a89fc97b3077c15d419d833a066a5d1c269059d26ce58989b28ff314ec448476d92fe1db43fc826f15e9189e36c8626903f25e45d186bd17a11d2e4f0819088bb1ddc3a5445988b21174621460b903e182a576c5510a7e) (ReplayFast.packedGroup 6 0x1c4c0b3833103622e4426b86af0afe36f42b0857b0aee0d6c5f98aa5144a1c843978d8b049a180407b881d028e163c2f18481033606bc0d581ad08f2273c1378269156226545b485cb09460f7207bcd9d01022c2c4108a81030e0ffc41988390846226407b85a50f7633ec4c887e50fd61d141e78aab01fa0f740d781ab01f5045e4bf83ed04da14e43bc8639036600fc29340fb814e17f2040c33108b60f544db8081063a266a040c26304d20cc406389b7133626a416a80810ba2114a05bc057049a25dc20583f9016e26041ad84d703be269c07d831507da09b429c812917922aac4ec835517ee043439140fb8d76023c05b898100ae093434f897703be0364389897f0e12059c4bb840b07f2269c1ad861114de2b94198881d10ea0f6416582ba819f25dc372811101f502de4bb840b011e1aec1268057015229bc38484d707ae0f640b3881d098221c44bf826d1692140431c843f174e0e5a047c0b712fe0d0c2cf897d00ae093435d80b7011e0774512863d0d3e045c433877502ce2074148816712fe1c4c29c80cf1436025455e42918faa253405f893d112e2c2418082910489045e4be830d03ba17242e3808f0eea1c9c5f986bb174a193c58f8057049a02dc4bf8a250c7a1a7c5c8853117fe2eb45f581b106822fec6c58b3f154a1c8439785d719fa34ec38e81670d5e3074027886f032224dc2e1887111e2045c0b3881d12fe1c4c29c80cf1436025455e41179bce20fc68889651676045c5098be9106a1f0c5b3871314aa1d7418085f50f3a18da186c98103962ed208bcd11163e25fc2eb8cfd1a762e9427288971b3a2c2c3de81870baa32cc4b983491a3a34cc5a08b131b4a36d46118db11b4236442e0890517f1033e4bf853906860fc41868117151e27143e5803d033e037406780d7046e2a9c2ba869116d50fbe4bb80a9103a2ecc59243e79486208a032c97701522b940a38565139201944f8430f8dd6104c44d42658a7225dc205845101522b942b0843704ca11ac5d986f70212044a0a9c16701e225fc29c897708160d0c126871314362c2404a8301000211444a48a9b029208c40d28153133a06ac0d68373150a09bc13583e707de0c3c1678553136911464bb840b03a6208c53742cb84b6044a07cc97f0a72157459585e312ee102c4bf8343132a26740d681a9013e21f40868adf01f2306c17e806b063e2c241b989990fba0e1a0eec057049a25dc20583f9016e25fc0e08aab011e0b34154834305960fb435d8b8714f604a409b8bcb1312078c556408f816e25fc1a186bb174a002c126805719520fb40ee864f0c7a1c9c58f8bf317fe2eb45f58389167e244c2d7863110be2e440d8853106822fec047897f07da0d0c12685e8811f379c281808f12fe09342c78167103a178c4ce81ad16d2099c167408f811e059c40e408f92fe25f46888ba517221c9c5f98cbd07da32a41a185d719fa34ec047897f0686162c3898bc4811f36f460e886f032224dc65885c30692331c4b28d1d1a662d0421384510b822fe40db808f05d118c635d8ba503ba193c58f8bff175a2fac3938b3f17e602dc4be85c90c7a32f469d824d00ae362c42f863112fe0fb41a185e88c63379c5528b1f174a2ffc5d68beb17220dbc5fd81b100160e244898ca90b5e25fc1f683430b16175c67e8713183a21bc0c881670d5e24dc658881d107e170c1a48cc7178a34444b38dbd1a3a2cec6998b41162620046c885c117f206dc355808f96fe023c63845e982ce097e4bf8779133a2074280803f0e89077605b897f00ae1aec1a1897707da17a40e082a9049a102c1fc8aab0b161c4c1368b8701b229ec09b84d70252262428086390ef22a142a88981036a18d4432810d059d02de3898601110e289431e80b7106e206c50d82db0086135c3a840b7910e19240ee88870e4e18f45128601049a1c4c12f8631150202dc0e58bb483bb260430e88f30fae0c0205bc3ff0ac20d6c495887112321ccc53381cb0d3e265c26b813303ba02dc0b38988816f02dc3b380a715561cb212fc35b010e097c399800f12011b0e4d686c2910f015c126888712ee102c1fc861114de183406686af04be30ba443c057049a25dc44384c112ee102c1fc898106b60f34066825e898325dc20586bb049a1c4c02b892b10e224643088a6f15ca130461e886501b2059c43a881d022504364bb809f021a03e206cc24f01b1221e17e86230c42156c443889486932ad41a448bb8bea18da40dc837178116ee6d68daf1036175445d85ba90df307461341219bce33f44bf8d051a3e296c5348b411b16109c340886f0241090602087cb066e09025e2c4c5055a25fc1f68b9f04da213c5e28632985f260455988f2826f06a409b41c186860702616c82316f92c564b98b1498571f644794b6f887e0e5a1b7c84106de2c2a56bc6ef0dd6104c520490d81521584486425784b2095c5e0436d8cde1ef206cc25706d9034606880d88ba710e45b7459b84ae18d225fc98110c62532120c97f01ba166c2e9824101cd0ace15984be8ef325fc136853906f117163c4877886db17141b647f992fe09b429c83708b1f1234247819c8b1b2aac57940fd86021c1c2c6409d8b1e2602003cb511456001a039c977013a0c8403980fc8ecf159c338876682d71fe44c04037857605ac01b472b8e562b5a405c8631015))))) (q (q (q (ReplayFast.packedGroup 6 0x142035c4d70a4d01960208a80809b005c00f897080930f6c2e540238016023c35d824d00ae25dc20580231302140c433804901f602a45378ae502ce0f2c40e8b5101ee1e9c4be404992ee102c02b808f0016008c281824d0faa0d7c4c08867125220bc2b389b507f21aec43280a914de2b941cb8709019a0f2c1ec84c112fe26540b381a5103a05040268a0f0575008e005808f0afe008c05f897c804701244bf835b07da008c04a87f88047015c12686bb06b61a7c0b3804900ca008c4bf83ed12ee077c06c800b10c21abc1298709011e15fc20583f90e2618d43168259021a0a8c1c285d90bba160420e85df0f0a1f8415a88d904ce26542f181a5029201ac43088f111a61e943be85d10fee17c42788907069501ae5a888d306ce000414782930a7e0aec0198b1d15fe01e4297406592fe0fb44bb840b07f2030c083856b02022b7c55580d3026e0dda011c69f02ce1c24005808f049a1c4c02b845100020c042fa8022809325f40058713011e1c2434f81670c0224ec02b824d0d7615dc2bd8253004608cc394871f10c215fc1ad8977081623c405f801b01b20124478897708160fe406880c300820f8c1588aab10c21a7c46984dd01e501265818635106620e412c810d0cda019417082270dbe1e9416888eb11a620344c685ad0ee1008e2bf835b12ee102c35d824d00ae114430880a914de2b942b0881d07960f644be80bf01b218d4089825d04e6276c4d2401b8d5e184c251820a8017023c35d80570016008c31e864d003601244be898110e2059c38e8a250e421cbc3ba88f100d62c24180875d016e28545f487c314a902de478877510e2093427284b30462226c49e87da80d726043ba88710e3a25fc1a18897142a2fa441a87c305e60e9c0498aa68093006c4bf80230d7618f4512800b011e093438980570aee15ec29c869f02ce207401e8a1b012a2af201ec97f07e225fc29c834314122a3c4e287cb007a067c06b80dd046e1a440738aa68037008c31e8a250016206c127815300ae1aec047800b004618f4324864f163e2ffc3938ba5175a2fac59f8a251036093c300883705b62e442988bf303620d045fd8d8b0afe15dc2bd8dbd183a013c4378191126e066c02b824d0d76008c393800b0c7a2894300883705b60d6c047857b02ce10041e78821136e34ec324864f163e2ffc5d28bad17d62cfc40d824f172214c45f981b106822fec4be806b135a362c2bf8dbd183a21bc0c88cbd0dc61abc25186a1009e24dc3d580b7003610ac2f181af035626540bf825b01f1006e6ce8d111bd2207402180fd19f614e408b801b04d601220cdc97d049a2894300883705b61c9c0b3881d0d5e15841ad881b0086208403589ad094637a40cd8017003e25c20cdc19b19f614e408b801b01b601220cdc35b00ca36746888d3b0b861a8465e86e301f9054e3578c2e822f26543a240fd88de34744b58b3b022e006c1d880fc822f207411c8a7281fb166458a40f99352231205bc017003e25c2011c00b011e1aec1268057004626041ad80b712fe14e438480f9079628244bb80c302ce102c572881d0662044c4118b0900020c0207cc057049a25dc2058a6e816f023c005802313020d6c35d8057049a25dc20583f9106e1c2412986af02ce03e406680c307b2269c41080b717ae0fba07cc24d12ee102c53740b786b625dc205845115ca2074165406b8e12312407e40658b1e178c2ae83a90735008e4be80651b3a1aec005808f02ce1abc129870900ae03ec6c58d3b049a1c4c35080b71bce20fc03580af01f2008c1e5887112922d8c07d897f0686282447889770816093457286eb103a044c47e8b09060103e602b824d12ee102c537406b9a222e945908bff175a2fac1c48c0f03622e4429883410d4a30740c8804f12fe175c67e887112ee102c5f98611015229bc572881d17f60f2c1b6886f126e170c4b28b3b01ee36f40358b5312e626c46da8da516262d046998d1d08de1b8c65e406b802e01ac55640f792fe0d0c20584b30af215f43d8819f13d610fc41340b791e2002c3ba8065011e015c35d80fb10e225dc2bf85190a1e02dc4a4830e816f25fc4bb824d038a1844132815280cb002c04781670d5e094c02b86bb01f625fc1a1887112ee102c126897d0902178c26b856f035a267407b806501f202da07dc977081609342d988370c2229bc30687090d5e059c1eb882107de30ba07bc97701862ddc0698100816f178c0d481ad12ee2b1443e8a8b132a1b9423e843f1529002e4be86bb174a02dc3278b1f17fe2eb45f58ca90e4e2cfc5f986490c7a023c69d824d00ae172407b80b70b92171c35d8ba50016193c58f8bff175a2fac1c4891319521c9c59f85af17e6192431e8aa5144a362c0478d3b049a1c4c02b84d701f621c426b861d02661abc1808ab311c61d741c385150a16118a07dc97f19fa175c1a183ed04da217c5c8836f17f61abc0b38c1d10de20740c8893719622f142e183491b7a259c59d80fb028e12040cd8479139d03ee6ce825f1bce20fc6888d1d1a662d0458986811b4a17044c28bf9136236d46d68daf0f4222fc0d6803f12a2067c5df8b0b02b6090207bc9811bd20d6c2bb857b183a2e1c26b8191172206c40b38531103a0d045fd886f19622ad408b8ba500162ffc5d68beb0712244c6548727167e16bc0c889d7100e) (q (ReplayFast.packedGroup 6 0x9b457141cf815215940e7827f17a504f64ce870d049a059c09e42e586a62dd216dc75710050b2e27080e6856b059c14742a39966331c01a42938f3e22a2040c6c90102002c389861f0e190a461a1840b15150a3e4bf826d0686278c4964273866219f2135c3d3072d09964dc865c84bf10b45ec408192ee102c02b86c900161c4c5f7808084bb135c23289890dc908666048219180d0966010801f16fd089610e822514d5095e00b801916fd094e237879f01a5093e4c08949097d090655185c0846f25fc67e85d713710776273843b0079066e4788c0a829f02ac1ae403d82ca2aa2017c02f00ae187c17e81dc805f0404389802f13021b24386402f872600bc4be86a1007a20dc12b8d9d02021c4c02b8dbd017e23c43ba8d8b04621a7c3578b9103622b4460e870d07ee094c35a86c90d8e2e0c30b814f174a228c0278de900021d744698d1111fe2ae40cd8d3b032232f452a895b0f1e2b3c40d8b8d0cc218fc3d585d5163e14c40268cb1198e06dc2d28d1d12d610444d94231930221c435781f311c508be35788e2807b015c01e861f05fa0772111c2ad038100f601e89810d920404389870c84132604333866517d100f602b803d05fa187c0ee41a180ae052435c81a0833f24e4613403d807a25fc080871302a61b6a01ec02f12fa1a8467e897f1b3a040438980571b7a02fc47887751b1632f410485770af6307438683f704a61ad434f86c90d8e2e0c5d28b911146013c6f4861700021d740d8816715a223fc55c895b11a6066c52a81910b86171c3e08acf0f1e1e2c5c6819f08de08ac17185d51a7629a468281b7198e32c402685310fc62c7c5858247007908264bf85390e2604040a983d10d921c320eec977081602020cdc19b12ed06ce18f87f6833f1c4c5de8c02833b226468240fd8f3a03f20bfc22f091101960ef85bc805f01944bf817f02021c4c01786c70c421c320bfc9810d9221c44958c2b0cae1f5c180402f8202015c017843d06760bf44bb840b010325dc1238a6e805f1abc02b802f0c3e2b244bb8001033500be389810102fe1abc4be8c1d0afe2814032897f0c0233ec69d8ca900ae1c345ea86c904a61ad434f83011bd22e945c888a3009e00040b384d715a22cfc0c889d70b8632f4017804f195230745c88ad111462cfc0c889d70b8606c45d28bf30afe36f42bd8577140a367402b84a307b6023c6c5826f0102002458580230c8e1f8c0d581ad035201343d08cb101a6331c3dd81b705d22dfc5998c71048e0822017cd11197a2e445688b3f032206c45f98dbd19f625fc6548d9d0662020458587e3009a32c40698d1d12d600bc4bb8b1f18e22a943558d05082234645a084270d02170469781031595066e1238450820734946938a75076220c45dc402f8ac20c845e9840b01520714123882301ca040c447802e809b2fcc026417f8ab61c4c08081530e1a1b245da40af8ec223c4452828b065102160d8834080cb019431086c702021c4c386406580ca0fb40578065067625dc0808301087a0bf40ef840b0002015c04240af930202bc3e786c306be154456e826d06f21a7c0b381e313c50216198868d0575019602b806505fa187c4bb824714d90196080871302fe0404389897d11e2054c0cd870d0d5e0c0436485d10e26059c26b875d00021684198806512ee295404283d904462aaa0cdc71302020d3c38686c90b3d05fe4c086c90e190216136853907da268c06b8769134a0aec33088bd003a02145ce4065866209b42b0834f07da015c2058247038a314c4118a6f012e0b1c31f809514aa01942ac4153839a1c3209bc26d1349045e06d897e8227091c52e410d86822442083cbfb184d0406383800a81fb25fc3cd83ed04da0cbc31640fb82da1c02035c97f07da01aa07cc6af107d03de3ce8b0281e706dc2d240dd855226f206dc3ed04da01bc3bc80d996922c8c4d240d7869e0fb41368539173e18bc4c8406f84da14e403740d399620d22068c6af0b9502de341868a811f1f441ee406b92fe09b429c877900de0ee2026c341185101261a08938804709642cd400b8d76015c047800b004618f40248167009a25fc035800b011e01242bf80bf12f901ae4c08503097e159c49e871d06862894390872f049a02dc4308b51096601aa05bc19d033e05044ce897d11e202fc3ba8583097612e405b8b65063e2c1405389bd07a631d2035c71318ca0ed42e28787117501360118a25009218f440d824f0016023c026857f017e25f2026c8610d5e238a024c1670d76008c02b800b144a18f402487d506be1924026897f10be0fb4035899d04da24b2035c24d103a25fc1f68a250e26135c0288095155a2af422f898880a30194293404d93021f543c087d7060101260118727049a0124028897f07da0d6c02682671329014635d80230016093402b81670c7a28942f181a5029225f45a888610d3e059c2e380510e26019426b852680a317ec2fa89ef14ca0c02026c017003e25c2024c97d00ae093435d800b00461c9c1ad808f0aee15ec38982530d5e1a7c0b38051144a18f43008065103a1584478806b009a0ea44ca8b0501a20ac41e484d70092295406d82e481a31c4c300806501a20f2c26b872c81a30f8c1ef83f5104101463898023144a18f4047869f0c02019435d8727049a015c0b3881d079e0f0c026806b09ae) (ReplayFast.packedGroup 6 0x1ce6888d1d12d210445a0842719f6341468c897f12fa36f406f86811b16170405f8d2f159632a4081403197222b4459f81910c3e25f44bf860119f61c4c003898106b623c40d88561197a37a46de82470e36102c0ef8073039e2c2c6ce802f01861f8c3d98d8b009a1944322893700ba34ec0a98a1b0b86037c0e2888f19522dfc018411f92fa0184003898106b623c460e85611bd236f44bb8b2101521c6c20581df0e76073c6ce8073161634ec061811f0d4e2e9208fcd8b17222b441288b3f03222b041238cfb17e606c465e8531009a24dc02e85c301be0a8c0c387f112e1030e05482470ac2218446988851142052410140bb92ee102c054824706b615840c182a9038a223c411896e80e70cc41fa867d01850186003898106b6135c2b0897d0fce25dc20581210a720fb44e9806105621dd41d080bb027101860b380071302048429c814d0242001c4c0897d0fce25dc08f81df064231e41b5806102ce25dc1ad833100e604940c1807f1555053655e87e712ee0c840f189e282732bc40658bb08243001c4c0897d0fce25dc0ef8c790662048409c80bb02ce01ca09cc00713020cc43f3897703be25f408f897f024231e4030816700e502ee3be87e712ee23c419886af0ba21d8c16a825f15ad01ce4bb81df0642102c054824706b6135c1988561024a0f341f1807301fe04e42bd896f05b204bc4d7883d08ce02ec0a68156827315841ad89770152102c39d8247066201cc5cc896e824b077c0658ac2824325dc0548247130215840c182a9104601cc2e7896e823f25dc1ad83310cfa039a08dc0cb0f51043645f84ad15f5039e1fa86f081bf344468e8969167633ec27c897e80c323c443088d311b2235449d82330d5e180438986bf1102221436e805f0df2089c17082d10eba2b243b1827510662f3202fc98106b610b40198bda80bb32f44be86e304a501461238507162d001e61e8167000d00a64bf8501025202845fe82ce800f2abc389897d09ae046c003802905621dd41a18b4915e609b41f682ef05ce276458b805d12fa00a408d834305621dd41f689d909ae09b45a480070e2621c436483a117de039c028855109fa18a40f189e280bb25dc353828f02e2036c06f834312fa0074010813b103a20f402e815100be018419f84fb117a0cf40c7839f0802049427b40df84da153431c40db8cc217ec319408192ee0fb413682ef15e62d241a1897d0a72035c06d806f0ef22e54330881d107a0e7c45e805d02a20cf419f805e80a3102c054834311e2297c1cb850112c61bbc18787ce80532abc389897d11e221c404086c916ce00a406f83110c3e014450a88df04122c24180875d08ae1e2c4b04051823625f406f83430c3e0c4400384d7155e1c4c438808104da0fb408f80510aa2249448f84fd0c5218e404a82f905c62a0450f82db0e6d0146040811b12fa037c30f83ed023e001c557887117222b444298b0b081a23fc48981b10d4e2e943f183410d4a32a42d78343154a00a40f988f116ce33f42eb84d70e2632f43648dbd1a22297c3e781b517e6043469d89d7171a170c4b281f50152028458f85990d6632c41298cc703ee0b8c0d4812f02f2010c09c880300a217ec2fa8b79036e04846ce815f1509014602882b70bd507de136854d0c7107d61a1812912c6140209cc61f0e261d5c3ae8737060217d4028412983ea25f208fc26d12fa135c4788b491312014c15482af0252115c15d875d05aa0c0206fc97d11e21abc5b3800702362abc389808101be0d0c08f855112fa1e4407e84570eba2b2208fc97d11e202044bb8b6710e202a43648a5f0f2204e206fc029000e046c04086c904da037c2a88abd0c52078c4f140df84da25dc054824712fa23c43578b6710e21a9c26b8a5f05ca1f3c0da8139128624f4153840b01ce1c6c1f683970f660a84347885510ae15a434180530a020b8c056868b1142221414e88c08053046c29c800707da2af40f182b4800f046c4be84d7155e1c4c43886c90d8624ac3008a5f05ca001c15887750efa2d2413f83ed0c3e037c4c88b17008615cc3f289710529001e43886c91256246449e894302360b9452f813312fa180436184d7155e1c4c3538b670d5e07cc1188ab301e22c5c003821b023e08c407888710d9224ac48c86010e2623c44408be3099e0c040e5860f0f01001e4bb80a908160c844ce836902f2001c0148b0e823725f44bf81f70efa046c4be897f03ee1df409984d7131209fc30f8b1710e21b244958a5f0d860d6c06f8970823730ac18040df8c3e1dd415884d70e261b2413482eb0d5e037c08d85d1137e1e0213fc27f18560c0213fc977081602a412388710d9224ac52f86c306b61cec4b841f790e21b244bf892b123224f44a18a5f026625f430086c309ae2abc3898b67046203c41ad8b1703ee09fc0f9897f0d5e2acc5b3887111d6223446c88330a6616a213fc11f0437285446f87ec823f0cc44c4897104d2119c08f811d02120bac3cb839483ef25fc11880f1162e0d6c36488711256297c36189770152102c39d898912e107d652989308187030c0ae413989fe115c18981f6824b0e6443f827f04f211fc23a80a7059e0aec092813903ea21620afca190a01039e1a180a9081621fc4ce856516ae091c0a386a702ce178c0d1804b09da138423f829102be086c073854709aa))) (q (q (ReplayFast.packedGroup 6 0x4160fd81fe81cf1034420407180e2001c4c088710d9216cc4a38b5907f901c60de80e700e1040e138829705a101c600383bf020601c4180410387ea09cc26b804105ce09bc00383bf12fa023c18040b78e4e187c05b40e792ee0cc413e8c1101cd03ee1fd838a81df218446a88e911a5037e2e1896681b7051c0cc40b78b8e198c32f40ad87da0d3c19283e109e502765908219183102064c0816d0a7e0272028c981069e14a2016c2490aa900a6214856504f2125c248400790be2abc003400b9b3a344414488b30b8236446d08747119214f42038c89089636c425a8dad1b5e04344614007800e00a44bf800b03ba00b2014c85f000e059400580290e26037c30f80510d9220a4386824d1542077401680ac80a300a430f80511612001c0b2800b09ce037c364871310521c3412681010f722a840d6899d12fa19041a188d11196304c27f831f0f8e2da414f40518602001c04080df03f60c5c100800b03ba051c0b280290c3e139c36487131052014447181a3015b0fb400382ad02ca24fc0b8828e810302041568006810325f4014861f01be1b24389870d0e5e1c3c003800b06f60c043ae88cf0e3a2344465857f14aa1f143e18be8809b091c33c4029809a00a4003834307da2c02026c97f0016001c0ee802d919e1ac4117402992ee0d0c205800b000e037c27386c90e2620a409e80a910fd002e016897f183a002c06f86c90e26001c156834307da276441480ad0cb61c3c386885f000e0ab44bf834307da2764262871304da036c53f884f0bae344467e8ca916161d644298ba5175a22d447f89130b2e2cfc0c889d70b8625945f9872f154a09343648165005e367469d8b9103621f8c4be8cbd009a32c40698d1d1a662d042138029098a25fc1568ae1010100a66f380b7163e31c40c386ab0606170420d8da5130a2a7447888d1118622cc6228cd50a9e0cb43e685a705c6105c01440b7849a25fc156864316fa2f14077881c815b001c156802d12fe25dc0e080df0d921c4c1a183ed13b21c34126816510521314005884f04da102c0548871096620f42808b6f0c7100b600386b10d5e0e4c617400b90be001c06f802f00161b2430f87130e1a196c05b897f07da0d0c2eb8cfd183a2c2c3ac8a57174a2eb445a8b3f03222b045f986a9154a0ab46ce8d3b1a222e440d887e3009a24dc2e1896512fa017468e8d331682109c056897d07da0d0c12682ad0c8619440e08b7d03be032c0778a1b0af2204c40e8a85005a23c40a083e70ad902b658f81871966241418185c101f61b2430f870f0e261c3439780ad0b76106c6d28db512e625f42bf8de7184636c43ba88c71b4236446c584bf127a0914428875d09fe0c043208b0881f70f9447883130eea15b43db84ff0eba1e4c08a8300810b1d645d688b50fea021408340b78c3e20dc58188210f261e2432084fe801725dc2058007055a002c4bf882b03821c4c06f86c9051a0d0c1f689d902ca25f401780fb10e202da07dc007055a25fc4bb840b1056032c066881315c2093c55f400b81be1804389800b12fa1dcc13f40b78eea23c4259834312ee02a4205870d10521ec441e86af0a022c141cb84570ada159c3e182b90d1e226c4528857051602da06fc00713020d6c218816a81872adc07d40bb844a3232056c61f045605fa03ecd1100f9019e0508067144101f620880611a3901ce688896912ca34742eb8cfb01a5018618c85a4809f2cdc33a8b34800f1a7c003403192ee02a42058476801725dc20580a9048e25745d982fd1435001e4be80070062002c15887750efa2bcc18082d501bd002e557897d11e2018401880730c3e09b41f6871309ae013c16982af0076268c17887c714aa1d741808b8316121c34005864109fd013e60e8b9115a201844be88f1006201cc35388a3167e064402781b1174a2abc58587e3009a24dc65e86e30c3e2a941368007130214e42eb8bf30e260d6c26b83310ac237a46de8d11015a367401780c3000e260419880ad005e36744be8b0b174a187c552826d0bae1c4c1ad88f109ae06c45c88561197a37a46de8d110c0202ec4c0835b0ac2060c1548aab00fa0f645ae80a700fe00bc1b581288177036c31986630cd2175469d80bb163e061c65982a3198e201c2d289651a3a34cc5a084270d0225cc2e089b1051236d46d28b131b1602fc6548c4514962de2061ccfd157a170c02e809512ca347469980c313020cc41548aab00fa0f6406a40c38c6602ec58f818705460c0c21284270d0234ec2e040bb92fa1c6c32287b2815b09b44c0835b08562d740ea836280e709b41f68007130214e41ad84d7066215844bb82470152102c19081df13a602ec5418073020a25bc280882316922ecc0008b09060101ce05482470ac20714056812f03aa269c236403180c22fcc4be8b9115a206c460e8cbd000e37a467d80310eea1df469d8ca901862a943538ba51146013c1808b3f05aa06444eb85c3155e2c2c3f1804d00ba32c4039800713020d6c44f40739b3a037c0ef8b1f18e21aac03940c382ce001c4c084d700c225dc123856106b602a4205873b0185037e4c0835b134e05aa061c9e712e100c667d806117e6001c4c0835b17222b440d88c1d197a37a408f8aa50d4e2e94451804f167e06440188b1f0a62013449b805d0b862abc5858187054634ec039889f1b39) (ReplayFast.packedGroup 6 0x25f418e897b00fe25dc04488370eea077c26b81330ee61abc0f98b6702ce21c41808ac90b262acc3ce88df11ae0b542fb87810cfe2a5c055817502f60b744af8bcf066a1d0c2b38943048e102c33b820303022b92044c77509ae04cc4bf854d04da0fb4230869f0d4e2d9c0b38989183e1e743cd840b06860d9c09c8abd035226bc25384a101120e7c17c809502f608ec4c582cd02b6301203fc31d12ee077c4bd82a100fe07745e7804c80ff0c744bb81df054220dc0b284d7026625ec4be8773072a262405e8877086210cc21a8813104a208c39a80a300fe0c744bb81df017a21dc150897b08620e5440982d502ca135c099898912fa1dcc3e98947070a06ec3a18623056a08543398269071a055a03fc40b064601fc61f809506061b5c2c98ac90b6e1c1431640bd863a25f44bb81df05421dcc4bd830112ee0c744be897b03be0a840b284d702660e544c488f107321b6431080bc873321c43e98947168e16240dd814911ee2e1425584ad0e6a091c10685b111dd0e5634f897a87171b643ef880887132f7c5f985ed0711092e276824a87132f945d5414b8ca6254c3b0877511e2234c05782e111be18940a5430d8bee16fc50f85eb061909d630f87270809030e68c8296806325dc12380a90062173c4b740bd92ee048c01880c3064602a420581650266091c41b897b05aa1f642fb82bf0e02204c5e185bf04b61ba43b68bb3017a0e641db82750a6d0e162c984f484eb26540bd827486f72604215853b0f46281443543798aca27ca1bbc493099a14121b9cb811475075e11d81d7138e2e821b7ca29131e059c0be434196161d6420682710caa2e4215ac1cd106e0d04546421b9b16065c59d8d19043606645a082b486db25ec30f865b131e059c03680b285a325ec30f84d7039a1b542418167007605d2108c00305a107c610881f086d72fcc62282db038a2dfa1b3c97f0686153449a8b95059d0bbe30f86b10602164c17743638da203e635880f886c325fc2a68091074a0d0c1b9422996fe2ccc11481f086bf135c0998167131108665ef8b2104310d564c080cb019a00cc4344353989e28e2128cbdf12720c5a10cc25117ce2fec10c8b7a856f0adc2d5434d92fe2bcc15040d5974604c43ff846480b31b2c4bc404589ae04cc136854d07da2afc57980d508c2011402c8812867f34446ce8d8b067d0d2e3e98ae881ab2afc57980d510250a864bf826d07da2afc1508812867f01f46828b41067e086a0c5c0c5031508f61f489e50c0e07c20bdc23d0e2e05ea1a0c5b70f121d242c942d184ae0b420fac9830e8e07d219fcd19056b1a746d68daf130612b445f817f15f60ad41e3433d87da0a8219dc133171504462ff846902221b920dfc1bf05b50cd648e8a2c8667013c3f8829685b72c2c4bb8b1f05b50cbe1ad80cd01961642196cb0b17d90c962a689c285a331145ef87a115b60b42118cd9d1a22362c118431d92f61a9c4bc4319997a25f40c88b8d04a608645bd43178bda100a18acd111a0a34645668a3114ea0ec445981bf05250bb60c682ec846301f46828d1904610c3e1518d0483ef344403e819703ed0c3648e89188607159c2b0874285eb052410642f39b3a362c5ef8b410d3a0a5c4c18adb04ae142462288b3146236443a38da102e206d41e38dad1b5e05a445f85ab0d260ada14bcd9d1b161a7464687a1159a36d46c88d8b1b3a1e8414b42ef8bee2eba175cd251a4e20c413fcd11197a25f4461827f081d0ba634a8db083ff22dc0cc8b4103fe1ff44b38acd05d107fe688807311662cec5188d9103fd0ba659d8a0284632cec5a0869d130607dc0bf8dad1b5e101c25688bf02d22bec11842e7831a2692172cdad16a611340f6c21503d90b6e5528be085a3323c2f68baa837b364c0de4141866a2ccc24a814084f709ec31a41ff837a07040ff419f984e067c549810c852732f44be829317c10ae60958aaa856f230c0e742b5846205a2153cacd146229d445588b2854325fc1a883bc853f260c32e429d8eb2165214bcda1036b06d454f42099a22175c10442919b5a16642248b48851f0b4c559420992ca08220fac17f03e90a3634e8db51192259c5668b3b1b2207046d08472851722e45664289875a0bd434d427f94ea2de213ecdbd119109ce6da85aa80eb0ccc03a4061949a01843508b3884cb2b344c18264848b2de45a9824484132cec10441e78e52079a0d6c4d70a2d069612381ad00961ab40d241ff82fe07fa0fac1f5078d09c60d88bd081f706c407d424592e611bc122424f8946298a122c16114c209141e3420994c20822122cb1b02bd08ce4c181b509363672118cacd119236443a341a39b22068a117ccbd12fa256c3cf89d68437065c68c8b3b031e08264b98b4102fe1a740ffc3c71b6a07d20fbcb3b168225cc34e817f1b6a101c0fac8c902d1073e4728db28383106c4ba41bd8836369a0dacb1312e9068e5898da68333347c69a41979a3a25a20c7cd1d1a69062e429891282ff379c4c341719bce23d20b4cde7095d05866f4898682bf37a4257415797362772006c00d103105460068168829b2fd44c04141832e062a09ec01510b500b62b1802c8063003c0184139972e25fa097c16112f101be037897e824b1cac4bb412186c2268206ec34d01b9047e299897a822b1a9c4bd410d81ce107a083c4c90a95)) (q (ReplayFast.packedGroup 6 0x2fcc6ce8d8b03960e4c2b08c1d068236f40c88be713ae2fec5bd8cb1156a201c34f8b91013634440398b3b0d4e2e9400587e30a2a142455f842319f600d4682807d1a322d0434e8cbd016a08ac10e82df0d260dac13240b5863a01fc01e806712fa25ec1c9869f004e026c00585151b16367469d8ca90bda30745f98bdf06822f9c5fd8b7b19622c2c3ac80c500ee064455a81b1172221c43538ba50fc61424211803500fa2d0434e8abf19f604cc29d8465031616bc4eb880700e62cec6888dbd11e22a9405a8b1f05b622cc18a827f053d02d62b081cb171e104c597814903b22282005c97d007a0c74033897b07261a9c5d28d8b004e34ec585875917be031403b8c1d032201fc654818b0b5e275c2f68bf306822f9c5fd8b7b19622ad4403869f013601cc59d8d11172236f42b0835b0662072c325853b03623674552852b04422c7c57b8509084600d4030807d16821a744c1883b1a0e090400580b51a320a7c67d82df0bae0a3465e859904ae103a05acd9d1b1609040058d9119f61d1c6d082e50961026e2b081cb135a135c09988f110e21d844a38589015e2d1c305814913e61b04233838705dd00b6274802c80cf009c01e897d063a161443888f10266135c4bd8bf10c3e2f3c1af86b10d5e0c044c7853b05a2019c3ae806d08ce313c17040918956119a03cc54d04da0fb423084ad0a9a038c62740679566236c15e402780fe32a4585875917be062c062809100ee16bc2f68bf312fa019c478887112fe09b42a6808919fa367401e831d00f2135c4bd861f183a0d040c88be713ae2fec2e18b7b01a6026c1588027155628ac09580bd08c1026e03c897f04da0d844388dbd07da15346c58b49052218e40988461071a34ec104805505f501e64bf834309ae01e2048c97f0a9a00f418e813912f6187c099899d06dd01e64bf83ed04da153404489fd05720f12033c07f055a0d3201ec31d12ee019c0268067007a25ec192897f085621dc4124067816a0c744bb81df007a135c099897b12fa024406780ff00f225dc20585150a3a146c2888439065e019c018407983ba005647880a9048e102c43b809b0152091c43b8015038e01e437d89cd15aa159c181821504d21b6418087d70eba06ec0bd409b8646026c2b383030db20c040fd87d7037623c443b87430eee164c000875d070e069c0bd409b813631545ab417b98d6229207fc8f1048e21dc09987d30ec2251c1948777146e06ec0a48511139a0e2c10a83010d4e06941c3838d08c1033e43b86d1129220945af864b0a2a10e433d4091863a25dc01e81df00fe32a4585875917be062c06280b5172210344f085af1b3a21dc26b813312fa362c4bf8cfd054202242a6826d068636f44d3813908c20d8460e819113ae170c0488cfd00fe32a4585875917be062c06280b5172210344f085af063a04cc4bf854d183a06444eb85c312fa25dc0ef82a111e2135c1368461007a02244d38dbd0bae25ec6ce887703622c846c58949022a18242f98ba50f5a12a417b8cb101a6108c01a89671a0a138c3f980cf1a223464379869d03ea364469d8b7281232fcc12380a90432034c048894706520e0c07f40919a7608241488091004e279a07fc1490405033e4a4881f07160c0205ac69f12f502464bf854d1b5e166425680910c0900f618e897b12ee2afc4bf803d009a2f3c21689770816077c099853b054a050c019824b08ca097c41181a7014a033c07f403d863a2afc4bf80b5007a075c60e8b91036a33ec03f8ca91a7605ec65e41dd82ce279a0ebc69f12f506d64bb80a90ff6091c0ef864b18b600cc4ff815a807b34ec01e8dbd016a2afc67d807f19522c2c18e897b12fa25fc4bb8bcf01e21a7c4a48871026614ec232860911e217cc3d6811518b609a43688b271232247449182a50c96077c26b81671b162f7c4518be70eb203144f081b116422e943fa8251031630742cb8b910e7224dc1a38cb3156a201c68880d3032e108c01a807d0fe636745a0869d130600cc29d81330676307c50087290ea606d46228cbc836b34446c588b30482002c3a7857b0512230a01ec871129204cc18e897b157e25fc5e789770d3e192c0ef8033054a1b445af84d702ca0ab401e857f183e137c2748a7d03d502d618e8977036a013455f897b12fe2f3c18e897b036a25dc09986d1129602d426b846304c6077c0a1803306ca0aec4118083035a091c01541b5957e25fc3e9831d12ee25f44bd81df09ae04cc3b0894710e20ca40dd814908c6098c1c3873513ea0aec16a830082f73444585831d12fa2fcc10c8cb1198e05ec6828d191b161d645ef80c5081a27840c8818b0b5e275c2e18073171a01f43f985ed1b3a2c844bb8b410d3a0ccc4c1841511120bcc5d5821d0303089462288b3048236443a38da102e206d41e38b5302d229d415b417b964206dc01a8b2d082a0e220adc9770816098c1348823034e1cc20abc257045a2cca03fc07f12fa25ec18e86b10c3e055c41b877509ae04cc0b388710ee60c442c9815b02ae1ac43b988710d3e164c0b381230602187c41b84d702660b542fb87d90f0216fc0ac863b14020dca0adcb670602285446f830c82af135c099897f0a9a09b4230816712f6187c34f80bd89ae04cc4c4897f04da153409c8abd0c7226741cf83a313c612841b781d6811325fc136833c80ff) (ReplayFast.packedGroup 6 0x30fc10b83d308022dc40ed805a80c3158426b89e7003e15ec5028331054a04cc29d89a7001a00ec4ff897102f209a447d84a508ce2d2c0848401064d007e00f89f313a230da006c4d7134e2aac01d8179030a2654006826907963084233404580760bc2018c00b176900ae1348090802b0c740b38b0b0eb22f7c062803d172210344f0831d12fa002c4c08015008a30740c8874b17ce06c44bd861f0e4e00c41bd835b0af60d7c030850d005610e443b88f1054a192c0ef840b1046269c0d380a503260e5c18f83a905c21ab4036402b95ee300449b8275163e23c42bf802b1a7610e443b8dbd1b3a34441528aa509ae04cc29d8d8b0d621a9c5d281550dfa32cc55a880700ca26042bf8dbd0af60d7c1bd88f11b3a3444152897b09ae04cc29d8d8b0076265c0bc8a01004a1b344b2877d0eba2cec170807919f6091439f806302520e5c02b83d3001901964d382d506021d74170807919f60d240cb8b3b00ca09141d88025191a149c3318043016621d2032c7410e7e018c135406191e21c9c30f89810c9604cc29d852308ca01942b38a010d621b34439875d0be618244ab82e10e6e05243738c4f13ea0d740ef81a6808b002c5da402b854a192c26b808900ce01ac0154031930225ec393861f1096185405b803104ea0e3c358866503ce01842bf807310ee10e42158b550296289c0224073930225ec55f807312fd018642581e713020d6c30a884b071e199439386b104ea02dc30f89810a761484292899310ee10c421c856702960116022861510960624057824e808b25fc044858d00cd00c64c0864b026614ec0ef8061140a0d7c03e842b0932050c55d81b9057500ae53d8c7a802b002c4c0831d12ee01144bb800b1302192c18e802b03be005403a84390a1a208c0d3803080eb002c4c0853b0ac2148a036c4d70266279c2938c4f08ce0b2416c83e2802b002c4c0897706b60052032c1330a7601b406a8c5a80570c740058981007a25dc32584d7026614ec15281df00ca28142bd802b0856050c54c84650576208c04181ad132a00fc0258997046a1254088807480570c740058981007a25dc4be813303be0194502864b09ae23c403e8331048e0aec41180830146084c268819502b600ac0a4835308cd01f6478876112f6077c033864b09ae04cc309807310ee10e44d382e11046020c356830113ce0a1404740738c26316c137808f0601019e26b897f011209b44af4065801625dc030c98106b60052022c1df0da900f634f897a806b0af42e88540802b260429d8521087210dc110400b807a005418e800b170e34ec585875917be062c03f8ca9183a165c062834113c206444eb832519f6170c26b81b117222f9c4bd861f154a362c21685ed028e159401a84d7026625ec30f86d1131e1ac4357899715660c2401d81590e6a2a641b6403597e601345fd8af716f6142401a81cd0e6a07240b1803b008a05d405089ed040500d61928cfb195232c421180351a0a013458f8bf30aca051c3ac8bdf031630742cb89d70b86362c1bc8045014e081c0308dbd064a33ec65480d30bda1d645ef818b183a165c4eb85c302662e444bd849b1b161a9c41d81ff0a7610ac0b3825c80c3135c2148b07145d011650c8b7f195232c421180351a0a034c21684d7093629ec4f382cf04d200a465e84451b7a31140ff4027865a2f9200ac97f064a002e18e806712f6135c0d8813312fa009c69d807f19522c2c3ac8bdf0316031403b85af0bda2fcc6ce8d8b001601146de80cf1a2230741a0869f0d4e06445f38b91174a275c5fd87e316f614246588423156a201c01a807300c22cec10d833f1a0e33ec16d8abf0412077c00a80fe808b25ec34f8b91008a32f403385ed183a2fcc5ef831d06822f9c5fd8b7b12f606c458582a30a121f8c3538ba4808b0c74033897b004e34ec03f8ca90bda019460e8bf317be0d045f38bfb16f632c404d8b0b0eb2031403b8191156a01f45a08d8b055a011467d818b0b5e275c2e180731676002c26b869f097a279c6888d051a320a5c10e8b91036232f405c85090fc61a9c5d2406580160c74033897b09ae06c4099897d004e34ec03f8ca916161d645ef818b018a01dc2d785ed17e636746c58c1d068206445f389d717f62dec6588ab5100e1a7c5c88103063a009c033897b0d3e2e4403f8ca916161d645ef818b018a01dc2d78c1d0322275c2f68bf306822f9c5fd8b7b19622ad4403800b036234ec6c582ad02460594583804519f6026c6888073167602d40328af70a1204ac2118035043a01f468280c282570c74033897b183a06c45ef80270d3e2e44585812300fe059405a806515ee14246c58d3b0eb2031403b81911952062c2d789d70bda2fcc1a08be717f62dec6588ab5100e026c0398b3b055a011467d8b07001632f415180b8820736f43538ba50fc61424211803500c2033c6888073046207dc10d8cfb1b5e341c03c80ff997a0842067c13310e21d844a387d3015e1cf41a5838b0dae0c042e88707070e150438580ff14b9030e5a080c2817334446ce8d8b00fa34145a08d190d3a0a5c4c18180816b135c0098263086602e4159409b807a25f4013897b001623c4438884b0ec2251c3e980af0c161cf41c586d70ba2040a005c31d00ce25ec01e81b112fa009c69d807f19522c2c3ac8bdf0316031403b85af0bda)))) (q (q (q (ReplayFast.packedGroup 6 0xfb438980e7015e00bc279823301ae045c17187550e6d02be136834f16ba10ac5b6818308f626a2011c5f512fa1d842f781fd1022205401189aa815b077c04040638d6202ba02ac71301ee03f2028c067006a0d3c10e897b12fa23c43b0805106fa0ac40c18055006a01441be8183055e0ac410e897d0ec223c4033897b00c6251c0aa81f30b0e110a031c0630f660c4c00881d30261015629c8b3d11a6137429c826d06fa0ac42e9813101b60044017860280a30874033803512f625dc05a833109ae25f442581f90ec223c41f68051085600bc05687b309e615b43be80d100a902d630f897d11e21c4c36485a302aa1c342e88101021d02be36480b4811f25f40fc83bf0459019e4bd86a712f1004600880cb0b9900d64bd86b112f608740b5822b044225fc309861712a61afc300871312fa23c43b080c30d5e1a7c1808bd70946174401a808f11a609bc033883310721fa42f2802f015e200c26c86f511ce1b742ed813480cf17944bd821d12fa030c3b088f112a625fc3008713005e02bc3d984571006210c31582990536019c102422192fe184c35782210ba225f2115c6a712f1061e5f98b910362061a042cbf3010905ae4bd86b1045608bc0b5897b03be0cc4357897b043a2b2400082bb01b600bc0ea416b92f608bc115821d02d61b145c1800103be0cc415d80db005e07520b5c231140a25ec117822b043a25fc2d987130e1a1abc08081df03aa269c0b541d58ac225f43b088f105aa075430b85d1146e203c3d94231845608d40c18230846b08744bd897f0b662ed2119c57112f908c619785b4845f25ec353897884570d6c4bd821d12fe25f44bb861f11e208ac2d9822f021e227c017422f92ee25fc4be83bf0d5e1742116c3db0d5e0af2115c6a305fd088635786e10579008e01187b504ee09ea031c063005d08764bd80070d4e25e20eecc7d14c2077210dc42702bd08262b38794809f2cdc59a866f009e23c443082270fee2eec18d831f0ace2a220c0c25904ae29ac171892082fb32f44be817d03021e7c53b41ff997a25f464281fe83df0ac43ba81ee80ab01544d1852c83df2d2406c838d1421026e2eb8acd013608240d38d8b05d207ba071c25701c62dfa0eecb411a32109c566815f83ba057a10acacd084e06ee2dc898302fe0f1c0b481ad165206ea0dfcc150339057e6c5815e82f705ec5b08188834729d41d881bf1165058610b822b0429057e0d1823302c2057c1e34219997a0c3a10bccfb12fe2b343af821483db36740f64215997a0a9c4be42118ba20fca0afc15f035a06ec24d8d9d14e108262eb8acd14e2344467e809b00ba22cc0e780b3093a1a740f7c983037607ba0ffc0f30f3e05e20fdc1510f3e05d20fbc5d702f507d60998989088907be0cf8197078d07b60d381bb032e101c0cf86951b6107ae2eb80de83cf2d0403081dc83b725e45d281da83bb16e44c18161078e057c34a81ac83b706c417b41d992f60d8c4c040138d4e25ea007c00f0026111a0ebc75904e20a720e4c30b1b261efa0b8cdb702e106ee6db827c836f36dc2d541b59b6a05c20d6cdb504f9069e6c98da0834b32cc55a419f9b7a322a0b0cdbd02c105fe6de817e832f36f447041958f56065a0c4c4b7032d06162e1819683031eac4b2417d896e25920bdc4b712cd05e644c85a482eb22646834151836e341a018c03112fd00d630b8034814b054405241638d3e25ea0adc38b130105665f2884c82af09d44bb41558d5e25ea090c00f0241054606786bc823b25ec309811c82971064117414783221d2c117413d83be04f409fc1df02360aea098caab06f9018e06d806282571e4c3c6862c82532b8c0c1811680371ac400d411d860225ea088c1df0222144c08d844082232ea409e803282131c5c30f83070d9a120a041c24b03be0a940a1855d10460aec019808302a2064c1d781090a5e121423f8aea821307940f0817c8207138419b837681ef20dc07b40ff87b60bba045cbfd124100c604581c9006103ee4c087dd10da245a073c2af15e503562178ae2819f03ec14e40bd8266135c4bf854d04da10b404483ed02720d8453d8bfd133a02f44f3813e818721240f340b98d0a254c45788f110c2229a051c979174a028a05bc48d091621ea05ac9290d5e277a059cd110bae2982053cb0b12ee2c7c5528888804f2e940138978814b06c461240a383622bd204dcd11046d01e64c08079101102464c086af0d62218c49387731566245201ec13b007901fe0998a1903da152203ec981128e218c49387d3122d01e6522865880eb09640ab407389da0b2a036c7dd08b901ae3ba86ec80cf19ac2fc40658d5e2b22031c4410a3d0116022897a80c322dc5a2405b8bae138a022c613060100f60968a90806307bc1ba889d06e100ae4bb87270c3e2c3448d8c3a803f2184478874c802f22bc59840159722039c5ef819f0951003600b801e8017002c4c081cb063a002c4c0803d0062281400a853b1122016c4be831d0016260401e8015050e23c40188a050a7622440ca81670ac215ec5028331054a135c099853b13ce00ac4e889f3001a029c510867304d223ec233849f0212181c200839c8057158419882a509ae04cc29d897104d223ec252802b08ce28e424f811d029208f426889a71556011202dc1670ac215ec50284d70266279c03080a71442) (ReplayFast.packedGroup 6 0x2b3402a8c1d081d000e0018023001602fc4be40679682086a001cc1d0046002c001898112f601444bf892700ce091c054808f195234ec0268d9d00de303426b8080811f04ec1098203039a28ca040c69f02ce279a037ccfb0046002c4bf86b71a222c2c3ac8bdf018a01dc0c585af0bda2fcc0428a4f0806275c5bd80d3030a1a7c5c88a611682109c0dd8acd1a3206fc5d586a70145019e0018ca91a7625ec0118977163e2f7c5858bf300ce2a940ac869f183a01440d88b9119f6008c005897f0d6e3444585875917be031403b818b0b5e17b45f98085149e100c4eb89bb01a606145528695175606fc68c818f006a2d0421381c102fe0f1c0b481ad037a01bc5c88aa5004617b45f98bdf1616004c41d406f9166230c6928d27106209fc0098ba480cf2c2c57b8081065900d667d8160800732a467d897f12f6000c3fe803500ce01ba042cb0b081a075c040cb910d2e2e92037cb0b0eb2008c5ef80c500ee062c2d78bf30bda014403789d7183a1a7c5c8840d149e2dec06980df197a29dc12381cb1a7615844ff800d16fe31f42718b41084e014c56688b7188a2eac35380a280df30740c84067806a000c4bd8ca9183a33ec585875900462f7c0628077031616bc2f68bf312ee2a9458f80cf149e100c4eb897f0ffa019c06980df1a761a7c5c880a7175606fc2718b41084e014c56688b70d4e20ea033cbdf161625dc5528b1f019e293c2f68c1d16f5019668c8427159a014a01ac97f0006008c005897b135a25f4012cae70db2082a002c023001603fc4be400392f6008c0e58b0b0eb22f7c0628077031632a42d78cfb12fe01442f68bf300162184688856106b6003401282470c360c840268b8f038a2f4c0018257183a052418f819113ae25f447880350046002c4bf8927135a2184478869f11422bf42f3826f000a1a9c35687b0806b22844578693121e1a7c5c8840d149e2dec0378cbc804b33ec6888ca916161d640118bdf018a01dc0c585af0bda2fcc58f8977154a033c527840313ae019401389bb01a606145d2802512f634ec028869f183a2e440c3883b037e22dc459818f006a28c4033406f9a762e342378a611682109c640805280cf109c02940658d4e25ea029c15f050e3672012c05103961584006897b1a76014c032850b0aee15ec60e8d1119f632a401185ed16161d645ef80c500ee2fcc58f8977154a033c5278403004e26ec0698bab037e34640c7818b0b5e275c0c28b41084e2e944bf805100161a5465e869f172206c402c88b3146207040318d251a4e0ec4012883104fe06f409981ad03e2065c1d683c7033e36c40d38d9d02062702032c05312f632a467d8d1116161d640118bdf018a01dc0c585af0bda2fcc58f8977154a033c527840313ae009c4dd80d3030a2e941ad8d3b12fe0144005869f172206c45e381bf1a32063c5a08427183a20ec4598a3100aa0bac46140638046002c34a81c100a206c44bb8aa5163e17b45f98bdf1616230c0de81ad032e0f1c0cf8db1034e07246ce8a1916fd0166654883b0d3e2e4202ac695038206f404c81ec80a71a9c4bd405192f21a9c4bd404399f625fc5858977163e2a9461c40359a221bcc0d1849c805f2d6c08b402392f6008c4c0821d0d9203e2011c035004625ec021897d069e0fb402c826d00aa0144192802e80a3008c01a8a4912ee25ec02182fd12fa016431086230c2e0874478876109ae0fb41a7826d00aa0c04100877d11a6077c29c85d300020aec5c980510f22014c19282e1157e144c04b8c4f0266118202ac4d711e225ec31186210c2e087435780650d3e17441ed88d300de1ab444281f50335010e01183f712f61c944bc8101006a0d3c1f6821d0e26010c35786b117ae1fe404a812b12fa23c44cf4043843a25f43b088f109ae00d429c826d12f6008c35883f70e4a25e4524897703be04044a9834f0dd60cc40288055149225dc10e897b00c6010a02ac08f015e2d5443b88730c2e02c444982d51556045a028c37d026213cc189801080871bac430821d12fa02045aa402392f6008c31080350c3e25dc10e80670c4603c41a7833103be1abc180800113520aec5ae802f03a9008e26b80350a720144033834f043a25ec389897d11e202140ef86b10046023c057802f008601543ba88d3146a185c3c68793176d010e4bd8067006a135c011808503be014404780af005e1ac4357897d0662087402181d51555010e0ef84d70a720d3c1f68991008602b45ee81170a1a144c4d3813b09a502b635886af04da128c58187eb07ba0c0416a8c60811f25f447884d70a7209b41a783ed043a25ec38985b30d9221c428a806f0ef21c340f78ad30202234c51a80fd00a5008e01a8067010a0cc4011816d1555008e4bd821d006a019c4be80850d5a018c05f80ad0d3e135c1a783ed011e25ec4be88610d6223c410e871307b60c045c18022811f1fe408b81e3135d02160338035069e307410e897b0e262c2c4bb8b1f154a1a9c05a8ba5010a1abc34f86ad018632f45858c1d12f608743538ba500ce2a940c38759019e2cfc0c886e303fe2b0449b80b512fa135c01a853904da0d3c1f68d3b017e023c6548cfd0ff201bc10c81eb00b62d044b680d1188a2dfc0f189ae81a3079c6ce8b5d085604a2061c0c3126600bc080815316b9030e4be884b03f223c426b826d069e)) (q (ReplayFast.packedGroup 6 0x2214140800e80eb058c03a402f89ae00ba040c143027901d6001806312fe0fb41a18bfd12f60454576897906be2482031c0230016249c00189ad108e25ea00ac015004625f400588f110c21fbc022806312fd01be04586ad1089005600a869f12f5018634f897a80a325dc30f8282802b00544c0897700a23674001831d12f6187c5e780bc802b34ec0308b0b12ee2a9458f802317be2e440868d1100a236743ac80c5019e27840058861031625f465e88f112f61fbc18b8ca902962e343538c1d0952076c00a81ff031200d4032c0e700bd00d60118bdf161625dc5528b1f021a1d6406280cf13c20c5c65e8b8d03fe344467d82191a3200d40cc8b41084e014a030c00312920d6c011800b10c201844d6890b12fe29641f6808b06be0c72030c35b0046002c18e80610aa2249c4bf83ed0116059c26b89e680c3000c423897a80a325f402880610046002c03280bf00c50196001802300160f6c08e406192fe01160018023001625f41ed804480a325f403080510046002c035806387da135c5a4836680a301440018bcf12f50186028800312fe2f3c4bd401596162e4457b8023163e25dc5528015190a1a9c0ed40599a3206645a0842702be0156566835f18190146011800b00a223744be88f112ee000c430897b11a61df4084405180462f7c18e8b0b17222bdc3ac80c5163e25dc55280cf13c2043418b8cbd12fa002c0358ca9171a062c0a58d11000634ec4bd8c1d0d4e02940ed8a7703fe062402a880b00a2175c29f83ed01662d04213815f159a34640ba8c4504da038a02ac35b12fe14fc1f6835f0115014667d82191a32066401a8066809734442eb817c80072e1c00140098d3e25ea001c0230016000c05f897c800b34ec02d8b411a22175c0ca8064800725f40118051000a02a400183430012077c0b6824707da002c02581c70e6a2aac130805500ea25ea02ac345074a135c06c813b007a080c227837f1379012e028800500060d0c4bd816d048e0fb44ff804b001201d44bd404b84ce09b42a683610272135c1b3899501b2012c55586a7025d00964c08861128e056c47886af11a607cc1808587029a222c5774013848e096412b822516fe1d9c10682df13d10026002805100060024152834f0a7e072c0b683ed03a624342ce813f155615ec13082e6801325f402880050006004c028802312f6072c001816d048e002c4d680250642074c4ff83690a0204c435386ad00121ec2009c2a5069e072c0b6824707da15840e9890d04ce30dc09f8131155600fc130857b05d90016001802317be2fcc5858b91081a293c2f680a7137632a43ac80c500ee100c0028cfd01a601440d88977154a2c7c009897b0d4e2e9462f81bf00b6062c20c89d703d634ec5a0842700aa018460e805880ab01444bd89810c3e06ec05e8d9c802725f4011800317be2fcc5858b91081a293c2f680a7137632a43ac80c500ee100c0028cfd01a625ec4bb8aa5163e062c20c89d71a760204001802317be2fcc5858b91081a293c2f680a7137632a43ac80c500ee100c0028cfd01a601440318c1d175606fc02d818b0832275c0f58d3b1682109c58f8977154a25ec30f8013107601845d2884b0a7e0d3c0d883ed0bae099c037805511861ebc65e405580460144001834f12f6187c005886100aa02f426b81330a2a2e245a34081983a2eac0df81eb00b62d04213805300c21a9c41d406f84ae06044b8824d148d018e65e802317be2fcc5858b91081a293c2f680a7137632a43ac80c500ee100c0028cfd01a6000c059818b0832275c68881851a762d0421385d7039614fc2ab8977154a2c7c02881b112f61a9c5d28c5f037e307468c883b159a22cc031400592f60204002806f0046072c001853f0aae32a401185ed16161d645ef80c500ee2fcc5c8840d149e100c05389bb150e000c60e8bab182a05e40c5841913ae05ec3fe805112f625dc30f8aa5163e06c469d800b12fa32f40fc83db10961a9c3578301174a20ec25185f702ea28f402d87071682291c213805316f20a2a040c97d00eb2604011800b124e218435786b11566195c36c8074800b25ec4bb800500df008c0018ca90bda2c2c3ac8bdf018a01dc5f98b91081a293c20180a713762a1c4bb8aa5163e062c20c89d712f634ec68885d7010226b400185d71a2232a401185ed16161d645ef80c500ee2fcc5c8840d149e100c05389bb150e01444bd8977154a2c7c0c5841913ae06c469d800b12fa32f40be86a70d5e2e9462f81ff01662d04213806f0a2a1fec03a82d51556000c2eb8d3b1a22008c5ef8b91161601440d88977154a2c7c5f985ed12f626b44be86a7174a317c654840d149e029c4dd8cbd0eb2031403b8403150e07fc0598b41031610644eb817d084e01bc2bd856103960a941f685f70c4e02ac510818d026d020660e8bab182a05e40bd80b31682109c0298acd1a3205d4353883a80eb0844180406f80462f7c5c88b0b00a206c44bb8aa5163e2fcc2f68ba518be32a42068a4f014e26ec53b80030bae158468881cb0a7e155c152834f12f634ec005806f00462f7c5858051036225dc5528b1f17e617b45d28c5f1952103452780a7137629dc00185d70ac234440e5853f0aae187c005824d048609244e88c1d00b205d468c8acd00aa103c5bc80750cc2053c103406f8ce22dfc62281511a32) (ReplayFast.packedGroup 6 0x2c001800512f625fc4058cfb17be2c2c3ac80c5001221844be88f10562234c46e8b91081a30744f08147054a0c740d88c65195213741ad840b1a2232f41548d3b002215ec35386ad174a020c08587e31b3a243c024800f063229dc530801700ce159c566806918fd0046011800b000600144bd897f10162184004897d11e20ac4469835b08160c7415783cd00220252002c31d12ee00144c0801512f600bc3568021868600244be88f100460c744fb82b10006002c4308bcf15da008200ac005000625fc5e7897a800b2c2c3ac802317be03144bb8aa5163e033c4f0800912fa23c418e8cbd1a760ac4001800b10c2005401a897b183a01844698c6502ae06440a38b91195204345c68c27009629dc02283cf0d4e1ab40ed884503fe02cc5a0842700a60b8c535800480a714fc1ad800905520abc019831d197a25f44fb8d3b0a02014c2ae8ba9090e0e6a029cd9d00aa07ec6228cd30586038a022c015006a0d6c2cf40358046005429f835b12ee00244be88f1063a27dc1588003001621844bd880b005e01bc469402191a6211404540159a22008c5ef8b0b0eb203140048977154a2c7c06789e1183a051c67d819112fa01845c88af7063a06c4007805d030a002c15888f112f6319465480151a761a9c0ed8034802b25fc01180030016202c4bd4009800600544c0800912f61b4407c40099a22014c0108b7d12f6000c00a89810046002c4058cfd0bae3074585875917be0314042874b13c206440048ad9022a2e940b18b910fc6003c49b890f008a00bc5908aed0196033469d897d197a017405f80b319522d042138a7700b225f4585821918fa2cb417b40599a322b340dd8d9d04da135c06a405392ee00544c08009008a00bc4bd4045822a25e2010c015000625fc5e7897a803b017453b818518fa34640cc86f3042900664bc8021003a00645118073016d007e01080190396007a017c61f00420074001812d132a0dba00fc2470ac202a44844015808a25f4011800b003e00541be8003063a077c5be8111019600bc0cd88b104da240a017c009003e005418e840b069e00640174045802a008c5ef8b0b0eb203144bd801f06fa021460e89e1028e32f44be800b017e32a40048ad911e21a7c5c880030d4e2e943f1800f14ee06445c6880b19fa01740fb831d025a03c400e8021132a0dbc59085150a3215dc2bd834f07da14fc69d82e30102367411387ad03b6067402d8b41084e0114278814913ea30b44de83810689011667e8a77033a175c69d80231a22346456685b9013604e462283a3045100564be897b063a002400f8019002a0d6c205802f8396091c2b080a90276083a00fc0610046000c18e897b12ee187c004801d00422654096836f005e0b8c4be815714d632f400580bf19522c2c3ac8bdf018a2a9458f80cf13c22b645c88af7021a0c5c60e800f0dc629dc393800500ca007a002c0f30046002c05f8ca916161d645ef818b018a033c4f085af12b6307435381db188a07ec002402f80c225ec4bf800917220114171800312fa055c5358cfb197a008c00580bf19522f7c5858977154a2c7c0678ad9183a2bdc0078a7718fa1d6406289e1021a0c5c02e8d111a3206644bf818b0b5e256c371817b1a762d04213880b0d4e076c10b8052801f012461340098012008c03a898112f6003c005897d00d600bc00dc0030046006c00540158046002c001801b12fd003e03a89810ac20164001897d00ea26041ad80230016005418e800f0222013c6ce897b07da2df4585875917be03145c8840d13c230740c88cbd017e32a45c6814703621a9c5d287e3009221bc0258a7711e2102c69d886113a601a407980b31682109c02a8151188a076c59080ed072e09b426b80d880b332f403a8981002a25ec011800b12fa02fc6548bdf063a06c400780030d4e2e445858ba50fc61034024886f14ee15ec0ef88f10eb2031460e89e1028e0d6c2058d11054a34ec430897f19f60c640c2805911a61df4356830105aa02640018075002a25ec011800b10c225f402c86af11e2234c3be8ac90efe1b3404b897f0ef634445ef8b0b0eb2031460e8b91081a27840a38cfb063a06c43538ba50fc6012405f8ca90632061465e886f14ee077c69d8941129e1d4c63e8d1903322d04213805500be367204cc0170aba050c04183910132048404f815d05b20b5c1d7852680ab344468c8199168201540af409982860e4404f80eb01d20ebc2f140599a22008c5ef8b0b0eb2031403a8981183a2e4420689e1028e33ec18e81b1000625ec005897d0d4e2e943f18049017e32a418c818512fe32f44378a771a76218426e80a50046002c26e8d1117be2c2c3ac80c500ea260400a8c1d172210344f0814719f60c740d8800312f625f43538ba50fc6012405f8ca90632061465e886f14ee23c41ad840b1a7621842b380991b3a01a463e8058814b005c2ae8098802f34446ce801715f60ecc0ee4069844a2dfc16f81b300d1026618e807513020d6c00a80990326074416381b904f2121c29781e103ca0b3c4ca803f02e5026603a8981002a0c740ef8143081602a41c8400f804601d44c08015001625f418e81df11e20d6c205800310c216d40088355134e135c131800f182e22c426d409792f61c7c388870c812b26041ad80230016218404a89810ace269c182409586aa))) (q (q (ReplayFast.packedGroup 6 0xfb41568b4f12f21534099879913460224380404b8016009c002807500de012c1804079969e25e4002824d022501de005800500d225fc5a7897900060ab41f6807712f61a7c58384cb11f211c401e83430a9a022a03bcb4f12f205940014023803e008a03ac01f09dd008600f8020806b007c01a4047803e011a039c01f01f5012e00f804a80e3007c03c406f803e056a024c01f009101b600f8104808b007c0224043803e010a015c01f005501ae00f8a3e80d3007c35b4067803e2012019c01f006500be00f802e803b007c00e4029803e00a2032c01f0a69009e00f802680c7007c5a14025803e0092030c01f03b2001202fc08d00bd017602e897900061a7c55740239686008a02fc13304722d34497405d8d4e25ea02dc12d0f05001e0b2800680b32c64005405592fe0d0c1fe800280a708e40938b1080a308e40b28041099605da027c56114662602015c02b0c31003e00786d280130024008404d86562602025c06d130101262af8980808f2d1c4c0404586222602021c91b130100d63b98980806710844c0402f95662602015c879130100a63ef8980804f218c4c040258dae2602011c9810db21f6414a4021800a01f4005401f8726000c00f8b87155d007e4bd86a712f1001e0058239000d00762c9898080370d6412d40198cd2038200ac0c90029005e1fa82bb155600e439640138026004200ac2c102de011a005c0110015004e038897a802325ec0088981000a1b2407c40118726000a007c2390082281a004c97b00e21a9c4bc4007898e04cc03d88f6800b25f400a831d001e077c0018b070152102c004897b000e002c00289810da2130c4a48863055a202c417897f0aa20fb40b6808b13b2051401e801111621bac2f0400f92f61a7c007800912f625dc39380051302187c18e800700161b44261894910c6004600184cb160e25fc1f68a5914021c54045400f801225ec0028bce8013005418e8003160e003c00482230152091c1f682ad002225ec18e8007001e000c2658b0700120ab40268005130202a4205824707da0d0c0058863124e023c28089450d9e2c142b38303039a23c40488a4114a20bd2008c4b90ff630b406e834506fe282a004c155002a0c740078003005a2c1c2658165020e004469d800f183a17b45f9897b063a001c5ef8341149e2dec5858759018a01dc0c88cbd0dc606c45c88af70a1207fc0598b410316106449b804b084e0022008c3ed04da153409983670c52307c4e5803c801325ec18e8007001600144c08927183a17b45f98bdf0682293c5bd81b116162e4457b8509190a003c0018b070bae34ec688800912f6001c0058005012232a460e8bdf16162e444bb8aa5163e17b45f986a7107500260fd8d19159a00246ce82ab002601fa004c97b063a001c0058005012232a40078003020e06c40b284cb172225dc5528b1f07da00b42f68bf317be34ec60e8d11161616e4136854d0266002460f80110d4e25ea008cba50022103a009c981039a1cd4147829480230ce4599821f01c5003e0088015063a25ec003800b048e02a4002898112fe249c0478d1116161d645ef80c500ee062c60e8191083217b45f9800f174a075c5278b7b126e33ec02e8185197a01346ce88631a76000c5c88b070362028c6068bab14c208645a08d19084e2b342dc88f10122002465488c31166311404e8cd319aa153c00983110f9a07343a1811f127a16a438187188023004400ac69f12f500464bd831d000e25fc0058005002202446544011863a000c0b284cb0266307c4bd800700161a5469d8c1d0bda2fcc5ef8b0b001e2e940eb8a4f16f6009c5d58cfb04321d640628077032206941298d111a3206645a0818b083224dc0c2842712ee2a940d88b1f17220a4c4598a3103822c1c65e802d055a0014008897f118602ec0214011837a06d400483c71b3a05a401489fb0aca286413982cf0af230346d881c906720eac0a0400f8d4e25ea004c1a7130605c41e38169036e36c40e786951b1500161c9800380120ac4011800b12fa0014001802512f5000e004802300160ac44be88f1063a003c15482af006621844698003002a046c09f8a7b0286004200ac97d12f6001400d897e800700241548023055e00cc007800512fa23c418e82b10006002c430806312f6234c357897f0da207cc09f814313be220c0cd400f801225f4002802300160ac400b800f12fe008c29f800905520abc019897d12ee0ac44788005021e171c3b0800312a60c744fb800b10c22ff43b2801512f6055c5dd89ef1752229c56389950d5a068200bc02512f50056004800512ee07e44be82b10006008c005886112f620b407786af0055003e004802312fa25dc15888f1000a043c2e3884b03f2000c30a8761001602e44a9886109d6205c2518687114e22b4028897a800b00244be88f100460c7465e8d3b0562000c005886116161d645ef80c5031634440028015000a0c7400f800e802b260404289d500d6234c4f08ca909ba16bc0b3801512fe33f42eb8343002e0b8c09686ff058a25ec60e8115183e08ec4ad802f032200645908d9d009e12a400e401780060c7400a897f02ce00844bd4015979e25ea007c02300120c74005886112fa23c4158800511a60aa41578033001e046c53d88450a020c82008c9a7110a07a4104885c801f001418e801f0046) (ReplayFast.packedGroup 4 0x25e40b2805b00a22c1c2a28920802b1a7c4bd401380aa00441ab897e8023000c4bf83f100aa002c4bc80110d3e25ea008c0530ede2c1c063812d0051002e353897a800f000c009805f000d0016001801512a9000e0088979001625dc0ef8003004e12f425c84b30afa15e4010897f07da00140b682470ff620f43d882bb08aa098406e892d01ca0b3c1e083bb12b20524247897d003e0132014c5010689009e001800b12ee0084111897e80231a9c4bd400b8016001403a8011039a00ac038897b00520c02008c97b0022154450b806a80230014001897b055a132c005804700d225fc5a789790022009c1f684b900961fec4d281c304c200fc01d82bb12fe0d44018402780160014034897f0006041c0058005008e01a44bf80110aae25ec001897d0afa06340248b4f12f2002c0138005007a22c40218b5108f200ca021c003169e25e40b281a905c625ec02280051096187c005883d0c8e01e402b80f515f21f2427f88ed04aa010c035404980de00145a7897900c2002c013807500062d44273804900ca00cc0a488af00f22732037c8f10ed6000c005800500d225fc1f6884b0ec22d3c4bc81650f6a015c3238bfd132901ae0058027000a01d4039801d00d5011e4bd897d0096002c03b8027000a011c458800b000a01a400184cb12fe)) (q (ReplayFast.packedGroup 3 0x2c4bc4001800a0004006c011000e25ec011830080131a644bd40058006001c009801112f625541698005143a005402740058006001c008897b12aa00140918087006e0afc0118067003225ec4be80110012000c00382d3039a00740068035059e1a2401c8458803301b434c4015804a00ba009c00700c60042003c97b00ba25ec34f8003010e005409182bf005a08fc01b813302ca01642638433003623343398007035e150c0094015801625e2009c003035626545a580a1075604640608002802325f44bd800300aa004c2bc897f00221d6c4bb83f1068627e41f58a790812024c00a823917fa010430f8019024a) (ReplayFast.packedGroup 2 0x201744bd400192fa000c003801112f6021c0008005001228342198435002e00d401186988013001c4be801112f60014011800b006a0022005c0030002021c0058123057e006c26280168017002c4bc400592fa00440018087001e00d400640018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040000000000080020000000000000200880600004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040000000000080020000000000000200880600004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000080020000000000000200880600004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 77, 78, 87, 91, 101, 157, 171, 218, 231, 235, 250] 0x4000880040000000000080020000000000000200880600004a0200000000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
