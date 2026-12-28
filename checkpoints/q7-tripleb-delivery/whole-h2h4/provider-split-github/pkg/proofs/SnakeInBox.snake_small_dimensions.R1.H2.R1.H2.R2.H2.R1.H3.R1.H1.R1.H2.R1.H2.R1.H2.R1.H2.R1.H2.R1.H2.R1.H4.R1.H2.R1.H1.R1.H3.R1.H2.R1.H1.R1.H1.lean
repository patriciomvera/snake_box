import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac6d8cb)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe95cb252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xcdd94242)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11d88a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf8dea25a)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a626c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdcdb2362)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1cc2a853)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x10fe18268)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb5d64234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf0dda256)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4246)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b45288d) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10a60d418)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc658523e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x72064)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe35bf37c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17a2d4568a5)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x114e22442)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 10 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x202384688a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x148860))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xed5d3254)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11718d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd1d9c244)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda19416825)) (.fork (leaf 0x1762b45588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x132834)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc2d7e23c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfc5f13e0)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10e195) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe05b9370)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023fc4087f)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x111e1c436)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb9d6c236)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10615f) (leaf 0xf4de2258)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a228448889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd9dac248)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10d613266)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a4728a9)) (.fork (leaf 0x11e23445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1025fd260)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe65c5388)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1da394668c5)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x117e2826c)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21d439855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac728e3)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xeb5cf252)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x122814)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x105e04406)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023c460881)) (.fork (leaf 0x1c629c51883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0x16a25449815) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdf5b724c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee1cc33863)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x110e1a432)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb7d68236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x10f1fb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12c828)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd7da8248)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b44682d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1338b6)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c72869)) (.fork (leaf 0x19224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc7d8830e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1005f93f0)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14968b514))) (.fork (.fork (leaf 0x108159) (leaf 0x128820)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63ac5d8ab)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x1368bc)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x139842))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11a804)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x11519b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123896)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce38c53867)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc4581300)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x5a034)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12f8ae)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2644b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe25bd24e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2dc4f897)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x113e2043e)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbcd722e2)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12d8aa)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16625449883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdbdb035e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10e615266)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239464869)) (.fork (leaf 0x15623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xcbd9031e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1622a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1035ff260)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe75c738c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118e2a26c)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17627c4d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xea5cd252)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1f63b47586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xced96242)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105603262)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023f478881)) (.fork (leaf 0x1c629451883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12e82c)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12689c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20238440861)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x110619430)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb6d66234)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x10d1fb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf1ddc256)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16224447889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x124818)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2b45288d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x13224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc758723e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b452825) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xffdf825e)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe45c124e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b8a7)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x108a0f) (leaf 0x115623444)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10f19b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee5d5254)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd2d9e33a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043f871) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc357f2fc)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x4f01e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x111195) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12781e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be33c4f88f)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11361f26a)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdb5af24a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xba16c2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bd))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10de14266)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcad8e240)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x1161a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc638a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x11862926c)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb0d5a2b2)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f63bc758ab)) (.fork (leaf 0x11218d) (leaf 0x140850))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd0d9a244)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x106e06262)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x102a03) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e80c)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x85)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfbdf025c)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdfdb824c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e440879)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x11161b434)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea39471865)) (.fork (leaf 0x1021e43b875) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8d6a236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1161fb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a224446889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10ce12266)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1308b0)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe5dc4250)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17e2ec5b8b3)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4d62234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2844f81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12b8a6)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x109e0c416)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee39c53867)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x6604c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfedf625e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe37a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee35c5b897)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x114621440)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61cc3585b) (leaf 0x128649276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbdd742e6)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227c48821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf7de825a)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdc5b1360)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1a233c2884f)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x134838)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x121892)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x1d22a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e00260)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x129822)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac668cb)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13783e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xce595242)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1318b2)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1f61ec3985b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbf57723a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023fc78881)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf95eb25a)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdd5b324a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf61cc2d853)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x110619268)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6565234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf15db256)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd65a5348)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2c45688d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x10ae0e264)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xc6d8623e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x79072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xff5f73ec)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe3dc037e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11562326a)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 10 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb255d2b8)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10d19b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd259d338)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1328b4)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f23c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x4e01c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfcdf225c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10f195) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3345688d)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1358ba)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca38c52865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822844f899) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10c15f) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a22c448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12581a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10d613424)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a472869)) (.fork (leaf 0x13623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xca58d240)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x1101a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1025fd3f8)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe6dc6250)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x117e2844e)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac738e3)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a824)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de3ac7186b)) (.fork (leaf 0x10f18d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x122894)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x106605262)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc157b2f4)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x5)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfb5ef3dc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdf5b736c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023c440871)) (leaf 0x1131b1)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x11161b268)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea394718c5)) (.fork (leaf 0x106a0b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8569236)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16224446889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd85a9248)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10c611266)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc8589310)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x130830)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1288a0)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc5a8b3)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x116e2626c)) (leaf 0x3b83f0700dd1b43504e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 3 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb4561234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c4d81f) (leaf 0x149862))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d638c5586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd45a1246)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de39c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfe5f525e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe2dbe24e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1be35c4f897)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11462126a)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbd5732e4)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c22844f891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a625449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdc5b124a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xf61ac2d84b)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10e615428)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239454869)) (.fork (leaf 0x15626c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x121812)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x1722a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff3fc)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe7dc838e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1a233c668cb)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118e2a452)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c728e3)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xcf597242)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x154878))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x105e04262)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13c848))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc05792f0)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023e478881)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfadee25c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x143856))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdedb624c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc32863)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a268)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d239471865)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf25dd256)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429813) (leaf 0x124898)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2944682d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x133836)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728a9)) (.fork (leaf 0x15224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc758730c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf83ee)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288))) (.fork (.fork (leaf 0x105159) (leaf 0xe45c1380)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac568ab)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13683c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x11219b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d53a8)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x123816)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b264)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x20220430841) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12f82e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x114195) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12789e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3545a895)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x113e2026a)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbc5712e0)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14227c4c821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12d82a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13625449883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdbdb024a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10de14426)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23a472869)) (.fork (leaf 0x13623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xcb58f240)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x15229c52889) (leaf 0x152874))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x102dfe3fa)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722644a889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe75c7250)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c678c7)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x118629450)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 29 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc32855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb155b2b4)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023e4748b9)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f63bc7586b)) (.fork (leaf 0x11318d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd159b244)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x107607262)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e88c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf03de)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe05b924c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f44087d)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x10716d) (leaf 0x111e1c268)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021e43a869) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb956b236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf45e1258)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16228448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd95ab248)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10ce12422)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1922a444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x120890)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1518f2))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x101dfc260)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe65c5250)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x11762744c)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5563234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13e25c4781f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf05d9256)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x11018f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd55a3246)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b45588d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10a60d264)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11f88e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x6b056)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfedf63ea)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf24e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17e2ec4f89b)) (leaf 0x1171b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x114e2226a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844f821) (leaf 0x14c868))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf85e925a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16626c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdcdb224a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xba16c2a853)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1348b8)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1101e9)) (.fork (leaf 0x15a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xcd593242)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x19222424809)) (.fork (leaf 0x1622a452889) (leaf 0x153876))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e003fe)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac678cb)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1378be)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ae3cf846a88e31f7c3ec896e88df0c2c17c846d855e0ac419e446b8f460d0a234c241067901de03b85ee88cf256c21080810335108e21084230c29119606980d50681118e3ab8759067d0f1e1e384618616254a209c4130bdd0a9e15382a30679117e4a9831508bb01d4054445b84860f0a22cc953062a01ec0544457855a0aac19e445585160a441a044519b5236e21d9c3b3184911261d98c2288730ecc61044358766307a219c3b318390d9e1b38b34885f0d9c599442d86ce2cc220bc367165d10561b38b2c86eb0dd4593441186ea2c92207c3751645102e1ba8b20880f0dd458f437786ee2c22202c377160d0fd61bb8b0487e30ddc58143ed86ee2c021c6c38d155d0fae1c68aac87d30e3455543e7871a2aa21b9c37315210de61bc8a8087bb0de453f4387870e29ca1b7c38714e10dae531836b06de29521eac36b14a10f464a684ce8797254424e43c9929a122201ec94b00790f1e26683c0878b1a7c4b043c3860e0be21e0c953007602a21dfc5390a7625ba1dbc9610d2a2194421407f80fe0cf21dac0cb12a90ece60c800118350eb6585856516190e8630d861d0c3e18841a187510ea625ba1ccc16312ad0e3e03a8070871313a44af437795fa0d2457f437596362c74087c10f12ad0dc6585899316190db659b8b3906d304ec4ab436796520d34595400b9566002c1c5838d15ca0d9c5508aaf157e002c5738ac5159d0d9e56b8ad5152e263454c400b871e0e641c68ab107162a8c1c48a9506f22a1c1bb836906da0dc41ba8367001636dc6da8a168017002c512436786ce28ca1bac37514790dc61b88a4a86db0db452d436986d229aa1bbc37714f10e665598ac2871f2b14569436b86d628fc1a28a4086d70dac521438d954a0d2c553438b86e60e24549437387160e341b9836f06d629945338a5f14a629545278a43028e29021c6c38714e90e2e1bc8a8287130e241c3837714ed0e261bc8a84870f29b40018a6e86f329ec1a38a7c86ef0da41b98a6886d30db41b48a5886db0dc41b68a4886e30dd41b88a3a86eb0dd41bb8db51b6628521bbc00b14450dd61b38a3086e70da41b78a5686d30db41b48a4686db0dc41b68a3886e30dc41b98db31b62284a1b9c00b14410dc61b38a2e86df0da41b58a4486d30db41b48a3686db0db41b78db11b5e28421b7c00b143d0db61b38a2c86d70da451a836b06da36b46d58a0c86db002c50d436b86ce28a21b4c36906d636bc6d68a0e86d7002c50e436994560d9e4a78a268017252c50c40098012274400543658012273c00543638012273400543618012272c005435f801227140054007801226ac0054005800a25fc003434d800a25f4003434b800a25ec0034003800a25e40034001800225dc0014349800225d40014347800225cc0014345800225c4001434392a225344b54341929e252c4b4433f929a25444b3433d9296253c4b2433b927e002a19cc93d00150cde49d800a866b24dc005432d926a002a190c93300150c4e498800a861f24440054305921e002a17ac90b00150bce473800a85e3239400542ef91c6002a176c8e100150bae46f800a85c3204400542db901e002a16bc80b00150b2e404800a857f201c00542bd8daa001a15dc6d3000d0ae63688006856b1b3c00342998d9a001a14bc6cb000d0a56364800685071b1c00342818d8a001a13fc6c3000d09f6342800284f31a0400142718cfe000a135c67d000509a633c800a84cb19dc00542638b12001a12ec587000d09662c28006846b160c00342338b02001a118c57f000d08be2be8006845b15ec003422b8af2001a114c577000d089e2a68002843b152c001421b8a92000a10cc5470005085627e8006842713ec003421189f2001a105c4f7000d082627a8006840b13cc00341fd89e2001a0fdc4ef000d07e6276800683ef130400141f5897e000a0eec4bd0005074e25d8002835b12e400141ab896e000a0d2c4b3000d068e2588006834312bc003419d895a001a0ccc4ab000d061e254800682fb129c003417b894a001a0b0c4a3000d0576250800682b711ec001415988f2000a0abc4770005054e23a8002829311cc001414788e2000a0a2c00708de00120a1c00708da00120a0c00708d6001208fc00708d2001208ec00708ce001208dc00708ca001208cc00308c6000208bc00308c2000208ac00308be0002089c00308ba0002088c00308b60002085c00308b20002082c00908aa002a07fc42f001103f6216800881f70fac00440f987d2002207ac3e7001103ce19c800881cb0cdc00440e3866a002206fc235000903761188004819f08bc00240cd845a0012063c22b000903061148004813b089c002409b83fa000204cc1fb0001025e0fc8000812b07dc0004093823a0012048c1150009021e089800480ff03d4000407d813a0012039c09b000901be04c800480db0254002406b81260012034c09100090196037800080c701b4000406180d6000202fc06900010176031800480b70184002405980b6001202bc0590009011e02b8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc033456f821e25442b7454f8692153a0f9c00703e5067e0cf895a84ef09dc4ae427584ea2572419c84312c120c64228960905b211c4b047058e0a2572414c36512711c26384895c8f2b1e544af478f8f1e257a413c009128114be2f789588a5b20f44b040c9819225521fdc3fb12c514ae2958954894f129c4af44c3868e130a294c52f12a9149629289548a4f14b44aa44878a4e25521fac52912a90e5e004845287230e441cb896c87d3258446486670c6100ee01d848712b90e1e1fa83e915e62bd45758ae9158a254c06d8ad515b62b24559838687d30fa45628ac915660e1a408ccdb0b4a3372129c24d04a60cf2407c3110fba0bea083c957026a041c1cc47278e4e298238dc71b1af9203638d8d7a87d30fa457047158e2a2a320b1c1631535202e46888a89013256426588068e0f1c1c4ae480792b2187c2f94803991a0a4c64747d3977a188c5df47c792b218742ae85f68f7325644ad861d0bee08a430b47a599b61e9466e47b78ff225523dac8c90e191ec600283408f5b2ffc0f18bfc8f432f2c5e68bbd177e2ec44d38ba88f37323439f8c8e8c1f183c4ad47938152254a24dc10d070509ce4ae8277130609ca02ac055093625523bcc8b90d911dd6398849d07021b044af469389121a4c1a1416b82d6255a264c4c912a60c24054477185fa26d417b476d8f421e744b747678eb611d623a89628ebb254c058898301591d4e1ed812707551bae375867389061c120f4c58f0b2a0cfa0f1c1e303d2256c33989548ea307340df4749839a06fc3a3c19503260cf2193c325064e255439ac4e70a4911f62cb8599067d0e2e1a2847c86ef257436e88b70e190dd64ac85f713c617ca1b9c55b0bdd0dc64ad856b0c3a184a1b3c75f0eba0cfa005c3710e6a0d9c1ba837916320ddc0058ab306e62aec5628acc80172b141c58acf15c6002c57d473586da2d0a1b8cb5516a61cd41b88b448e6b0de458a8411085e10161b68b4086f3101439a83e915c60de41c58ad08e6b2be41f48adf15aa2b5c57b8aeb131e2ba21f4c379158a2b321c3c36b156d0de61b5837315790dae1f487350e8e0de41c3872706d51d1e38a8a8e8e6b058c54e47278e4e255452e849b14bd1c9e52e805514bd1c96605800718191c8e62380051891151662a854518aa091c62b454592ba1b8462b432b8a8a2554683832b1a11151668385451a111c764b08d57119a356238dc9611af2199c6bb43eb9b320d946cd438d9b4200246d1438b86e62b041c6816307162a821b9c3eb0e361c541b9471b82c62a7a38aca89151601ec4a9470392be30e43608c3a8337066c4ad46f78ac617ba37ac10302e205aa0b3c95702ea01142524163952e020c54c408792ae058c04381668db30d0c1a583408d271a4c38646d592ba1c1c386848504fe0d0a369c67d08051b4630f861d09111b3e3a4896e8d9b1ca439984970d5a0d0c3a1896e8d5b1d0435646cb91a622cc45346c9915227fc45146c78cfa1b162fa89588d87158c2fa46ad8e8e0d0a353c8b9114d1a9633b869e8d431b7445b88a6853f0a7c39f895c8d3f1bc437b82f88d3734fc1ca8d408d0b256411682290be11a0e4b0884313e62112340c955040a085429345ed8bda256233fc2a105360d0233ec66712c10ffe1ff89628cf3206c40e833e8cef1b74185895c8ccf23dc4ac463b875e0ee44b646378dde1bd419f405580aa255a19ac2d704ca0cd44b7435b86ba0d6c19e463387620eec4b641fb92aa14a40fd85248c6320fc4b044bf92be1e6425f878e8c5f34fc4348d408c5b0794313c123038d18961c2899706fd186606883430c13001423245c38b8616fc4b745e58b82171c4b745e18dc60cfa2d3c6270c4a25ba2d2c7b50f5e0d0a2d0c99502d100b601689528b3f1e4c4af459d9042207c19f459b96e22e1a2c4c4db0c29161e4ea852e8b0b1e644ee879684f3257c35d82790f2d05b64ab816d132e12922c1c4e90e0d08ce4ad84ef0466185a2acc5590a9d16060fc82090a5515fe6b383611ad112fe10284be8afb077c275457b81a225522bcc95f0ff2129a1c4c2fb137e0bda041c083071225522bbccb1198515d6688835f1a2515266c18548819725540f280ca8a47148c4ae4571869e0fe22a6c9c10801152e30c895a89e313c46c6454989e2362a2a3c36312dd1516401895e8a871b9c382419792b6065c4ac861d0c31148e38e87190e0d148634e8960846316bc11885ac89ef13dc4ae423384b208cc2d5451f84ba08d42d5451d8abe0d0a27ec6b50f2d13ee47d896e8983084426044f992ae0f6c25244f78e2a1c6c38344f592ba1c144fd870289e71ec44b744f19b0e0d8c6c444ef845208ac2d544ed92be1fd43cb44eb831606f20b6c16d12ad13a639c873b12dd133e10a8342899b1aec39444c185320d0a25fc2bd068512f639589fb0e5112ee36e88a48107020c4ad84eb12bd12e611e8237067912de1a184890d6a1cc2259c957021a0f5c1cc4469849211a2258c78f05061e52257c10d06f512b62dc85bf08d512ae1a485570b1e153a254c95f0d7a1e3a0e3c1c7134a0702253c79713f21e52252c16712ad128e32f84a18cc225ba24ec72d13ee1cc2244c73d0e6e0d0a09fc43f032604fc0de447b8dee2364394447992ba121439e870888ef0d3c23ac42107f111ce3f787f712dd1096212890712b5) (ReplayFast.packedGroup 6 0x3a607580e912d91ac634486b10d0d24e62c8858d067d24de241838a86b30d644b14935821203da35bc34309121adc399493392c220b441886950ac20d0a15ac831056a18c2498c5610be124be48783d09257205c40c833e924f196c2c986568d271a4c4ae492189b6187c489c54b13ca1852488c86510ce0d0a487c07b12a516864ab85a1094924262c988b91159237612187e683b7076c0f6896c919f081c0ff487f805e049441c48558cae062c335895a909706440c7833c900b0d5c1aa833c8fff05c40ba83408fdb077c0e681230391199e33389608ef3164c3bc47e7806204f441c47e38a02130a393c25504ae0cf2392c6bb0d0d0c5e18b87e312b9103e4a980b1131202aa1f3c675110a2f2435583b317b60f9c35688c3176a103c63786d911be2f2c3678c990e0615dc5ef8cad197a211420b8c71190a326c6578cbf11ca33544768ce711ee33d447f843510ae34842788d2b082234dc1c68d450a9215d4406471d92a6038438dc07901591c5665b8cca8e07324c65443dd87ba31f236ccc6918f91b3e6348c82881f1c9420746ad8e4a1c0a355cbc317ad1aa65e18bdc8ceb2e5c5d64619972e2eca1b6c36d170d0a861508b628bbf2d245b1454585422d72219cb4916b9105620588551929102e1ee884b18fd0f7620a83dd081610cc61744158a8a31aa1eec41507ba1ffc5f74415880e1c9c5ec4407880e1c745e24407871e1c545d7438f871e1b3c5cc438f86da1ab45c4436d865e10545b9432f8542101c5af4013868e004c22b838e85430fb41b68b4a8057003c0068345009e12e401541898ab20cba038c34700ea0624038429b85421d143a5829b0db1172e33083650fce233c47989388ae719d42ef44918cea124228cc8050a31135646e85ca891f237424744d191ba1aaa24fc9090d51114648484d4889b24ac43f442b925615ca1f2c92b093d0f3e49384d083e3249c3f6408f83e2023a1b7c3e5079d00fe1f2803e85cf10ac173408b8856022a077c44d01dd0dae1b58adb06de186457843ed86d60fb42288adc8aff15fc38d48598afe216242bc85710b1243669e8d4a921734ec6a549059a7a352247fcd3b1a9123e66918d3091ef348c69748ed99f210e2474ccd919d9239e66b8cec91cb336467548e399ae33aa470ccb11989237e6448c9e91ab322c64f48cb99123282462cc8b1941230e2168c7487672f8c1d948c197ca0eca423cbe5108d22f65dd8bce910b2ee45e7486f97762f42436cb8f1745002e0058b7e90d7002c5be436b90d60dac55c486b956a2b2a1c6cd91071910be6c7838c882336446ca44059b1e36521bcc37916cd0f561bc8b6480170de40058b68870f0f545a6437990d610142178411070e0de458b486b87aa2d42434c3d5169d0e366c9838c89e33614278471b9aea1c6a42ccd730e3520366b8880c8aff35542bf48579aa615fa224cd51089115d66a784488873341421c44359a0610d2195cd010aea0cac68545758aea345242acc7b10971514633442d986e10b220bcc35082d103e619840e8e4730c42074703985a102a2a2c4330a8a1c8c615870318791c8e3918c4a8a8b151462c43b397f20eca423cbfb07650fc65fb83f0908b2fd41f843e797e60f9a3d6cbf107cd1c965f683dc88671ffc219872517d61eb460047258e4a303a3ffcbd50e4f2f0438ecbab0e2b2e54367cb850d5b2dbc20acb5b080f0db45a343ed95de0dba1b6c61906da10542038b0f15da0fb21b6c36d1675186656c8451956a2b1a0b1ca4f02c50fae5268162871b11441c683eb1b3d0e361c68da688a3114430c83eb1b3918661c68da48aff15fc6b2871d1ab915fe2bf8d6c889311246b1871d1ab511262bf8d6a887310e41958d0e887315d468c4435886a0cac68644358aea345a216c42d086a1c0c62244358e46314a216c54518c1105e20b842d0e06310a216c72318a1105e2a28c5e881f103c20b87031881105e3918c4e881f151462e440b8816103c3818c3e881f1c8c626440b8a8a316a1d9c3b308161eb4604440b8e4a305a1f8c44907e21eb460343f18e4a30521f3c43907ce1eb460243e78e4a304a1eec43507ba1eb460143dd8e4a30421eac3d5085a0e1c589840e87ab0db459f436f86de105c20583f116210dbe1b68b3c82c70f9c0b1871507ba0dbc1ea87268bef00ec4a945598ffe257a25dc61b0c3e188430e86cd0d6e0d0c24b872d0d5a1b3a23bc4e712aa020c26f861888a722fc25d4081868e0204038443b869215621ecc7f50ffe0bfa0cbc18b032d034623b896280130f6400483230876114a02bc95500b6015c06845f5837e267c0e1440392b217dc4eb85f487fb258c20189a507f916062c08954896312c44af44018802258a1fcc3f912c5210e20189628c2f185c4ad46138c26256a2f9c5f312b117c62f889588cf717dc4ac46158c2a256a308c61112b5001e003867a8d0f0004343484186c223a241fc84112c120f61b189128daf001436b444f86ca113a056c0ad12a513fe1a584fe8f2f1e5c4af47918f22257a3ccc79912bd0216041894f010907fe00081fe896b000c25a481386be204a386c70d12b91c2e385895c81ef0d2407b458b869a162a41dc34700e102c60588952815302a44a940ab8156254a057c0af12a509be137895c90730d14015416982d2255a136c26d12b905960b2895680cf))) (q (q (ReplayFast.packedGroup 6 0x255427383e91036207448785f10a5e1b442d487088a2f22fc28b88bf12c6062c4ad85590612257c481890713ba210c3698409081a25842b189e512c2158c45f818b12b618740cb89cd0be2159c115868d03560cfc0a489ca93cb276c3dc83430c3e17c44f28329063e26b24f2c1ab117e243c0f4881d0d91145e4ba81dd09be139c23b89550aba18740f286170ace08ac4ca81c703a225f433d892f0a2e144228ac3f907f6271433381dd138e258423a895b09ce14542b089968a2b12dc02a81570a1e14541f283ca8a2f114428b47b992c21ee44af49db8d761a3440d86869333257c23589990f2e1df435a89d78be2274630f8342921f06ac19f8157096e0824243468592aa06ac26082090f2e121c38f84990cf222aa071c961116e05041a68197139a043c11786850d3a24cc0d5890f05a619e405480ad01c601f41a2805912da0d043a383d3043e0dea4e7c96112be062c4ad84e712ba0b2434c89cd08d626643cb877d0d6a02b41a185370c3e13fa4e6c961032e1584117852c937f071c30b8567045626524dcc4e911a621024c3c1e712d925c618485e69113094412587468bcf0bf44dc82f8812f257404b85e7131e15644b089570bea07440e684851192158c2d685ab06d205ec0d081bd03ca0fd22f3c09712ba257c4b18193032a062c4ad898f0612156417c89b90e4e1cf44ab85e709ce13944aa89bf090a22fc384888912ba22fc4ad84e50d7607a445286c90e3e261c33c896091131cc40bd89cb12c1179e2ac895d12be258c1198329063e27344b1873d12ae08cc4df88bf03ca12144ad8903120e210c369840d081225842b189cf0e7a255c11989bf12c2158c45f81e5090a1b0431289710e5a0f841bd810f0a96179c4b581c712da07441ca85ad111220c24e7c73102f625a24e6c78f0c1e185408789610e7a255c11989bf117e0794242856312e21cb42f383e1038e05ac0e889ae939722fc2b1868d03d216c24dacb9b176126be2e285aa92d316ac2d881d106d2071a2f3c563117e0da44b489870b5a19e42f384c292e305ec38f85ab12e207440e349ab92ba121445f89a98e0e27bc38444f7898e130a119c955092e149204bc95d12be258c4c783090ab20be44da84f7137215644ae895f12c6062c4ad809713ba139c272895508ee255c0f289bf117e256c30e8617045208ac117895712c208cc45f896906d226bc33c4233838e074411986fd090619e4419409792c606540c987270316256c27b8559061225744af89751206241c42186d3081a10244b088b712ae26a41a681970ac2187411786850d8a14b4487877d03a21a7405680a905a6009402c807d0e8e0d0404b89aa9353257c184895b12c2257445b89570ab225d4483890313520ca418f89ad0686158c3dc49a992ba258445b895f13520d0c35a86950f2e0af42b1852c936b0fe41fd89c5084a271c3338961136a15844cb847512b526d64b0895f06861ad434a84bf1192158c296499580520da44ca49af890616c223bc18b12b6139c4aa84df09120d0c25b86b500aa1ccc46c895703ca0f8423b8103010e059401480930e8e025c1c049ab81be18923dcc6b50d2a14b4291c2bd0f2d13de2ac830912be258c4e58559061225744af8963032606540c5872712b6148c4b1818b12b61564184895d12be240c48389dd10861b4c206840912c222dc4ab84f706520c7c0f289ad133a18740cb856104561a14362890f03a218b40e380a9007626ba27bc95d12c6062c4ad895f120e258445b86d313ba149429589a9133a0d3430e81970ac208bc34286c50a5a243c0e886990d3a02a438e80ad05a600ec02c84f713560d02291c97509be139c272895506520c7c4e688bf0a4610644e045238316256c30e86170ace043c4ab81e50a4607440e681b1039e072c3dc823312da243c01d83d3136a02ba291c1e5038e00a429149cd92ba257c24483430d6a1e6414c88bf0e19272e1fc83fb0cce25844e289c7133a15844cb847512b5265e273861d12aa1b142f881d1121e265c0e149c789be10844ad49c592be258c1fc842508ea25d2267c95f12aa139c3ca84b1099e14aa4e0c409108526fe0e6862c936b02e41cc497592b625d44d9c61f0c2926be1b485b0935b256c4af861f0a96043c4d7890f04221e5c360837b07a626b24d7c61f0ac617c24d6c96d01ae072c05649ab85be1e5a4d4c9550a4a1264295895f0b0208544b987970cf21c7c455499d92ba12241a1869506ed26664ae869908d61a4c3c0c4cb0f01265e05e80ac932b1d1c2d8800109060cfa4c9c61f09be1852291c9710e8e148c000833e8a47257445f84830b2a148c49b499192be11ac1a186b50f31263e18482fc931b18c411a882c931706f44ce81c2930f12041c5498391760efa4bfc263045e185a4bec55d0806187412c895b0b660da42be497b92ba22dc4bcc69912ef1c140ce870c92cf257c4ad84e712cd25d64ad84b10c2a18741a1497389c6130a4b8c13906d222924b3c95b12be1e544b3861492d7072c0ec81c692d304e41b488a283af072c0eb81c292cf1874235496586860aec14b852c92a314bc10586c4929f25842b188cd10612486490895a9297234c45788aa929306842d5494792ba0ef401c826e928b158443d852c928715ac30b494191b6209a49fc18b0fd924f645888aa9277254c01a80e70155) (ReplayFast.packedGroup 6 0xf4645f898f12c6062c4ad895912be25d448388430da6103420489610ac608a445f896312b225842b187b90316256c4af89751202241c481830903a20c844918925125a0f3c28c851712b225842b188bf0316256c0a0861d032e17c4117822b00f60f442648933007622542d845178686187c2f8807b098a0824056809701ca0ca44d6451589120d0c35a8732896b257c4ee84df1321114e18482f8866b1a3c343422984520cd21f8c6950e110cd64a887b9068508ce4b1818b12b625644ae895f06120be411988bf066a07444be846b08ee1e5c4ba86b5120e0d0c3698808866b257411988bf06120be44b1818b12b625644af833513ba1394273847712aa18742ae81e5137d0cd64b1818b12b625644ae895f12ea241c36989610ac61a644e6899884670c244b1818b12b625644af81cd0c5a25544b3890710861b4c4ae8961116e25544e789588453062c4ad89590c3a065c11486c4812f2554243852b0932143a03bc09706160bf417c89570ab20cd44af8963048a08fc3a383f9084a0fec2fa81d1039a256433389611172158c03b852f0f1e1aec1f3836903d206f40d581e50465025e04b895887cf16b40cc85b280ef258c3a383fb0cce0f9c04185f512b20744273895503ca06f4099833d107601dc2b1896087cf11d44ad43d383d2228a19ac245047e255c196c9630e8e257c4ac89c50106004c19e8133066907ce4f085ae83bb16bc0f283690379025e0f98515012e0f4c0ee895f12ba255c2fa81d1039a121445f896113b6158c19643d38a2a07cc04b83d30ab2263a1e9c95f12c60fe421283fb0f1e1aec4ae89570bea07440e68961116e158c24284130b5a06ac0f443939a560d9669b8d44866b15f40de895b03ca139c4aa432d83d216b20f9c515012e257c4b1818b12b607cc2738955065a22244fe432d865a15644c7432d92ba1cf44af89630316256c27381dd023626ac288851303e20f3c49789fb12c6062c5d38b911706257439e8b5912be256c273895512ae18b45a283ad070e2d84242816315ae2acc562836b08662ddc5c58b9b176206540c989ab117e1c1c18d82f90e4e35341ea8b7b171a2e7c4c7831f065233f4005886d08f214846138cb303ca1e6c63c89dd1b021f4c6318d6f1a3633bc6528bd31a6627cc19683ef08320cd41b281cf0fd62f9c0e382bf05ae0da466e8aeb0d9225841b688231a4a35041f3433592ba1cf45ac8b45075a0e1c5b08b7717162e6c5d883d516f62e345cf800b10da26ac45f84850e0e0c6c23c852112ae3604001895f12c633bc65283d3066a27cc6a6895d0e7a26ac45f84850e0e0c6c67e84790a42309c659879b18f2318c6b7896317a61aec3c4896103d233742b189e5139616b42e281d116d62f9c692859b07cd0cd6398879900aa05ec15f89f7010e1fac1b486610b5d0cb64ae873d12ae27cc6998b8316b22d141d6838716c22ddc5c58b9b176235341ea8b7b171a2e7c4d588bf090a1c1c18d8cfd001621b423c8521184e32cc3cd8c7918c635bc4b18d1b17a6210c204840d12c234942b189e51396104c0bd85c503a21cc45b58be70f12166c4fc41f392c6062c4ad819503261454001809712ba257c6778ca503e6145c28a41f39966263c184855905f2179c393873d12ae0cb4194831f03ca121419a89630316256c3e98ba717222e0c2ac895d0e7a2d644ab862d075a0f545a2838716c22dec5c68b9f176a2f2c005886d110a2f4c5ef8847090a058c0f2879b1a9a31e467e800318c6331c4af8d6f1566346c48189071a6635fc4218409081a258469288b7158a11e434e8c271186237c2bb839312ae07942ac895b0006125c28d80bf018a1cb439884b507c21b042e2837b070a05b408781030362152c056862300f207cc4b8439395ae0dac2198b7717162e6c5d88bc717b60fc420b8c71190a326c6578cbf19a6239c47688f713ca27cc47f89ef1a8a34dc6958d21086a33d46738cdb19ba0b8c16f878706821ccc398810307c201540b2809307050cd645f84790e0e1e543c7860f0c2a250415f86bf0d82043c31086230c360cd41f784190a4227dc1c98365039e25bc0e388d308a50e4e4ab83d312ae07941c08093072605ac0b2896d036202e40f9433592c6210c1bd8409081a0f4a196c95d0e7a258c0c5895b12aa125c396848711a6236c0c381a10a7614f429c832d090e06840c389550a7214f429d89630316256c4ae890711f61b4c342896f12c20cd445d8a0d039a243a506c0ad00f6158c297432d8c2a1884342896f066a22ec1968a0d039a02b403d89610ac614ba506c5ab0ac625824fec32505ed27ee35f88d90e6527e666e83e688a70da422949f7859a0b5403c898385be0d021e9c3e107a6114c4c1896c93e7357c1f08d6093df215c2ba84f1101a10142a4842e93cb350434d882312da228c4c1c36912d525c61c88340921f158c2d548b182fa068c243468592ba255424381870e0e22c44c1462d839a18b228bc95d0e7a26aa28ac09712ba257c4b18971131e0c242ac851512ae258c0c9830905f20654393818b12b6263c2ac8971012e25744af851712c6064c18482f9032a1c9c0c5895b131e15644b8809712ba257c0e681230c5a25ac0e3895503ce139c4ba8903120e210c3698409081a258445b89cf01c6158c48786950686187c34285f0921f25842b1895d116e)) (q (ReplayFast.packedGroup 6 0x187c1ba4981815e2604056429b991a0a6c647429192ba0a4401b8274944b08fc122833c9447137c2cf4a21888a116a0e2c1df038918be6a28d470c5e34cc69a4a1f9a7e0f846a041e183c2070a50ec163075a2d641b64a1b851a0a3c4b64a198de6124e3fa87d688ff124c23f838a9007200c6408c6318d9285e2e08b6a942b13c4406854913f9284e30889eb0c1d174e2e9895894231b744534a0f916e22aa4fcc65b12b121ae3488630871315643fa838880170eb44358a0f16ae28344fc800a941f0f540054a0d8f722d124f9cd1b06b234721d6c3ad12b114ee4f9895682c7058c4a94313862614ec4ae45398a72254a4fecd97071927e61c3837890f7140c27084c280d301ac03480ac850307441f5852e80870a0415c8796805b010c016883884ff0a6413f879687c321ec43c834283070f841eb88a48097060c025816c900f25644ad861f100e07e430a49f7827204ec4514945928a25824facaeb01b62ba23fdc04d0ff625524f2c96112ba1a5438682bb0a5927861848302835725842b0868d0c6105260d58149067d275e4aa89cf8a06141c19f49cd85720a043c8459d867e16742b684aa878b25743ee83c48143029405082cc9327264c4ad49cb809e27124e3c907108527160178838937f05ec0d084869367155c2d649b18292051c29249ad8a5605842924523852a148a499c96112ba0d0c499869505761c324d5c95b09b626ca020c02d008220e24ccc3d7075524c64ac861d1261265e4ac861d0ac21b124cac707052e1c124c8c22303fd25f645b896092eb00cc41c497181be0b8c1a045338a6a14cc4b743f192ba12241f883428a23257424483430d2a1c32114c5110e1900fe0ef803e83fb07f41098486840b1e3c1148799040a0d0a4b4c4e70f1d259e10481f9090d250e5b5818316d918a65de8629177d24b65ac8432924b256430f84cb1105243e4ac865f0c36100a45dccbb199e338a441c9590be227842f9458992b61224368858886d72b141b54881807602a21f5c56312b1058e1f5803b02c5211e5b585bd16d91fae69f887b1a810166056805901511ee65b5817916d90dfe1bf89b107051e262ae85bd0b651dd65c98b9a8e171cf44d546c383ca070228bc1e90a2d18ae5de862b177d08b630a822d0c1d1a761f08956878b0f144bb468f84a2092c19e46858e5a27d43974601892e1cb22a8c1cd02460702196c9590c3a0cb229dcc270a4230a20f8c1f112bd14e667e831b19fd146e34c88488a33073c0e5896c8a2f15442a740978c36025a288c9d30e1512d64ad861d12850cde4ae869906ed0c860e886c312b10996132832112dd0cd603d80a8865b25640e8855d0d890ba65758ae901c2039c1a04235846a1b120eec1dd12a90b5e33c86a083bb0794064403d807a0c242f340978c4225ba03bccd319cd00f601e809700ee257c196895706160be411f824505fa15642fa81d1039a25640ee8559034a05f40ce82e9033a069435d847512b60b5c27281e90b5e22e44b042d7833a06942ac88b103ca06f41b485af05ad0ba63948881111a16ba0eec1dd110222341f3856312c107763968733092e05740bd849503ba1aec4aa888303ca16d40de855702660ba419f432d865a15644c7432d812e00f403b89570bea07440e6895912ba121439e88bf12c2158c2d583e702f622343964313984e085c61442e9868e0cf216bc8b912c1077624b817b03ba255215fc1e5007f04e40de403d92c60c3c01e83090bcd00f601f8957012e257439e89630316256c4ac800300ee257c01e895d0e7a26aa01ec98f061200f4184895d0e7a258c0c5895b12b2000c481890711f624044ee86d312c222dc16b81e50c5a12142b1896902f61cb43988887111a1b0441883e70c4a0e741cf81d108ca1c6c1a0403d865a0794316831f090a22fc23c87070a420c4c19a8887066e234c4468923124a24b41f083cf0a320afc27384e5007a062c4ad84e509ce12144ac811b0cce25844ed8563139605ec288892f071617c419f8601095500f642182cd05aa106403c81f302f6171439886bb12c21e242b183e703a2071c288813707160cfc255810f0eea059406f80b905ca103c01e82e888ef014443f4225844a07fa1e8c18702ba121a187c30b05f2091411f8746807f15644c7403d807e00f20f9c1f312d10afe4ad87950c2a0afc187861b12dd0cd6396817b12d2158c4b0432d92ba1cf44ad895f12aa125c273872d0f2a185419b830f05af257439e8955092e121c39686850a7214ec4698233862625ba04bc0970612179a04bc09706160bf417c8559048a08fc19689568453257c35a879905721cca0f8c4b501c711ac3ca4097812e15644c74097812e0fec4ac866712be258c1fc895d00ee27144e388bf131e0c244b0856308ea256c4cb83430a2a221c15a409792ae025c2ac898e812f258c0c5895b12b2257403b895f04660c2417c83350466258c0c5895b12b2257403b895f0c5a255427389751206241c47d89010da6258445b85630f7208a44b0896312b2158c4ae88b71086102420681cd0246071c0f3896b0c5a0c244c7818b12b60c8432f85a9124613a4492892d0e0e07c428c87eb05ae14ac04b80e30356275a19ac8bf07a2277427284e708ee255430e855d03ca185c2b3822b132a071c0e8867b0d8a16cc03d866703d2225416686bb0669) (ReplayFast.packedGroup 6 0x2ae62b6810f149a255a55bc81d14f11dd65e587a10fa61dd255ac81d0ef12ac64ae84890d2612144a64aaf873a0e7c1a04aad92be240c27289a68b8b2dac2e28b6c9557257c35a879f0b092aa6646874b191d290e5e48b910ce927f66928d2893a70e7c521477787ce27f42d947738eee1dcc29645b58b6a274c2d945658aca2562553c0050685290e1ce8a42954b02441c24aa3802e00442364aa1827615f254fc56d0a9d2a76087856d12ae0f7c1bd4a9b87be12ba54cc95703be04e425940a391ea0a02027c955064a013c41c80a307692a5e3108612952b2fa43318be686f30de45ac8b6094fb10f452ac2a508a528ce4b085630d3228c62968a070c61087629b853d068507d60fa821d067d280e0878a4e8bb3139c4d640c1813a030416940df81be033c169445d92a6117419e421f843e07fa2b8c5cd0bb2256c4b18421054a10f42b849cb8cb628da257c421095d04c609889ca93cf258441f89f1106127164ab8127073126ce2808505067d05ce0bb817312d9269e4af878f14061e4245ec8ab13ce228202dc44502720722023c04700b60592186c30d12b91ea60f181df0c2913ce3d484f28d831b044af43d391720f4a41ec8eb107921be45e886f177a2efc5da8ba9134e2e9a47cc6fb114507860c581e085eb18c417a883291ef068c0be8526887327141a28839067e00ec4d9442d887210b23d6c43911ed101e3d6840687ab0f545bc437986f22dea216ca3111f1105e5188d2c86570cac66f8cf28627105c189842d18ed276e20b8c72920f105c638432b865628ca21accf7086910a64af89070852256a331c66312b1275e52481c103ca275a4b2c95912c2158c46689510b661b140d2825912c926a62ec85930cb6215249fc01514f907460e681d107d616ca49ac1cd03a20fac2d6420d840e2574106897d0e190c3e4d2830e8fcf1b944ed47e3888224fa3dac5d7098e1f8a124c2490fcd1bae375895c8937108424d43518f6a2572009c00d0025093612683508b3b04642ce429f809a0a7a155c3550555174e3b185d290d31d1433f874b10d11a6e69f8d410d3629521a9c353126913662e884c509b2130a4a6c9a912b916362ea85570b1a153a33ec4430cfa0ffa323c18d06d2191c0de46a3842e25343514a17942e2db22efc3ad0bbd2a4e0f1866b038d1c6e38d895294e717445394a139426256a548c6fb0df20cfa547c699116e1c12546c5590fea0bf2545c963087e0fea544c5570a5d16162c2895e950f1a644ae435186a22642542ccf508692a0e09b8a8180a220e253fc953006202ba53ec805132129ee2fb80ae94f3156c2a748f391e620a253bc59d067d1b864ac86e10a5d0a064ac86630ac61b8414049eb92c227ac51b85950cf129d64f5896094e7131c52b4a71864a0c0a1f1c95700a60f8c2528185030225b22cec1150222173c2ce45398a7223da537cc6518d90a7e09289c4853b0a7414f896c94db205446c890894d7338c534ca3319e20caa439c8731a81299e5b585e516d929965b5818516d9032e4aa8053019527f612e8342921b336c1718cdc8c5f25846928d291a72243442b84f113fa1524406862f0ae923be4778828853f323414f8c8e846308c4244429d991e323414e8a638f3625724decc8d137a323a530c76512bd178637485e094bf014c4ab4a4f92ae04e4527447b8d7e11ea096c0db12a504ae095812d067926064c0895293d7158c45c86308dc327ac2f64247848e1b844ae40dd81ba0d0252ec95b174e1f4c5d88bc687db254c56283ec872715d451883928deb1bd44ab438386f6031c1c14a5b92b626b411684ce94b31d843b1833e94af1d8c27284c285570aac11bc207046e26423d0cbcd0f422e9c5d8462b90720cf2314c6290c560d0a52ac39b12d9294e5de8635177d29465188d2a949f0f6c1cc48c78cba231c4144a4d87ae0dea525c3d707052926286850b067d291e041878e926b04d449a49898cb614ba290c7f50f1d085e10b852112b90b3e16a8989059d0d7e1af896e948b19ac307407b80f6254a521c3e100060d024ecc9d912ad290602283408d7b1af43434a3f86e20d0a4c2c95702d226140b54a3d92ba0c544a34a3b92a20f8218bc3170fba0b324ecc04503d60e624b9cc79192e32643cd8c650db1174e2818972831b174c0c6895a80df02a403780aa87eb25541fa89d90a4d28e606b80d912d928de2b188b90b590fb61b583ed13ea2b5251ac5050b2227ce24c893693df258434683e8936f257413689b704e923b64ab810302e205a2434c34d068514ee4b0853b1a72243431789ee8e4714ec4f745398a7223b2195c53906550eb61d688688d5b0c4c356440786261c8a0b1c3ad02c6101c5ee44178626105a461c31311850f561d683d4870f0eb41c342a182c60eb41504379875a0de2205c3ad0626058c20543dd82c60eb418983dc882b058c1d68313082a32a22a2c163075a15121b6c3ad02c60db2197c3ad02c60cba1f6c3ad02c60fb21b5c3ad02c60daa1c7c3ad02c60e3c5d9486d801621b242bc53b10ad15fe29d857e90b314ec42c44498a7611222bac53b0ae923e64f988f891ef27cc47b44358a7210d221cc53919f610e2519c9f31a3d28c64f98d20945f04cc09b833c80b3254c1858058945b04340cf4a2b8f422e445cd46358c7218d41a14a2987523532513c9590b9a)))) (q (q (q (ReplayFast.packedGroup 6 0x132c26f84fe973327241fd4333847229c2047c189011e0cca5cbc87f08dd206640d881896bb07340918b5c972b0dac2194b8f990a2e3664d89bc97170a9418382f8971311b423a41c5824607125bbc039061602a259cc955043a251c24b848695fb2bac0748ae895f725642ea83728aab20742ed85550ace2b1a36ccb3715fa2aa436c8a530d551b3e63186ce95f333546734af78d0a05744a64ae192022002367c6cf0f362cda233c19108cd274e480894093231e8c3cb47258b2e1c9423e446792b607ac233412b8256071a317cd3f13a6350220bc4170c5d208623687708ff70abc4c8404f84a2013a2a9c8210baa154a189c7fb06250ece1d9831291871fec46144f18766230a208c4f108211016278840491c32bdc4704a3595ee33024decaf7197d0f561ea8afa86f30de457d484597c2211249fcb7715f121560c6885490331d5c570475f802224fa2eec18d0bb907d63af8b3882b720644de40678dbe28d2022c15b03e900d601a80d502ea01140334acd854a2b325c3c56d14892e165758ae916a20ba25c1c2a50612179a522c95b09ce2912019c24500650dce1b989589703063c0c88a2489ef139427b4add824a048419e4adb84720c2c56d89c315b900ce0928032964b35146b78b2496ff247c37888a096fb173432b406d833601b40cf4b7b978e1aa25bcc52306852d565aa8a428daf331c667440788d6244436b834287870a941e1416382c6101a5bac961116e1a643184b738fea27ea57ac6bf15e92dc60ac833e96df1fe45894b69902a258217bc4410326222423682f686cb23fc1b24b678b361862583c141160d2d9624886ae8daf1ae434b86d695fb326457e4b63866a24c410e4b5f92a600e40e680aa96ab2d545e34975944a25d245dca85192e10b445d853a966b2bac5748b3505d12d760f281c896b7248425a834296af199c42142db85b609925aac7d317512d4e40a8ac896a3001410e4b4f96b2102a45dcafd117629a25a6c06101512d2e48f86f116752c6620b8d36879701541e549bd8b9e2c6242ecc8d191e2aa442e497395fa26f44b94b4999022cda507c359141d2d1e1a68340941f283c4b04b4394d614ea5a0cbdf10892cfe69f8aaf1a812cf65ba8af89677229450488a09673131c43d4b37992e2bf259ac34d04392cce01d80390e0921ee2e8887a9663229c4f488aa965f22dc40a8b2313d2229a58ec6dd16392cb62b588670ac218742c54b2b91d2339c29c8a8516412ca62cd8b9c8e07166c33a46ad8d5a1c0a593cbdb080d2c962ba8a14964720545074b2191fe29441b2c3650e452c7e40a86a0963b205458e88d913d2283a58ec8d90d412c6e69f8af31a812c662b68a78809b01341244b0f93660cfc24c838a8ad31a6445b8b0e8aa7154c2b48ac6962f0f942454b158aba100a015c03100552c4e3ee86e70fad2c4619f87b589c61ed2587c56110912c3636c87028d171a2c35e41498b5a05243704b0b8cc220a2584c5cf0ba20cfa583c11b12be11ac26e857884df2574185826e960b1a5c4244af58c6e2bd237bc95911ea1bda0d4cbbd03522efa581c9550ffa139c2954a2392be1e8c5114b0183c606f257fc95911ea158c370437391ea0dca392c6370e492b960d6833e8e4b1a4440d872495c31a443924827916e1b7445648019002209a559c9610d2e2b8250ec7f90fad27f61a5834287bb0f74381472f8e5e2754399480d901a257a42ec7450685203635f880c8e87187c30e80970e860d0a406c95f0ffa139c48189a68a9320342a4453b90ba105c29d89fc8c5f217431747a195ca2acc50e472390ba1c8a381c7a10e05058e5598ae502c523863d088e08aef1e842bb42a195660a821eecab315ca0f722a2cab30a890db65598ae506d90dae559836a8b372b942cd438f95ca2acc1c7486d95ca21b2005cae500162e3c5d244f190ba13c22a4c85d0a912bf63d08cac95f72b945c64af995ca2e2a57bc7a1195d161e2c3852a95eb1ff44e8c4990e51268e4b1884313460fea4a3c61d13a100ce0198abc882b2574185894688172b943d08ab308161c0c5738414942b217442c8a1495e72abc1a583e095e322e42c988a28d531aa42034aef92ba0d0422a820104e92bb645c8ac8924f19ac06ec5cd124d017603e805d01b92b9e4de8c7890bb35fc2148d808f43328c1548ca48c472edc3d0437f821e10a442e837e846b098c11a41a98c4606a44ad4ae5970206345c14a2b92b62ea45da8a2a95c70c2c17c4adb86162b6a379ca511a6d1bb637686f3067d2b864b0886510591ab636c86ab8d561ab20d3cbbd034e2efa17fc2ff13760bf256fcaeb15d2150429f896e95bb0c9417d4adb864a0bfa197cab312aa2b5c4fa832e95b311042294a0592be167c502879095a70cfc52c868695a30acc17b43ed95660fb2521cb9d1762290a567c90719092b3618482fc927724ec1a04acb8baa175c19f4ac9915228044534ac78b2e153a561c135027a11b255dc95301aa2aea560cc8d0cfe323a54ac407178e2f6a460cc8d10d2323a039c2cd00e60b52203ca95080d1ab654a86ac908b2a5442247fb952a23021d9ca950765102e54a840a87bb2a541ee4415952a1052306c05500a21fec396460b8c161834295469f8dba257415283070d3d2afe0ef81bc957b013441c444f881a113a01fc43f007d2aee4a98035081d) (ReplayFast.packedGroup 6 0x2c3a049c103130a024c1c0438f87da0eb45b08b3d173a0e3c5aa89588a5335142ba85288d230c24538463b9172228a2fbc33d0e4e2af22c1c95515ae27d42a2455f98c61d0a294c859142a1524465840488e70d645ba4455869e283a188c31112a510de4ac84c715fd10961a78a4c882b257c3fc8794819f2dac5b689571286033a203c6bf0ffa1ca2200c7df11dd038e4af822d01c50026127800886031fdc4b04293812e1d3c1d0428f8a120342144c95d11921c1213dc5cd12b610dc20f8bcc84d31d5450e42138f1212920c7c95d0dba160a0b7c4b1128d04f60f18bf0820f10944af40098012258a080c8c912b900262c9834f12c222e408080090ae22562004c96112b223d42b1865b07b62544004813d020e10fc5f2410787ce0adc1a186970a5a281c083413d8012256432d89610dee131c4ae86990fba1baa083c95911ea25443bb82bd04d100264ac865b12c21bdc4a984c70012255456d843d064a257434c880f0dd504064b088b912c2256447a85630c621a644ae8691056a1a0c004895500a6196c1ed843d17ca29cc3bb895b12a207ac565834512a6041c1cb40d18cd62df204ac509124d00264b189530abe257c068895d012a10544ac87b5001204f44ad8961061623d42b1865b0b2622e423985ad07ce16cc34885f7136e0a4c0b7843d12be25641ed834b160e254426e84cb08aa2b6c56585ed020205fc282814704260c042948ac303c605aa0b7c28f080d04f64ac895f0f6a18ec4ac865b12c2164c45c8288801302544ae830b052210541398963087a25844ac88f50ac6196c31d83db069e164c45c85ad07ce16cc2fb826f136e0ee4146800912b2196c14489608013256c210810d095e002424d827b15e614b44a78691027a063c2008ac301fe286c0ed818102dd0a261448a7281a325643da8963087a258447a85630cb618ec34c88c90c62164c09e828912b60a9406842898cd61734144455f92c610f44af82b30eaa2b8c4af8963087a0acc3ab8759127225844ac88f50ac6196c31d809512ba1a64464863106b2063c09e895b07f2173421289de851f258445c88150abd09ce1d7828f04e50e5e185846d14e107be0f78396899f26b42674b1182020d02098c131067925fe13189dd12fd2ace26386f6930f196c2b185b28abf25842af88670d0507660ec898695131ddc217c4cb085d1ede02987b694e725844ac8aff0ac623d42658683056a1dda31dc63b12c5288e3bb868292f325e44ae463b923e18ea3d1c95f1206288a230c77710910c064af87a309ba118418047f791ea1fda3afc4e712b518ee4a988cb170517e628c81c8856f25642ae85b304b2100a0c7c24f0ebe063c2fc833d026a0ada28ec961122220c4559851c84ef286c31d827694671ddc41849df948a086c5f447f792c2232451946e98a4e277c243439b827211141d540cf82fe0d0204ec0cf01390e561cd839512d9027604e837c812b02544b1467392ba1ba4339442791ae25ba004c42703da002204ac24f0129129e185830288e7258445c88f50ac628c204ac959042e02541ac896111ea29d2180c3010ab2129a04ac43d012910e62858a7285e3175454442b780a210e214ac463162102564af89590cb6085c1ed8961117223d42b1852d0c62281c2c98bf317ca2aa41f3846b012a09a40c682b6812b2fcc4a98295012a2b8a14ac2b712a623743a3426992be1d542d982f107ce256447a89510d8a1ddc1f0830504d20a5424d895b0b0a1fdc2398471123223ca5f9cbf312b2196c10b82b712ba1f744ac896111ea22e42b18631031a1bdc26386ea97e72e0c4a9413d827a2152144c657027b141433c4135827a04d2114c95d05121b6c39f8228812302440498984845308a44ae4bf1821e0e625f7c95b03d6066a4f6c92d141a2cf2308c6110c2627b44ad4a6d923e29b2439c8731a7d2fb620e84190c752fae48f8a910fad16c61e889bf0b611bae375867897d32574033846288ff11fc19f4be789c61e3a536c6f114d90b1602a80530a490ade16282b707f5066e4ad8421021a066a516c95b084228b25f2c3bd0ea524b62ef892d127d1cd63358734955325840a081450abe1ddc2964135826a0cf246ec05111b918665c88b9b0c322562465c44312c518a663c88df119632346478aa9190a1d14483862917c72f1c4224b8792b6240c5c34b8f920e2e3a58bcb1707952f86331840e974b25543358ba497bf11f45a54bdd80720c2c05549139226256a197c953158a0cba5e1c25717852f6e64d88e097b31e6c6324a878cd213a2382ca870e092f5e34c870e8e8731e43cd8b0c8e831d043a14bd5800a251a52ecb9b14b91fee368872c8f2b139c3ca44db84961fea208c4db0a950e36208838c97a31b9c48f88a496df247c2848b6e979f1d1c5ae4bc384aa2f0a02dc2550e8e016a5e6c18d07f12f16026846e97871d1c3a844e189c214925e0c84506251ade24486b7092e127221acce308692efe4ed8c84977b339421a4081832202020eac1d5089d098613382610f251e063d18780977709641a149dd93ba152a5dcc747039a07225d9c5cd128e100a30cc61916a92ebe4cb89310cc601ec3c9418f831e03422fcc19101a110564ae8243082910be2e689470bf11016202842e975b29745934bab95d608745744ba592aa139c3fe89b1161d2e8e4d8867889ff)) (q (ReplayFast.packedGroup 6 0x255452c8953069e07945ae8349039a25644cb880707de065455d855b12561b84362895d125e188436884d30dea113433c88b7104e2504469899d06ee117c41482b50e0e025c10b887d030e0b3c4b8881280d307244b0805b088a1d4c1548a2112ba258c20e88b707ee254c0e68ad904aa095c3a38bcf12aa01a4393834906a626cc2b2868d04fa18c2098c98f12be11140fb875312b60d74325863f0c86142428687c50f921d944aa8a5912a6258c0f28b5d06920d3c0988959032a0ff42ad892b0cce1b144ae86d10f1a1e2c307478d87ae1cc402a89c50cf21e324c7c963088a0d3c154895315b2095412b87470559214633388428f1b043c563460f8d821e343078a4c87ef2e0c4a941c992a6016c33384450fa20aa4229825504ae031e4b187471271016e02d843f12c5016e4af8963069e25840e489530a1225545ae8193032a24ac4ae850d0a16263c4b189610392254c28489550ea6256c4ac855b0612073455d8b5d03261434285834f07ae192c328812f00b60fdc22b802f00de19e406389ec80b7254c184850912aa07340f2834f07ae04bc02d8953039a2aec0f2829f179e1bd4428498f8fce0cfa098c9530a1225545ae8195032625640f2850d0a16192c32880530262000433c8a49140629e2495c3bd08d21d0a428c2030f2907264a98963054a0d3c3a9895b025e073456c8b83131e095412b85590e8e2f3c4af81c912aa287427381e70f1e01a435d833d069226ca3a9c7530316258a3a9c4450fda254a1aec963087e0d740c587ed12a50d764b1864b12be1d4c28485050a022e1c4a9833f15c22c444af875312c6256c28485050a02192c4a98ae10ffa240c522856b021e10fc321812f06ba064c07b895912c21594490892b15ea091c121895d0d6e0a944288ac307f52c4657a800112a6073421f812f0e4e095c0ca8bcf0392079c034c2b1032a254c184801300ea263c03480ad010a03940474af58ea6258c2848953087e2952570c43f17051d4e4a9895b0ca2258c21f895512b225840ad8ae1032a064c393829f179e00045248bb684a7094c3a9449d8e7a1272570c963087e25545ae89529587199c4f346018e7a180251ec95d0fba1c1241fc2a5087a2ae222fc95313ce20fc4ae8217007228f422f8468949f0ad41a14a0992c2158c45c82b49343254c05680af007624d24c5c8b903a11d7e517857c8537008c14d472399763354474853911fe2b0c391474592aa078c0ef875f0a491b6659b86d90e8a32324a1c10f149d217e24489110ad6217a49bc24f11d916462c889369033007c00d834d12aa087407646ef8dde206249cc96317320ffa307c10f021a183a491c9390b5923b61528690919b0154476479592a611944c583408e87049c4cc4141828605044fa8bab12a90f561ea8b6b06f20e1c5a289a116d90f364b1844312450f2646683cc84ef254c01d83c8847708ec13b45f79622255a1cbc5e10f290db611c839680b7095c02d416386da058a28bc47d0e850e3e08a851686db0db41c740118022250a09ac1350bed024e04989568dd7282437549dd976625622b4c8f50ad10bfe3fa82fe92ff042c57a4817902e1af227ac20709e91d5e117897e84e708ec139473597ba254a18cc73512a9075618c81d48d172ddc4a944f78eb213da2a6c7570d150ab64b1854d07f1020615680808c2f256c4ee86168dd31ba44aa447784a211da4c1c67115c1136e1aa84da8f6b1d643da493d9306336a468c43d04862e2a00ec01d0032033a011c023003e033a0fecba5067d07ee0fd81fd0c7a19242f9409b91a224f203fc8d9104d00a604d802900fd1b4e0c6866707f5041e08386d28d9f1b3c4ae496992be240c4b44be5869a2042572c84f0f1d147645c851c844f089c5724bcd87ce08d25dbc72714f92dc610c8b7085ff156417f4b39842e0b324c1ccdd121a260a0b3c2070599053e4ab81e502cd02f630e8b388153053c0a580a880af034c05c80bf017a02d402b471b81a61c6a5bec30900ea0b3228bc5670a2d080e101821e95eb236457a4b6f8eaa2dba588c5a102d6012458848bd91b2205445e474d8e9a22924cdc13d02cb266c0b24b7592be240c26f89a696ab1a140a3894c8573149406d8530810301d4040428385060ae43954221900a088454d4aed92b6025c2e68912871b3354474853911fe215c1c685490aea2b0e6a28d3714a22a1436bc6d719d12ace5598958919b23344b04ab98cce268a552caa506f52a7e4a980ad01821192540ccdd19b6197c3308a4680af021c25280570681291e3d587b312dd287608383f88d7b1a3435e4a15898e220a100c201043d283e4a9803701aa02aa505c95f0fea1612503ca470af513363fa84cc93f33394534454f807602ba297c07b13f214ba254c7f90951031e2a7810f153e2ae44ab80c71495040610b82070c6204044b049ed92ae1ffc1a081031309277e4a981710ffe11944c5c079130104c6129813092fb256c3358a12846b254411a83428a87257445b85428e9b282c45143a192ba1b6c558429385261d341d0412b931606540954627839a189a4a1ca2f150123be1d6895716b22d844f6480f973628ac5db87748257073409547f78fea1bc435f87288fd30da45764795867e273c49b478992a6146420744f592ba085c4be84f48e9f15643fc82fc861b1fa418647438c6e) (ReplayFast.packedGroup 6 0x177a1d6c3ed07590dae1b585de896712cc4ab41318bb604c211dc23b12b91a26344833e83f7259c0fd48ef9716258a269c6ed09a5232e4dd8bc2918f2fec4af481797ce255a3bac23917ed1d5e46c8b528e8b1d8452f435186a2257238dcb0112a91b964c7895e8cdf25f44af46538e36254a325c8f1118d0fbe0a283ee80ff205403f423d83ca1d12008c23d00210e3e088864a823304641c745878b0e2552311c95f0ff223f230cc91d0cdd1536372854c8aaf04444bf44f78eae256a139c27312b910ce2e884f6812b18645a28b59012a0fb421940958c322d141c38379012a2e4c5d3895b16b22d8449f87750aae2f0204ac0951196194c30c8c0718ca258c1528963031625844e585630e0211d449c835907d118664ab83ed075a0de44b187e317262e445cf81a9178223bc2ab409592ae02541f683ad06f2258c3f1895b174e2e4c47787750aae2f0204acac507da0eb41bc8b45125a2ed404a895515ae27d43d086230c322f022cdc7f914b21f5a04ac3ed075a0de45a2892d17422ed45ac84330b36301c632881712c602544684817924e22fc2c985010a0a1b2433c89608b37256c5d48a2b1782290c2cd81a7178e2ec45c88b9a8d67257c3cf86b30b091b6e3718761102d124e36d849297e3302c2208b5d179e0abc1874bc5848610f45e24bab90de2eaa1d9cbf117a62ed45d083b316822e444074c0d96820eca5d5cbab0765301e603837907da0eb2603c00b17222e7c43788c3180e203a605c031026e30261228abc980f0fb44774c0586d60eb2311cba1173a188a0d4c95b174e1f4c52e41a7835200742e281a69807247c04a4bb580162e84437477597422ed43ba4c0192aa2b5c4fa82a0864f0bec193895e97272e9c4ad800b110a21bc3e98b93173d2bae12284fc8d170734345455f8abe257253ccc79190225ca503caeb0a822ba227ec309047e00e422e431b89fa257a056c953063602b24cdc95703c6043c4cd43b588ca0ed2102c9c504090ed61da8559140d202e2208b8285cf22cc40540f185ce03c218bc95d0e121c1c10b831690a7258453c855b10a620c2131c22f04c6152a5ffc03b007216b25d9cbb312c52ff64a9846500f229fa5fdc4e70ff21e3a32bc5cd0cb2195a4e2c9c50e512fe64ac84cb15fd0e7669f8d4110f20e7431f497392e62cda57bc95d0e7a2bda5fbc30b14e12fd624281f297e701ec2638167862a059a54ec4ab04462a7254dc22315351a9e40a86a68a7734cc66988e919d214e4542853b14a229a41b28ce3106f1fac40842dd906e1c2216cc5a512bd05ce16e82d902e52fc61bc83ed07592fa6121843d07552f9e02984f897cb044c08588c90906248a5eec6630cb6070a096caeb025a2ba25e5c69d07ae2cea0b2c16507312ece1a7887c8a5329442944a8f951e25725d5c80f16812afe5178abe974b085c1374b9992b223c44cb4b8b909611d24e9c09715c2274a46acbe512791aa63548cda8f1b051c3c6452192be1afc29048c5918a23545738c8497131a3c4764b879722203a5bfc3ed08652dde27387fd0a612d260838996965f095412b8746904300cc410428392be1ad414187290b0a0acc3524b118dba1452580c053064a032217bc32505ed1e2e4b0869510ca09021a8c78b06a12bd634682408b1b2f4c2c68b26908b2d8459e44e192aa26cc270833e905b16344224241905a25820ffc24103fd2b86336809695a701d441d41c583160712561c953057202b2518ca3112c1297e3fa86bb0f1d1a26359868915a529765da8bca90eb21c443a896e949b19e431d4a2198f21e6c5a44a0392c6062c43e414f829e27b232bc6650cad0a2e127828a8c7f171431f49fd92c222dc418856312b127c63738b22893b125c24e44b3821a015441984b31675278e45c83e6928325044ab494394be250a4e2c17d0e65263e27387f9096125f63fc896892e3256c33584e7045925061ef8398920b01ec33d48fd8ec62f9a43ec96308420ab22f0cb8912c50a7e19f85e1053d201e34a83428517091c11c8806841f0a2c107483380aa1a741cc482d905a278c41948298ac616da413c27f0d45207e37388b70e9920062cb815a8f6323ac4b7466f91fa19bc46b88008d53291c66e456b91b22dfa0d3c1a70f62294a0b1c7a1172219d41f6892d0c32256435481630352294c00280ce85e30bc44ac44cf8ad6133a403cb2f12b91bee37d838a8f93232429647c592b2196c559478d8216044437687f50e511e2e4f887068db3320459b86d9191d1bd60d486f48a5334dc4828528841f083c13a47658e520bac398475392aa1ff418c428989060a2237ac7d314a6256c00181a70681192e08585e10b21190e4be8b01142513fe4a3846b09fe0d0a2a6c81f0a99004601880108953257c2738903095118fe42389fd019d183e2c98369157e255a2c6c18b0aaf25645c88a5c89a70cfc35d8ad288bf063423a444d92be1ad44d344459022000c49e43f792c2158c45c8a0903d228ca1f7c95f08d61ad43aa8a0a86bb016c4ab435393261222154c42905590a7e52c881684fb264c28a41f78cf2209a0e4c3090f29061e46988db012d04c62c685570c06100a097cbcf00d3095c14f405b92c2016c098895f12c2016c22281f70ea6256c1ae83d70c9618fc32186510caa04bc21481c900d2142428687c50f7a1f243b2875512c6))) (q (q (ReplayFast.packedGroup 6 0x331c408885d09210ef61eb83bc948b0154378891f1806256c210898d15322bc21dec34f07790f0e4af85af12ba0f0c45c8a4495ff056447c4a45893216bc57f82a51336247c5228bb916ca1f8c4a94b658cb6158c2c98af114ea28242d686f90d462d9413b4bb99806256a522c98d08521084522895a95ff01546018a9912b5176e4ad890309ca025c2ed4ad397562fea332c65b1192158c5fd420b92b6173426f861f0415148648184e50a41196652c8bb8800f1964332861b000d20a632d8593105129162e6866b12e229144c9834304362964372417d82fa2b4a4fec76f15551df64928aff132e1df434945af8b5e256c210898d054a266c4fe85af12b61f8c4a949fd8cb6158c53a8be50d1a2b2c608498d86b20ab22d7c2a5133627f41ac895f0552173445b85af12a62634152899b12be27f41ac887d0552173445b866b09ce25c44ea849713560d0c34a86b50f220af42b1852c931b2d744aa45af8cb6164c2b185af132e1b844a88be5068619e434a86b509ca074c29682bd0b3d24ce47a8699131a1f743aa89790f0224ca4fec9530b9a0a944cd8c1118261734152899b092e27f2609cb5d12a913f612281cd09f9304632d856312a228ca607c24f0d213036377829493fb196c2b18a09046a27f25fdc9e7056a08d21dec12707792fde12b887e92eb25d44024be980aa1a740b2419f833e0be2519c9610b2622e42b18a0914652dd65ba8488962705fc0b64a5f968a211c52f436786ce2c4a5f3c055021e05a25dcc4d9067d12d64ad890309691b8e0f28127054a2b64034825517711af637187610d7914764b088150a390f0e11c84410785253e4b08951129d2f36115834297932eac418494f9222253a2e4c34d02fe1722347cb9910e9018e4aa832500c61a3a064c6b5128d018e03180c8967309043338b38978f1b9c2cd4bc3916e19e44514b81847e233a45dccc712be234c38c86a9191e339c45d4329970220420f7c41d065207ba259c6f1123e164c25947f7977e1fda0d3cba9034e256a420c5bb10811b6663286d8936b31b44da46d985361b644238702853731944ae8c810db22cdc14d8702852b126414a4bc1833e11ba2d7c17b02ba16ba5c0c5bb0d512c2e0bd815d0b552a56377829493871c9c17c49b5920e270a2aec55d0b69069e5c889b503da069c54a472399661c8a459c8d311662292534c8f512c125f60c5896292db256447a888291cb177c3558c6512ba2c3414d840a860f0a941838332900729a469447f7971a200c4be452999a623946738539150a14a2382c41d083225b2058c8d90fed02b64a9875d016202b401d87048b2f165c45147c98f922582178c65b00ce0bc419f4afb80f602b2573c4410bb901860308726825b04b4205496992be1ff44b44ad382ba1c22560c1e30cd606f220fc41f12bd0df61be89c90701083e107895c8bb319ac2ec408787be021a51cc8c9122a23c43f08b0a8d171a2c4a9499b8cce24e23c4c95314721e22153c33d054e087a2edc6151336184a150c9f5054228345f1882d17622d745a285da951b34fc43b8d40877b0ef45f44a639582298a470cbdb127e238252fcb950e05270e5c6897d127f2b9c64047ff8bbe1aaa357c63b12c11936008833c8c23198c32d81be8417185409e861083f307e4105861087db0fb449f8b5916fd0f662ac83d913860bea303c95f09ce297a2eec1e50379105e220819e871b349466988e90a7225846998ccf0dae0e345428d3f1a821fac20b839f14d105960b2895683db2e440f689588ae725642e6865b1011124647185391a662e34669853b19ce333c5428cbb14a22cdc1b28c81073a31b43818b7a87ab18f457d89b283db2a541ea87d317521c0a060c0df01820df20b9c957073216840f681730ffd067e4ac824508da090c0cf842117020fe41ac89610ef2183c4ab88b907fe199c504866712c2158c418865b0c9a1f8c5e6419f884228941a3823f048a11b45c0830b0882257c5468957021a17d43f181df1542256433180c707f22584333835907d628dc45c898b14ea28241f38831042e1c0411a825d0922198c4b083eb10621ddc1f3895914e6132c0cf863513a11246569808100ea020c16985a504f21a8c35784910ae6181c2ee811104ed181e30389b116112ed6220824312c223645c08247173d2eae33383fe974325643778acb067e156c2014b9f8c1e1a9a20fc7f50409106e20d841f14352e762c989ca97270adc4a88b05868624445824b8b8d56033c3814a6994d21114671408792ae014c0f28086941b2cf4506836a8fe31fc45a9c7db0fad2c9e3818a0d0bbd2c063ff834102fe16d254ec69d07b622a24e8c66307d617b24c8c95f09ba264228dc8c90a350a26144895c8ddb042c37689d09313210c4ac86670ac626223dbc7b7058928ae3d08a2a94bf257c3fe89a694872dfc38147418e82251a3cec6990fba1c32290c95f0ec614822d3c79d0eda169c2dc858a86d70dac49f8b59172928d64b089cb14ea276e2418678937b21b45d549bb8cea1e8443781a91819263e33a87a110de28ac606497f8b9e2a72150cc05054125f664e89bc92cf327451a48e1993a2382496cc9b146923164ed88c4920f276c64348fd920e23121eacbc9164d002e1ea800a86f30de45cf47a186f22e8233ac3790015177e3d086748bb71e845ce43ed87da) (ReplayFast.packedGroup 6 0x2e0c3ba807f012a254c4aa802b03260db203fc0950316001c4a9805500fe04a44a9807f054a0c3c04a412992ba2c7409386dd163a0c24152895b11b2205456682f912be15641d286bf120627ec4e2820b10bd01fe4ad8007123e01fc003809500aa1dd44aa8815077a15ac094816080ff257403f815912be1bc440088d9102a1fd435f890316e61af44e2885f1492196206bc7a1170e20b2054c4f70ad1001e04a818b012a001c4a9805514aa02a45fb82550e8d02a602a8095000e053465980d7092e05944ae8c6302fa2b543cd87b9158a0eb45ac8b61167a1e840d4882d12a62e0c63c8acf171a19d443788c311fa15dc4ad87d3174e0c246778d33031a35346b78b9117362ec469281b7024605b40b8817516361c8c59b8c8118da2dec32d80a90e0601ec2a287c7170905f64a98309054a0bf405f898100f6256c0c6865b144e1f1c0918aa7026105964a98007054a0c3c04a41579a7e35044398a1f10ee14ca06bc0950316254c0038309054a0be404a8b2f01ae05ec0ae882881af055c4ae8d6f1a9a1e6c0a68cb318c6254c0038955170631e404a8ac5075a300456b8a0d0f4206a44168acf171a19d443788c311fa15dc1848cc719a623a44ad895f19de34cc0c6816519ce2a1421681b31576194c59f80d682cb254c46a881101aa158430e89810cb624120abc953000e0a941878094829b02540c588f512be055c4ae88b70d320534606855b103a18c20a6c00712a625543718953012a001c4af895b02ae255466387a512ba1e6c56283ad0cea2e9c3e9888518c6300456b8a0d0f422e1c461882d11fa2e0c63c8acf17b6238c45b86dd0d3205f46a68d6f19de34cc3dc8b91029a2e6c5d88b7b18da320459b896719a6339c542842d03662aec58d836514a234920abc95f000e02544a9805502ca30341a48157061d0596003895317e225520abc2b108da289443f414d9722254c5d38ac50e062d642c140df92e209f2003c095000e062c4ad40d786ca349452840618c3e104202dcd6f1641001e003891f0a12249a003c095000e062c4ad400785562574373891f0b26001c0ab850b00b62f0a003c593012a247c0d981b7055625743738bcb12aa001c4a9805502ca040c08482a506122aec3ca80df024e0d3c0b68367029a035c030874281bf02544aa89530612164c48f81b3157606dc155895d0dce2f2c02a816502061e544af8005021a043c27e82ab12ba22dc48f86c906b22d2c46d88d30e2202540c680070cae06cc373817901be2f0c0a384950e0e1c244a387e10fb620ac417882312de17c42c588fb03f20d0a27ec1b902d90d9e4a98309169a04d4393820282ef0cfc33c868d09a5037e4a98309054a295c03d84c901af254c4c080d901ae05dc0b8814d13be2a7c0ea80de8557247c04a82ab0a1226a2155c36706b225543788953062a00e448f809500aa00cc15284fd012a015409482aa89fb2f2c0db81b302ca103c081810908ca2bac245c20108b9037e38280df0c4910ae1a7892a86cf1bc448f83bd15e10aae4aa81618066254c18a819503261d1c0988805144a081c1534131836e277c0b6400782620254003897d12b504c64ae86e7116e28f40a386990fba1c3448f87190e2e04c440e881b14920d9a098c95d0dce247c484412585561932015c1250055001e1de813102c205ec003895f08721fb2200c91f0cba22d42004269916e1f745eb4131812a254c01c88f5031a0c2c5d783ef0ae60d0a04ac09511ea2914098881504d2196c2b188b90b260f9c4ea895f181a1afc2ea855308d62c1426e879110a509a60988a4512a616bc4ae8269012a0154215895b12be30341a48bb510fe067a215c131148a203404a4131948a02542d784fd0cb6158c45c8593146e0f9c2d9814704ee122c215813112be1ed460686790baa12ac115856e826327542c9865b146e051c2b188b907ce257c3da8c0d09ce19e432d813113b9067e185846d033d13f64a985af12ba02541348a4500aa257c606834909fa2e5a098c131089913f627e8952948b254c2d7895516ba228632d85631172164c1f388a08e231c4438c8b3a84d309a40bd815d105125b6329862e8fdb257c3aa891f092a1bc437787250cf22f7c364894b0e3e236c45a876d141509a604a88f50b5e015448f87ed12a609a45ae89548fdb196c2b18593146e051c3148c0312b61fb433c8a990ef11fb632d85d7098e17ba134c95f0ff202543aa87b50a12254c2d7895d0072247c37884990dde3034392830b04d20ef456586790ab62b1c0e687d90fbe252c08787ed12b60cd44e9896c914318a42d645d98bb22552414c8b91051025645082a5012a254c52288a1054a16bc22d895c948b205445c8453048e236459848a194da02522dec5bd16591dd6601895a8d170a943ba4095812a05745ce89530d162d744aa468b892e02562d780950d16254c04a8b5d12a91a2e32d8593146e18a60a38b1704ed0f0e5be8a24812b257c52282a507862d644a985af12ba0c5463283ad0d162d141f68b7f1ade1e845c8880f173622845c882a5133633bc63c8d25196602544ad8ba70fa617345d88c1108b62f8c314898d1a9a2b3c2bb8b6491432ee443e47ed83be2fa4450468b92a61fb43454bb986ae067a345c2a5133616bc4ae895b0b9a158c297868a96cb256c33585cd0fa62e9c21489ab12e2)) (q (ReplayFast.packedGroup 6 0x54e3bb8772825f2b2c0a989228123258c04887e300d1049e1de89628123258c2b1865b0ae201a4184895f054a0d3c607883f12a21b1417f80910dba23242c98382812304e41528c0f00d225744688a6d012101a6034843d12c503364ae86df096e1224240406992b6257c03480cd12aa07ec3fc81590a89033612788ed12c501a64b18069019a0d744af895b02b21d4a066c34f12be25543fe895b0cd6139c06685cd0cb6158c093824704ae090c12a895d1192056424384b30e8e119a093c65b0b260a3c53e406980d2049c52a8962824f095412b8127179e258a093c24312ba095412b830912b6257c4b182a505fe10ba034c963025e06e41a78069024e0a941eb8bcf040600640a741b9825e06e44ae865b0ac6256c4af8963069e0f5c45c85930b5a173401d82a513c21fd41848139157a10bc1018057015602bc0d981ea825f258c12a812f04aa095c0dc895d12b6257c4b182a50fea10be32d88c90ac6164c1f385cd0e8e266c6088951132e222c58841b987ae256c4b181ef054a090c4f0831f0cb6158c45c859317fe258c1a785cd027226641d783b90f1210640dc435392b6240c25a8352819b247c22380cd03f72e0c4b140cd8a76257436e80cd12be256c22381590ea618f432789550ffa14ec4ae83090cd6247c2e68963069e0a94319842f0a02041c0fd84b7111e18020d1c1a307a22532280c95512b61d4c28087fd09ce1ba433585cd1356162425b873107a214f435d8b0f13020d2403a8bb68a77247c4b1824314f903360668962875332cc65d83a9199e046c29d40cd888e033448f8a7d04aa04ba1d4ccd311d214e46598d3319761c8c36b8ccf0c5e2a144868b42819b192c4ae83d7123e111c4ad85cd12be196c2b188c9113a227c4478897146e05641f386850e6e1b4406688f51512146a066c03b0ac6196c1528309159a29f41d486c506ea199c03d82d1059a02bc0668056885f256c33585630cb617344af8633085e17e44d5442f92ba23242b1865b12be001c33584b707ce12cc3278b768287050c217464b923e23444b1463392b62d244b846298d5a32f22ffc5990b81142e373850d0a1619445e14229842e08a22fec705138218ca1afc873151a0d7c34d45f9820e25422e0ca590fce0cfa2d7c169094a043c0f18a128b17256c47d8a968ae71cf458587308adf1b04467456b890a26ba2b4c8eb0d8912ce242894888cf0aa44d58971096d0e0e2da83e704b2056425b41bb92b6043423341b9855a26240d9845882ff040c0bf8984836b158c0da81bb03721e4c0f5c99b0a5d04b663c8c65025902662fe85ff0f1d02464ae834f07ae12bc24d8421021a0e0c21f895f0fea1b040f5810d009a0f5c37889d9012212cc1a087290696222c5d9865b069e212c04c8ab91465158659c88308aa7123c13b412d825a211c472454592aa142418c4491998e1242294c815182113f61f38b9289031204384449596b2290a22ec95d117e0e82208c1d90bf10efe54683bf02ad0eee631895d18f21e6c5c743a192ba1f741d043a598da28821b3c73f0e7a00d4579414d923205320eac3bb03a90d960d18530856323ac2e14095908e171404a42ab923e207a0e4c92d127e259a00cc021003e00640e4895284fb20543bc426d918a05742bb852880bb0174136421398f223943cd83dc82bb31e45df815c84171aac0fccc6f190225ca0bec171161905de4a9830b040e11720b8c11b023a21720b2c0190036298a0b0c00712c505765c68bd913690566003896282531e744ae4095954e033a03fc95b0fa62e9c5948bb116f62e44381404b82ba18a2003c0950316012c003895312b6300c5c1404b812a062c4ad807f12a6255400383251599001e04a818b000e254c4ad807f012a295412a82570e8d001e4af895312b6001c32d807f012a158c45c8593139600ec0a385b300aa056433581610dba04a448b891d06120a9417e804b02e20592025c2d70d3a05c40db81b303721954207806f0426012c0b68b0316a22c020b0c95312ba0a941874159800e164c45c8d6f1a9a257c4a9895b0cb601fc6778ac5075a2d141f687a1035219d44378095105a0c4c5d38c791396051c2b18b590b660f9c02a895515ae22844fa879b198e237c0ac8cb3054a15dc0bb8917123a05f44a9830912b6001c32d80950b26272c01d88b90ac616cc1f3818d00aa06dc0d981b900de1324025816d144e1f1c0b0417d85ae06dc18781b918c6012c0b6816318da26d446a85c11902334c47188ba82ef01fc4a98955012a001c45088b90b26196c2b183e71396051c56686dd007606345e18bcb036606e420784c9144e1f1c553805682e302fc0d9840e82cb19ac32d818d0a022c0c0db81b30372103c264816d0a8219ec2e3809682c32a9c5804159831a1f1447a86990b2628d2094c8550a022f0a03fc953000e164c4e5803b028e02540c6891f18061bc4450895f005607dc5e18177156e043c0db8139106500ae0c6850b14ae06cc2644007812a062c003807f1706254a003c95b025219ac003802b12ba22dc03f8815012a06344a9850902b2093c3c588ed12be1fe448185d916b50566015895d123e0534094895b000e142440a86e70cd622dc40089f115fe026c46b895f09ce166c3ed8aec829b1f8432541298252255403f893712a504a6015895d163a001a015c95300fe) (ReplayFast.packedGroup 6 0xd540c8845310962b74012802702d205d40a5815100de113c0b98b01013a0b52048c9e70c62085c34681630a5e199436282d300061cf424283050b6e170c3f987310d8226041be807d155d019e004859316b2002c350869d0dba1b2c3cd8779123a245c6b788b90ac6196c677895f12c60a941848cb31a6600ac3dc8d4d12b62e9c3e985cd110a0bf422985591a4a019c08d873d090a16dc0d0817b0b7e1aa40908cc701ae05e424282a51336199c5ac879b054a32cc69987b90122331c06c80b3075a034206bc52f0c62085c16986c5148e025c40980190dfe0eb431780d116b9019e4ad85cd0cca3494184895f0012258c152895b0b9a0bf42ac85930d421a7436e86cb0ef2247448b88b911d6019c4af800912c60a944cd86670612196c4ad85cd05fa2e9c5ac800b0fa6221436e879b1ade164c45c856319de32cc699802b0f72353466380d7054a114c184825b047e097c01a82cd00e62df403d8add06ea2f544f640d781ae318c6638ba70016256c3e988850f3631e4659803b158a2e441d6837916c206a459e88c3105a237c1dd857707522884636807f0b06073405f840e81af16dc0bc8181016603446028ad7024606dc062816c80cf255433584e700ce0564243853301ad058e3248591159504864aa84e70dd1036612f83c281af12dc2aa84f715ea1382068cc6318f22d8459e87a101ae2e1c18983bb159e23f46698bdb165502ce69f8d4106ce0b72048c12102122612015c963088200244b1802b0b2602444ad8421016603440c5898d0de218ea068c963170600aa059c91f170502460048963054a0c2401583df0b26272c01d88b9130e17345c18c0312aa0c9402983330d2207bc06581dd12ba092c12880d901662f4406381b5081210341f1402b801202442c988d90d4e00ac1ac87790896247c58e824712ba258c1528ae28123002401583590ef2247c22588b90cb6158c2c983e712be258c1ab809111ea1bbc2398a3312ba132c0a1895b033e0d1456585ee812300244b1802b13920d643bc891f089622e42c9865b0ac60f9c18482a501222ee44ae8be503162b4c06883fe8123256c01583590b9a30444af800912c60a9401583590ef2112c4cd8ba7168a0e1c33a895b0fa6221448f88b916b232cc6928cef0cb6158c2c983e7130e247448b81811ade31e46a68b9106f206a4048895d18c61e6c46188df07da2dfc2bb80d717362b3c5d8849081a327bc565409192c60a94187899a805700242c9802b04fa236422586a70d3e258a02bc31106160a22015c963005611040c5887c8057258c220865b0012164c4ad8091156a1de440d80570056257c32d85930b9a22e42b183e712c6076c4ee89fd0ded015e4d980d08057258c220895f12c6076c5a2838715ae0dac3d081a9174e19d44ad87d3110a257c004896312aa2b14150831302b2024432d869f16b227d41528cb30ef2206c55a8d6f0b26272c01d88b90ac60f9c6a6802b12b6258c4aa80910cb6173434f85931172060c1528309139600ec4c3856307ce302c0da817f02c60c24333899b018e06cc11f820100ae02aa0b1c52f0d8a02bc30489468057257463183bb17ca23f433c81630aee31b45108cbb049e292452c86590056124c25b899b0dfa2aa2127ccef198e0e320edc5590fea2b3202bc05713c102464ad809103b5090e301844c84771ff440e855506861a5c35a8849057607ec4ff872a846f17344ee84030d6a1d043984091923e112c32d85cd1172158c2c983e712c6024456684290ab20adc37b876f03e1076e48f891d122e112c32d895b0b9a22e42b1859307ce257c4b18309054a1a7c17e8559012210a40ed84e70cd6108c4a387410d6a1cbc3c887a7030d076e5ac8b45070e2b5c1b587a103522e9c33a895b0fa62214225895f0012258c4aa8ac505420c4c4fa8091198e10a448f865b0b9a32cc45c85630b260f9c4c38917123a06046778d331ade3534322899302c6287c1368d24830320442dc8328825f257463183a48123247c22583090cb617344b182a505fa156434f891d122e22e42b1859307ce210c3338c110d8a056444387410e590026004843d12c501a601d8ba4801300241a789628013258c03487e312c60244004865b0ac62f944648069107e28c43468acb0a51049e2da83e717750246004806912c615c446485630cb620fc36289510b2616d41f38259100e0f5c2b1883f093628ec3e4400992ba049c4b1812f001202444aa895f0302076c2ea85571529076e09781811172158c32d88f5102a164c27e41818cb6257c0488955025e00243fe87b511ea01a41eb84af0d8206040c685d50ece264431b8a33111605643944181825e23d42b188b900d20f5c24d865b0b2606e434b88790a5904be4ae812712c605644ae856300d220fc15282431172196c18582371462085c09783db0b2609cc5ff898704de26dc10783b9051a268c20481db049e09ec11d818107462054519834b0bed093e034883f046e14a2097c069107e22e411b85631462196c1278271051e175c097428f80d220fc11b8528849f257c048895511b2101a11bc069107e0a942b1865b12ba0c2c048895512be0f5c210845f0b2612bc24d88b90a5e1b141f3898712a21b041f082590ac214b41a18297113207ec11b88dd109626320fdc7fd0e6107ae3fa83d883730f9c4a882b70685))))) (q (q (q (ReplayFast.packedGroup 6 0x91c35f86770c6e07ac55640078016256c400802b0032001c00486e70f962a440e6895d10f600e422c4009800e091c4b182a515b1001e00c89630882002c4af800912c6001c4ad85cd09ce19ac4898035054a0c240158b830e9e14242a282c5006500d630c881511b21ff459888b50975006600c8963054a091c3788ad8803300ac4aa80090016257c4b1801900a61104019401992c6110400c403392c60a94184895b1002173440a8b8314e21a2c48f828b12ba026c34e88d705561b6c0a68599149211f452c85db0fde2d4a00cc95f00161afc46c8963000e076c394400b92c6110400c803312ba257c0058b6f006a29544b1401992c625542208019006a23b44b14035806a00cc4ae895f00162dbc00c896308822e0a01ac9630882255400c824b005611dc5e78962806700ac4b187e312b600cc01580350a120734335895f09ce1fe44b18735057211040b0403592c6110400c823912be258c005895b006619ac0ac8adb061600ac23b82fb0bce11bc19385590eb60d244d981210d66173401c88f5039a2d8c5af40338032258c4aa844112c608e4185802b08ee29c41578bce803300ac4b187e30032002c4af80090dde00ac4ad80330f6a19ac27387fd08fa0734033800b12be0024377801912b600cc01a85cd0cd60c2c01581cd00720cd439a87fd09ce23d403f82950ab6207456385f10c06113405e407f8dde1ed423e87fd09ce19ac2e688f50572048428289b30a8219e42ad83730d9217c432e88af13a5019e4ae88b70dba228c5e1881d0a0a126428b82b90076103a01ac66b0056073439a895f0ffa139c4b180db017e11040ac85310a1226cc1a488208067002c019895d12b61b7434c88b70b9a23d432d84790ef900ce4b184410012002c4af895b0dde00cc21c8bdf001227fc4af800b12b600cc21c802b02b2006401a867915e100d646988db08721d5439287f50802173447a81110a1a1bec5f58657039a1f64238876d078e061c47d883d0be2209441a86c8806700ac4b18bf112a90066015896300321f8c4ad40279ade34cc6638cd31656349200cc0190016257c3fe84e70cd61ed4225815913d21bbc47a802b12c61a7c013895d116e00cc184844b123e258c15282fd0f6a1bbc47a80bf130201ec1784033863207f4090863d0ab6068c0a1823a804f112c4af89630d3e0c243fe87b502b2247448b89e90dde00ac013802b123e2fc44b14027863207f409083d50c7a156c03d82370a7a260200cc655089625544af89630b9a05644f4800b0066112c00489630d3e27a400c869d1172229a00cc95f001610cc004896312aa112c0ed869f0b9a056448f891713d223d40158019000a2fc4320895d132e202445b86990d420d0c4bc80cd0fca061c5d040198056255400c8026806710cc22581db0d3e0c2447a8679110e0e2c3428283007606745d7834309fe202406d8be0804f048c0a74025821a10841ef822100ea0302005c96300561f8c019895b0012002c0158509039a257c273866b0b9a1fd41848963088205643a982b915862d74013840f00f601d40c9895d007600bc2e9833d004a000440e8516806725540058009123e00ac4b1802712ba142c4b1802b001625544ad844116ba07340ac8193032a048c0158abb00321734004891f0de2257c3fa8963054a196c2b188b90b261de455a80dd1166195c0c183590cda27b401a8309007200cc512848a806b25741c7814d14b21f5c3ed8ae10ad225ba013c44116ba064c0ca81cd02460a94184803900661cd40bb8a25100a278415380b902610096378891f116e165c2ff86c88017258c00584411705002e015896300161f8c4ad400b92c600ac3f18963088200d4012881d1036002c4d9892680171f4c004803516b2002c5d3888500ce318c56b8c0500561ee45b08b3d0f4206a44618955198e257c4b18d6f19de353456282a10b0601fc0134067806a009440e881b00ce26cc493406792c600ac5f88954806b258c01580c716b21734184895f12c60a9422582fd0ab2024422980251126221c48e8917103a206c1ac806712c600ac3f1895f006a19ac048830912c60a9422582fd0ab2009444988870c02207440d89b3001617343e9891d122e35bc1ac8d33174e037c4428a1d1a4a02cc4af84e70cd61e6c184800912c60a9417e855919de32cc01587b91a9a05641d684bd0d0a14c43c3873b077e331c66e80d080cf257411f806701ae26cc33584e70166263450e842312e2264c310861b0d9a1ad44a3849706ca1a1206bc96312ba00ac5f88954818f1f8c4ad40b392c60a94187403595ae301401587b916c22cf43d0800b10de112c4aa8cc701221e6c4af800912c6009444988871ade33bc6598d331a9a0564342873f0e7a00d458d88d517e22d740688d24813b0d5454d4025804a258c2208b828123258c2258b82804b258c2208024804f32cc47e857718f231b46408cb302ba3494699838d19762cdc0b28171004d019e1528309048a2ee4477402592c600ac3f1802512ba00243bc88b90ac6196c4af8963054a0c24015895b0b9a0bf42ac806712ba258c1528453047e091433380c680cf14bc2b08a09046a2fc432a85d8804f235458d826c804b00243bc891d122e164c45c85630cb6257c4b182a5061200ac36e86a10d3a019c0ac810d012204342108563054a0c243338ab91336) (q (ReplayFast.packedGroup 6 0x8142de816c803f1104003895503ca007c0968955003e024c345895c825b071c2fa8133032a2e22064cccf0e2a0802049c95f000e255431681e5003e256c0da87f5004606f40c981951711008e4af813b026604dc22b81fc803f11040038bd315ae25543168b4506d62e445cd8bad003e31946368cb3180a1e840d48b4118f2019c4dd81630aee331c0a8895f12b61f4c5d38d2512c235344fa8b59172a1b6465d8ccf02b21eb41008715158a04b2010ccc712be34cc6678159150a1bcc48581a702e1007e659800717a62b5c60289550c5a2d141b587a103522d0463c8b9117362eb403389bb02c615dc663815112be256c3e98ba712c234946a689f504260a9418a879b000e06dc4aa81e5037a06346598bd315ae30143168b4506d61e840d48b4118f2071c5c88b9b175a019c4dd81630aee331c0a8895f0cc634cc4ad87d3174e25842b18d25036a35344fa80c90b2a163c5ac8a590b82139456281d51976333c0ac87ad0046199c1f9841312a201ec0b9801f0042034c057826702fe2ff43a34023800e255431681e5036e071c0da895b12c206f437888b918160c540ca819312be1fd4331856312aa1d1c40280a1040e000c39e8573161601cc01186c10d0a1a74049421398c631b45108cbb199e05643d682010e2a157c3558ac50bbd08066998bbd0de6242c0988405023e15d46a28d471a7e35043f58d35073e08020bfc20705a60b8c2b784ec82e7025431783dd11fe1c540988bbd02e503260db800712aa07940de818d12be071c331895b0c5a258445c8563036a24d41f384830e02032433383e90a5a08d440e86b5057a296450540c9800e25543168961117207940db81c70cc6158c5ff83e7037a06d4378895b1812028618a8195031a257c3fa86630e8e20141038167138e028403d817f01920dd20dbc95f0882331c00381370266115c09d8cb317a62b5c60289550c5a2d141b587a103522d044dd81630aee31e46998961117234946a68b9117362eb403381510426331c659800717a62b5c60289550c5a2d141b587a103522d044dd81630aee31e45c88b9b175a019c0a881b50fea04dc0998457027634cc4ad87d3174e25846928d4d13ea2b142ef86ab18de29e465d8ccf02b21eb40fe85f5032a1d1c4028221196630145a2836b0f4206a45a089bb02c615dc63c8b9b175a019c0a889f5174e2b142ef895b0fa61aac6378a791976333c0ac87ad1a66353418a8a0f040e194c59f88ff026200d420280cf0682047c1a685751a8a1bcc0db8bbc8443157c38a8bbd0de6242c0988405023e15d46a28d471a7e35043f58d35073e0802109c95d18ca0c5463682130bea06543a38805040e088400d8653062a283c011401b803e006a011c0350681006e1a6801b00462cfc0be4221968a0cba0becc6518f2256c3e98ba70e060a6c3558cbb199e05643d688ff0262101408f85751a8a1bcc21a817d1779084e6028b4506d61e840d48b4117362eb40338d3312b6158c4fa866303620f9c4cd828100f6268456280d301aa075459f88d5197601dc667820b8f5a016e21a805a840334a4222815c83fb258445c85630cc606c449a83e71336120c14081eb0d1a1a540f7cb09128e0c820f5c9611172158c53a852d06b2207440d8679044e287452c84e5096208d20eec7b305b21eac2e18bf482fb20440be871483ab0dac5cd895b174e2eb43e985df0415068e631895b0fa62e9c6598b9b175a31b45108cbb199e05640d18a85163210b44858b2482c31aa454081610b7e2fd20bccb1902f106de38a8b59042506d6003895503ca202c22082a506120bf452a869f0ab2257c4b08563117202d44ae81b50d7e236423d89fb164620544e28b1f0b2a0da4550864707961b0c1a983e50cc60ce44948bfb11e20f320daccef1a4a25540038441198e32cc4058ad70c5a2d141b583b317a630143d08b91101e2d040b1857712c202d41dd81510a72257c52a81b30afa062c040842100520ab20d9cd3306d630143d0880f168232cc1dd8c6312ba25846928b9b1a9a2eb46368a211976333c0ac8a850de6242c0d385750afe047c20241a79a6635146a38d3f1a821fac69a839f100502d600388b90ac6110452a8309054a0bf40f2830f047e2b9c5ee813b145e2ffc0098075016a02ba0d1ccb314d627e466d8cdd121a1c5416f8b8b0abd05a621a81688343255400286b90769067610886b683231afc4b44171826205c20bdc95d01a601e41a580af130205ec01d823082ff0b3c166807b0f8e0b64502808309be15ec02a84b682f701e4069854f062d05e66a2817182e210120bac8d9040905ce0b4840482e315d408f41698726047a0b2cb750e65058e63c88df17b223f20b0c811030215720aecce30655056666a8ce882a3334c473414f8cea22120a6c86d1109052e33a886e828721b443741319ade215a090cd6f10b1047e6b78548823701ec26140df929e256206ec93312b90366341856081af16842d740d182fe255a066c5c912ad031e373826880c301844ad40bf834e2562043c08712ad02e608886ec816710c40ea409b85462e02048c74512bd01fe08f83ee8023003400840678fee057201aca25054d00ce46c8a108057082c65d40198dba236445f8af70d7e1e8c2a68903091211ac2cf8b5509ca29da003c9610056258c3f18006801714ac29983428013) (ReplayFast.packedGroup 6 0x7c4b080a501b9032e4aa81e502ea071c0bc81bc814b206c449895d0d3223d445f87dd122a246c09486730dd60a4c5848a14809f064c4aa805303ca0c94027846d00c6032c0528a7082f3255402782f682eb04dc099895503ca0bdc192846d03860bf405280ca82e711040038009002225540f2817312aa0024008819306d905ce0de813306d905964ad81bb0316027455f4009888200220adc95f0f3e0c6a022c6ef0096173c022856311ea22e43778148827f1bbc025c56311ea2acc0b4401992ba2fe446489790a210026025800712aa079400f895f0d7e002409f8139057e071c275818d0cc6256c0b9890302b6257400c87550fea1b9c0ba4019803e001c4aa8009057e0794025813f02720654275895b038e198c0c6817302b61c9c46c895d12be1afc36e801902ca1564568415b92be240c35f8bc50eaa2364378841e8013012c4af86bf003e001c4aa81e511b2002402588d9003e04ec099813712c20c0440a86a712ba1fa4123846e8013071c27581bd0cc6256c0c689030b3a00240b9815b02e225740b280190ab21d6c23182fd00ae25820adc15b12bd05ce30e8b1482e3064c1878c0b08d9056e3aa841e8097007c0ad82b3000e25540f2804b027213ac4ad81c70cc60afc0ca818d027e18b44af89610ac623d40b9895d0dba232434c852d08f205c411a4173886e257c5e2807f0dde05a20b8c72707122aaa0adc00712aa18b40f2804b057e04e4275895b038e198c0ca818d027e007c4b0856311ea265c5fc843712be1a9437788b902d2056c03f8bc482d307a445c81b882b70e84558830d1385012e0258960809b24b402681c881a32f6c470804d8f3629ba025cad7000e25543168b4506d60ecc5e98c050f4207945c8880f1682058c5cd8c79003e27d42b188f50096071c27581bd0cc6256c5d38bad031a2fe43e98bbf065a2b1442e85df17b61aac6378a7918f22efc63781c917f210dc0c688b91a9a257c3d286ef03d20f9c0dc8a1f00fe33bc013404b800e255431688b9003e23d42b181e5027601340ca81bb03862f740518bf912be0f9c0ed876f00962aac1ac8a22809b001c09b8a2f026604ec00f8ad712aa18b45a2836b07662f4c60287a11722203c5a08163173631e44fa895f198e1e940268137100a034400389550c5a22e409d85630cc60f9c0d8801f026e201447a804b01450346501895a809b07842fa895b174e2eb43e98bbf158a177c3558c6f14f223840e488e300ee1f4c5c889f5158a177c35588f5031a24944af87a5198e20146a68d3318f21a7c22b81db1a4a1eb4026808712ba319418a8a0f0ca62cfc46088ff161a04c465e80ac809b0134184896c818f008469240ad880a333c0b4408780fe23d449287dd010e0b04163888109e9021e04383430912121406340878fba257c3aa88b911ea0d34498807b098e1dec056858508ca087c130812905121c4c16b404d99de0c3c542855f085a32f447f8ccf026229ac0bc404b92be076c154876f0efe07c4554401f92be258400f8007087e01344aa82bf032a079409f80d1003e001c21f8139009a255431688b9057e06540f2813f00a6012c5db818d038e13ac4ad89030ac625544a1866301261d8c2728613010e15ac40b4087920625544a3808703410346092895c81271b6c0f48092809b2584025801f009a2552049c8c9126a056c241829e809b257c35f800703ca04fc21f82bf032a2edc09c84eb12b614840c681c70b3a236445c80d112ba01343a3845706b6000409a809314ed034645c88d90d7e1b6c14f81e901271e3449a404b92c2001c4aa801f087e0afc0f2813f032a2e2400f800712aa079409f843f057e06545db86f11172158c1a783d7027213ac4ad818d038e257c3fa804b003e001c4aa81e5027e10fc15f8195176e257c3fa86f10c5a22e42b1813909d6256c0c681c70cc6034444d888b07ce02c4333809281a3007c003895503ca04fc21f82bf032a2edc4af87f50de218b445c8563027213ac4ad818d038e073c4b580d10b2a163c4488a590b820c2427280a1069e0f5c15287270606266418f895b0cce041c421878f0e0a1b0407a80f906fa05b408780550ff6184a068c00712aa18b445c801f03ca04fc21f82bf032a2edc3788139038e158c0c6866307ce2fec33380928097257402684690e8e115c0008203119e081c360813512ba0c543318955126a07445ff804b01a226dc39884650cfe01e44d0413592be1fd4378843f0b2a163c44881e914b21ccc4e284e500861e3c4a38107064104b63e383750c3e1452058c663065a254428a40a18cc60cb44a88bfb09122c2c342409392aa007c1eb8007027207940e381d101a224d401d86630c5a158c1f3834f027e10fc15f8195176e13ac4ad81cf12d60a941848727026a0c0c4218abd04060c7c38280a1030a05ec520816c81032014501401f800e255400f808103162b9a040c01f12aa02040c58133026e115c402844108e9007e220800712aa079400f8093037a064c0ca8b88803f110400389550c5a007c0da813b0266024c096895f12c222e42b18663126a0f9c058868b12b904b62fa8195171102c64ad890312c2205445c8563076e1b6c241894714ee2c241ba84e5098a28fa049c961003e20544aa895b117206d40f288d90eae1fa42ca88d90de216744af890301621afc3fa8a5900aa))) (q (q (ReplayFast.packedGroup 6 0x174c3b184c90c46046c3cb803b006e23ec480817f05a61eac0f98b3f0b86060401540b98bea2f744cd81fd126a0f9c140807b134202e413b81eb01df1234228849f01de045c3b1882681df19e449782b5042209e435140b998f22e4456a8c0506f22d141b5880f168231945678d251172158c1f3895f196626f40b18577173634cc27387fd198e042c08985070932149c5ac820901c2039c5ca83f7125e287c04a88c111aa2d9c0f6835909ae2e344718c6d140613440be81450d462aa2046c00112be139c37887fd0cf20cfc52686cb0876246c3ea81750f9e182c47d82db0f2d02266638cb315aa30141bc836b137a203c5a081630aee31e4033815100021bc44af87fd0222042c2838499017202ec3b2852711b61aa40ab871d00550176003844114aa05244ad800708820a941878005001204d40038441054a0c3c2fa81cd0396073c3318a55048a08fc3b8845b062a001409d8133145e067c03a801312c2158c45c899b146e2ffc4d0806b01ca0214046808901160dbc07783310312041420e83c9131a29d415a82170e02206402e82d2826b06f4560896112be0024273800708820a9418785f5039a198c52a82450d3e0c543fe85631172266c14080b5023a0d1c0e981ad0269052622081df00c6105a09ac8050079047603d88b90ac619e453a80d9056a04742878513079e24bc4a8821104f22c2208ec9ad0b020d0c1fb892f0356147c2a984d6816b1ff40888113093216540a4823c800b00244af80050aae001c05a80fd12b6062c01f86f111b211040c58b9f12c103f64af81910b3a2962002c4410009036e37780d583d22932069cb09067e086c2a540d18ec621ea043c3590d5d02062b188b90101001600381e50012018c06880070c5a07940028087038e198c0de8171031a257c03f813f12c103464ad81bb031615f45178bef01862a8c05b4087810e258205dc9cf08fd02de18580ba810f001405b807f12be1d54003813b0012139c0f2862d0ffa158c45c86ef01a6001c3168b45000a07941f683b317a62e441c38379101e2d040b180b712be04e409b813b0f4a018c63c8cc7001206340c5819503621d1c2c68ba7177e0344471808681a7070c5ee80a317f2011409f807b0eee0c2c58489a10932036c2988605082a1dca05dca250605021e5c8838706f20fb44078b4118f22efc40288f5124a257c3788d4d0fa61e9469987fd198e0c5422b8087040e194c63288c10c5e31b46408b37039201dc69287ad11fe04c4202811f0aea35143798435199e032c31440b7800e04dc00481e500c605c4237846d144a1dc40618012800b302c00240af92be174c1ba8679128e1a24372860308750206167817305990016692896112be002400381e5010213ac4ad84e7037a05c40ca818d038e198c5c880630c5a2d145e984570e8e2014000820707da163400285950b1e07a44e78a590cb221ec08d8bf30cce0cb40578d4d03fe1b0409a40af840e0c541698b4516b22dfc05b88b90ac6257c4ad84e7062a1ff405d80d305c602bc18d803b135e0d0a05dccc719662d141c383790352050c5a0831302c615dc63c806702a2257c4ad88b90ac61f4c5d38d33012a18bc381802b0d5620442228c6f0ad6006a05bc16d018a08fc4f04005800e18b40f281bd02e2018c22b818d038e13ac4ad895f0e8e065440288b90ac600242738663062a262c5ff83e702ce199c209832100f6251c057800501762c4c2324081826e020409b813b062a00244b088b901aa0d54402874700ea004c05b89a081ab03540038139016a257c4b0862d1172158c69287d303ca018c09b84571a9a04ec18a869f19662d141c38b9106f200243fe8c79198e2f4c0fe81e10bea194c5078ba7035206543a38b3f07da2d0440283b30b1a058c033857702a200ac66d88d5023a19841f340d598ca301c003813912be258431688b90ac634943e981e500c604dc22b8d4d02760c546598b45070e2e441bc8c79198e00245e98a03174e06a45a08163159e15dc06a8cb318ca301c5e98b45070e2e441bc895f140606a45a081630aee2e9c3e983151a6631e4663819503621d1c3298a0f07da2cfc2c6806718da0544015893d00362d645bf40d583862f741fd899b07f2073c0e583e717fe03f4140841d053a01ec5c680af02a2034c05b80d507da20ec59f88d5173628bc5d6802a8103256c0dd808082f322e42b18bff02ce11642094167840e257c0b382cf138e05ce03d81728057081c6598d3318f201dc3d688ff0262101408f85751a8a1bcc21a8ccf019600aa0bac09b0f9e1b04463411d917e1ff466e88d5023a180446d81dc82e7257c1f3867b0f8e16944a386b51409032e11f82a7019e125205ac0b512c1018e0998193037900262208008809f1f7c33088f2803f158c40a83e711520b9c32f8661084d002600f8063001225741804009800e00244aa81e5009e0024008895502660db2027c1c7009e06f2052c76d0cbe12b42d940638882001c4aa800903ca05e40b9895d000e00240658955026e04cc00f87dd07be014c0f28063003e001c4aa817312ba002406586e7027606c409b8133117e02944fb8359027222940f2871b08da020c50e817480c717d43a3822312aa0c94031822909b505e60e3804f037905d64af87f50e42269a052c17312ba001c00480cb0dce25540b2895f117e) (ReplayFast.packedGroup 6 0x64c0ca8a25069e26641d783b903ce2a4c0c688b90ac6139c37880050ffa16c403e80310492015411e84870a061f443ea840f08b214fc33c88ad01d2150405788db11a60d8c250407d9172257c00487fd09ce158c01b800700822a4c00285b10056064c0ca8a25069e26641d783b9038e079c02e818d198e32cc56a8c0517220de42be81a902862f4c5a0831302c615dc63c8b4506d62e6c5d6806702a20a943e9874700fa197c33080910a06174c3b1811b16062fcc3ae840901d102461a7809b0d8200044af81c700b228944cc83af0772349445c82a509ce1bc43fe8cc70cf20cfc21d8119021e204403b87ad01221f443ea878f0f2e22b42148901020e234c525883109e60f82048c95f10221ff4378809b0d822d6456282a5144a080c10381c703ce2a4c692857d174e25ac5c88d3309ce0c5456a8c79198e2f4c11e8b030e3a032c06786ab03f232ec66784350de6242c04487cf115a236c469871906be323c6a28121080a047c2248d431a6a34a40ae871507ba281c2a38afc803717d44cd81bd0c222b0414080b50132163c52c801b0502257c2738503035a26b419081eb04fe251a00dc1e9003602440568d4c80372b545a28b59172a163c692807b198e32cc60283790352050c5a0831302c615dc63c836b17362eb4033815112be22e42b184e70ffa07a433c85c109a609e44188c65042e084463682d300360b8c16f892f0c5e02541a084d702fa000c24782770a3d02de26485d2806b05dc01a806f127502b61a782a881330a0445c856312be24d42d881eb0e0203bc13b40898f1e1e5c0838215149d01663fe8507093208f2015c009006e001c0208a93038e001402e8d2503260654512818d198e32cc56a8c0517220de42be81a902862f4c5a0831302c615dc63c8b4506d62e6c5d6806702a222e45d382a51a66257c27386f1062a1ff46a680590b2a163c5ac8b95005600c441c8055047a121c28187d5081e275c29f85410cf2042c455894b0122198446d84fa8057257c2ca858f14b2064c0ca8a25031a0a9427387d30ffa331c3a38805000207a44e784d9023626b40154059801200dc00380411526001402e8d25032606545128cc719662b546028b9106f215f40d4814317a62d0418981630aee31e45a2836b17362eb403381511172158c5d3895f09ce1bc418a87fd0b6201640448345006220e4055845900aa0ae406880988113198432f8d4d03260654512818d12be0a9427387d3198e1d1c402809b0d82022404685030ec6136408d802a80b3001c0e38193032a289445c8563054a257c00484e700ba1bc43fe8a3717fe02e403e883900aa08f428180988057287c02c817f11aa00aa04cc7d5149901f60ca818d0e8e20140bc4041800a017401b800703260654512818d1172158c4b582a512be002427386f1062a1ff43318041069e266403e85950b1e227c44d889114b202644c1824900aa183414184cd067e273c26c811b0a4a149c47b834301b219a4170868e80fb0d3c0e7866303260a940ca80b7031a22e42b1895f0012139c02e86f1062a00143fe898b126a0f9c05c807d04920154056881d103619e444b888b14b2273c26c859b13060a0c396852505960d0c17989650cd22e643d840ad875e0d3c2b1895f09ce02b43e88a590a4a10ec2fd83750d8a01ec4288a7f01ca1c12056c34f12be22e42b184e7015e01ec53f80d901ca148c11a8bed16ad01f6331818d054a257c27387fd0e8e02640008167022a207408b40418cc6001402e80371a4a001c0c98195144a06346638cb315aa30145c883790afa06a40a18bd316820c4c0b1857718f22d141b58b9b175a019c0a8895f174e0a94699800909ce1f4c18a87fd1a9a01f42ca858f16b229645ca8099006220e402080550216140c26c811b0a4e29fc29e80e11636235404a80770e061eb435588ff03f202b203ecd4d0cc6001402e80371a4a001c0c98195144a06346638cb315aa30145c883790afa06a40a18bd316820c4c0b1857718f22d141b58b9b175a019c0a8895f1172158c5d382a51a66002427387d30de20c543fe893517fe0f9c05c807d1072010402a8b1b11aa01dc3d688ff0262101408f85751a8a1bcc21a8ccf197607e435581350a061d8c26c811b0a4e2d6453f8b9501c2041209ac8b90ac60f9c5c8895f09ce1bc456a87fd149a19e43ea87cf0a4e02bc5ac807b0412297c5bc80d8822f199c089c95107ed02b60988cbb0159042e4af85950b1e296469285630de232cc66381e90cf2170435d86b10d0e31940fd821718da09d400d874b0cfe251c36380728133257c52c8195031a0a9427383150e8e2014000820701360cfc4e786c102361e3c3cb82d3020e1ebc1908947013226b2082c0950e0501f633183e7032a064c0c68b4512be2e4427387d3062a331c3a38805040e059c3338413065a254403d8811143e2684169807d005502e65ff8193032a28940c682a512be139c1a2849909061d1c40282070136059c13786c10cce25940fd403792c2001c09c8d4d026e267c099812302760a944af800909ce017418a80050ffa2f4c2b188b90172257c45c8cb315aa30145c8837917a62d141b589bd101e2d040b185771a9a0a9427387d3062a1ff463c8cc7031a062c0ca81b10e8e16345d38a25100a081c03388cf02f20544360865f0cc23494044808d0a06)) (q (ReplayFast.packedGroup 6 0x349429c81b2803706540c98bb71a9a006a033c3090886001c15282fd14aa32cc5c88cef000a25743cd8c6318f2331c4af800917a604ec091899f14522d1445f838706f2052c27888df0aee019c00280070246110c52a8a29133e04ec152895f00121ff4273801b0bea2f74027896080cf256c0c584210bea2f740cd867d12c2030c2b1898b131a2b541f3883106d62d6412e8a2b172a20445a080bf11c601060978040809f257445f84430ac6266c49a83e70502120c02581d3127219e44f78b0917f5012e4ae86dd12be1f9c5848321065a254405886210c36251c4ce88db11a60c6c3d3823280372e444b08cb317a62d141c38379031606a45a083bb19660fb42c6812f1976331c667815918f225743cd8c6317a60e1c1bc814b09e2237c2bb815119de2a14216844300423492002c01b000e0024002880d12b601140ef818b007e01f44b04005800e00144ad81df0316019c003800512b6011409d8133026e013c4b08005000e256c02284430036257c00487fd0316077c0cd80830eaa056c51688b90095013e2208007031600fc3788087009d019e22081bc809f062c2f0404b91ea001c0918563026e04cc09d818b03be17842fa8bdd06b20f9c34186350eee132c4e8404583be11040a4857d00c604dc237400580ce001c002804508821d42022c00500ce002400d895f008a001c03f8441037a184402c896100631bbc584813e800b001400d8031008a019c4b0899f024600244af802b00fe1ff445c86ef009e11040254067800e06540c989a5008a00c400d895f001207d437880670c4e10ac02c80db12c1019e0358007000a011400d895f001201fc4b0818d03ea158c47a86ef027e2494331806680d70634004801b008a00c409c813b0246258437888b312be00ac0fa87550ac622e406d890f009e141c50c8471014a017647d8414808b257c00d8007088201742fa8663039a02140028007088201742fa801b061600c44af800909ce1ff409c813b026604dc5e0846f08da091c5128771010e2874303896112be021c50e844d039a198c0518a371676011403d871f14f60fe441d852701c203ac20e806a810b06f44b080090ac623d445c86ef086e02d40f4867914e501ae0478084806300c44b0405d854a0c3a018c44312be0024273801b000a1ff4003856311721bbc01886f10eaa01fc0fa802b122a07a402e808900ba257c00d86ef001200c40fa807f11ea0014003818d124a022c0e6806a8117001c002801b0ac6063447a892500ba00c4004895f03ea01fc37781690cc601aa044c1bd03c60164584833f0cf212ac08c810f01121d442d8408992be139c3fe8037068613fc21488fb132214cc36084250d95019e0f488b909ce1ff40e38a9300b216c4033406b89ce1ff43ea81c7152601644d68067867e19e408c834280bb257c00d86ef001200c448a802b00fe110c00287fd0272048c099899f026e012c0d8895f032a201447a86ef00fe07d42b1818d02d21d1c221830b08da1f544af86ef03d2026c0ba86c1138e0234164849907821bea025c00903ea07a44af87551172158c27380070bea2f7449a81d117f2012c3bb83e716120d0c4d8822b0b7618142d384148083331c0338077150a10b465d80c68063257c00d86ef117223d42b184430012139c00287fd000e00c400d8007061622e447a85630886257c00480050ffa04ec0918133133e04dc5e0846f08da28943b8830f0bea2f740518bf900f6268441d80e500d602140458331031210743b7877f131a2aac2304031806206fc0de87510c2202d421b8b0903d20cfc33c832102d2090c21d4031861623d44af84e70ffa06340c9830f056611b455580310082198c0e6813e80832a4c0558335017a220a00dc0070036256c0c5803f03be0174020807d12c1010600d895b0fc601044b0407d91b21bc440a88bd0fd2110c0de406f888621f2020c0070036256c0c581df00ba010445c85631966001c5e9800515aa301400d8b4506d6263c5158b4102c615dc4ad818b03be1084086803f1a9a2ea402e831518f2331c4af80090886245448d81bd10fa018c4c6813b026e1fa440284571a4a17d45ee869d16b201d433e8b91126a07441f38b9501b2030453a8a090302097405f86f50c7e2cd438088e300ce1c0c03b86ab0f5a07e45628cbb11ca0322020c041117210840c586f113ee11044c64041888206f200dc05d12be002400d855701f9006e220801a807326fc1e885aa806f05bc3d4403592be139c37887fd13360c844a386b514120d6440e82a90962273452c849903f500ae48d88db1305006e4b08007006e257c00484e700ba1bc418a80050ffa006c3a88551039a00e40c68193032a078c02c8a25016e19e4015858f03d2170426980010d7609e410b862b04ea01540fd868100de21a2015ca2512be01640f183bd0072073445c86f1062a1ff452686790faa2b2411e8b030d3a0154466887f12ea00d200dc05d12be22e42b18007006e15f45c882a51a6600242738315000a1ff45e9801b006e001c02e86f1000a257c00487fd031a01040e3802b069e01f42c7889b112202444af80070012071c02c858f14b22a4c45c85630afa0a9427383150ffa000404d81e913ae1b0408d89ad1606022413180d881231d1c1248055047a13344e7407d800e00244af805d006e01040e380590056) (ReplayFast.packedGroup 6 0x243fe87e7005e257c00484e7027204ec04389350552120c25881ee805f06f456080b5161200bc5fd403d827204ec49a8483178500be1ac803c800700640028007032a064c5db8b451722062c004844119de01ac4b08cc718f225743cd8c6317a62d141c38379029613c446f8cb30aee062c0d48b41077605445ac8d4d117e1b744af87fd0ac600bc00185c50c021214422869d11b6234c2c68041127a2a040818a370ad60da40b5402f92be25746638c790f36318c5e98b45070e0de40a584f111be32cc2bb818b03522d041dd815116b2353469983ed16fe16340d1883700810066002895d005e01bc002802f0032257c00481f500962582037c95b0316258447a856308e601ba040c95d0dba1c2a025c75512ba1f7436e88f50dde1a64144867909a61e04584811908b900be00c891b122a110c002895d0f3631e4663895f000e2f4c65980810886001c017804b02461d42025c0190f9e258401780190ac6257c00484e7088600144ae87fd000e1f5415285f51336198c01185dd037a2b0402c89ad009502064ad8ba903be062c01f806f037a018c6a6835906aa04ec091813708ae25846928a2f168a24e44cd88b7068e06ec1f6804d17ba2e442b1838713de28245ac8ad5131e28ac1fb83e714a62b145ca88df1682050405f8b270aee0eec09786ab11c601dc65d855f0f5a032202ec03714b616c42c789ce805f00643e78961000a062c02e8195031a00642b1895d12be1f9c00381cd024618b400484e71236245422186dd0ffa1f543e082a506121544549805914b6161c4d688fb0116041c1ac834f100a00bc05b85c103d2046436585331339017602e896080cf1b9420a8563117e257c2738a3707ce16cc2418947015e184c1088bcc80bb158c02e8cc7196631e4002895d0f36318c0038bd30fa62e440c58ba7029a13c446f8577168a0e1c1bc81a916820eec0a888bf031a257c00484e70032246c48a84430dba1ff43e787d50f820a94184808d00321f043e78563198e32cc63c800512ba1e6c631800717a61f4c5c8818b174e053427888df0aee2d141c3837903522d041dd8151117e06544af800909ce246c48a84430dba1ff433183ed0b1a04bc65d8ccf02b2019c1a788051a4a35341a28b590f5a08045bf87150abe1aac3818b6b16da285c2e288470b8e012c28888eb09e614cc0428a6680cf198c4ae895f0f9e1f9c18482a50f821f542b188bf0316063427384430dba1ff403385950b1e225444681e90cb21804050812d0236267408385eb01020362033c663054a1f3c2b1895d117e257c27384430ffa24d41f384830096199c083806707f902363618a9315aa26b45818a5b06d62d6447d858d172a04bc6928cbb199e05643d6808b020e0d3c6a682010e2a157c355870314be299c29a85108117257445f86dd13ca251c44186c500f6197c440818e810b13a44094081845e184a033c7cf0dca198c18482a50f82158c4ae88bf031a257c273891b122a1b743fe8081126a0f9c10b84830096251c38688eb150e108a02ec007000a00640048139027606c46a689610f9e32cc5e9818b17222d141c3837903522d041dd895d07da16340978cbb198e333c0ac8c790f36318c3e98ba7029a13c446f857702a2063448d891508861b744af87c1061234943d682010e2a157c355801b0cbe019c4ae88bf0dba257c5b58b6d0b8a211c2e385a30a2213cc02e818e80cf1c0c5ac8b7e809b22fc66d8cdd02c20774469873b10e2210200dc563117e28dc1f38881090601ec057401992c2006c0038443000a257447a808b000a257445b801b11ea001c22186dd12be00243fe84e7009a0064003818d000a110c026857d0036257c0048067039a2a4c04288f512ba1b743b5876f12f60cdc49886d10e6e1cec39c858909fe17cc47d890104c9021600d800512ba001c221804d0afa002403381cd1526063436e8085054a00f200cc5dd0ea217d40de8ac107d6198c0518039016a00c402581450ed20062045c95b03be062c2758063026e0fac23985e08113063447a895d0d3222dc36e84790efa1dac2d48a8e810b00144ae869911ea0d6453a4067831a257c273895d0d3222dc47a84430dba1ff45a2856308f224940138d4d112e223c28d80b116222a4c131404f831a23d4492819312be139c37786dd0ffa2aac09f89470686198c4418a93098e00f4054846d068a034a026c95f0012139c002895d00361a6445b800708861b743fe81390276048c099899f026e35345a2846d08f2009c2fa8bdd009d009e4af87a512ba1e6c63c8b91070e0de45e983ed137a237c631880f16822b3c5ed88f519de06342c68925025e287c02680268037019c0428961000e06540c98bb7196631e4002895d0f36318c5e9844300ce15f44ad87d317222e9c0a684f111be15dc6778cc700361ee43168ad5180a0de40d48b4107760544010401b800a001c00d408592c201fe002895d0886001c3a888bf0bea198c004857d12b62b040de85dd12be139c18482a50ffa0fac4cd86e1007202d402581d30239010663c804080fb139c66d8cdd0f0a1e0c3d787a9128e1b4424b81fa804335346928539004232ec097858d16b22112035ccc7196631e4002895d0f36318c0038bd312b61f4c5c88ba7029a13c446f8577070e0de40d48b41077605440ca8193176e33bc4af81e515aa)))) (q (q (q (ReplayFast.packedGroup 6 0x249433986eb00860d0c08c833e8037001c0c58b9102462d141c383790352256c3e98ba7029a2f4c5a08313004e318c47e813b0272257456283ed0b1a31b448388e1000a1b9c4af8003032a28bc26d8217032604dc2368889044620146a681b1133e06341ef8d33198e00246598b8904060c244da8ad51a4a006c0a8865f0cc200ac02680770f5a00bc4ae8873151a13a44b787db06ed00be47f8131080a047c2ba8d450de610d46678cbb0d9e1aac2ef82e9166a2a9421486e4804f000c0ca81930249007653a89db13d5006620c884301fe1892002c80b0007257c004800512ba000c2ab8027000e11044af800512ba1b7400487fd000627ec2ab8019027215f44ad84e70322240c36882b314aa095412b83a70e8e2a2c0de89610f520fac40a89ef161100664b0800912be000c3fe8007000a257400c895b09ce1afc4818791101a1b744fd86d10882236445e86a706d200743d4818d00fd009e004800701fa256c0c5803f003100761b4895b1206139c3fe849d038e191c331812d06e2067200cc8bf088223645508b691421000e4b080050032257c001801d004e257445b8a610ec21d8c00381cd0c5a1b7400487fd088215443f187d10f7e17d40f1805912b608f42cd818d0cf2139c24b855b005e159c5b8899d0d92187c4d58581069e00c2017c18d032e01844ce4027800e000c091802708821d42013c0050006007400c82a500120c2400389a50c4e077c4af805903ce078c091896b039a18b44b0802707ae0d3c46580b307360c0c1d88155081e03942fe402792ba22fc0c6895f12b600ac27381cd0dba1ff401e850309b202dc08d84930fe226b42c38a5b007626043f088fb07e214fc43a8197045626e44b740238e0a2702010c7c30da90076002895d0f3631e4631800717a6000c3168ad5180a2e441bc814b09e2237c3f1895b0fa62e9c52e8b41159e2f6c4af80090882048c3a8818d0aa21ee436e8cc7003a01f4471802112c202244ad4021832a064c2208cef19662edc6a68b59108a16340208960803b00144ae88bf0f3631e4631800717a6000c3168ad5180a2e441bc814b09e2237c3f1895b0fa62e9c52e8b41159e2f6c4af800909ce11040918751031a15440f187b900321b743fe80210b96020455580e3128e23ec480801d0ac62582010c195032611046778cc719662edc1dd81510042258200ec95d121e100c27485a91299000e00c8005000e00bc002895d0006009c36e873d117e1214383801d0882001c004849712be1ff42fa895f000e1f0c11e81bd004500be4ae895b0882062c01f81df0dba15f45508063026e021c2f0402792be0024001800512ba00bc3b08a61004e110400e80090006001c4b080350be900be220802e807b1b743f380d4805f258400e8007000617d4002895d12be00243f38027054a00d2013c5d10b9e2c240f48499072d00764b08003000a257c004801d03ea012a00ec0270ac60634004895f000600ac002895d117e1b743fe8007003a125c300873d090a1c1c3e187e10fb608f40c381c70cc60c8415885aa803b0c241528007004e158c0ca8193134a06344af800909ce000c002895d117e006436e87fd003a1d8c3b087d10f7e07a44f9859b03062f0c33c81f70876159c1a78727021e1444181861f005e063433181af06ea0e644198209018a0fd2017c1c10d862a4c3d48581006100760138309054a158c001895f03160634004802b09ce00144ae88bf00321b743fe87e7003a0d3c01785950b1e22440f4889b139e196408d80d909261fc428a87e104c619a443a402f86120a940038563134a0634004895f0056139c002895d0dba1ff401e89a50316063436e895f0ffa198c01788b90ac6198c027889b11160f9c058404f8cc6158c3628951117228240508891024d00f60e086c31526006c0f38059006e197c33088fb020e271c045840d08121f0c3ed8b0312de0d8446980e903ee2bec2e9401d800e2f4c0c58b45070e2e441bc81a91682001465983bb12ba0fb42c6812f1976331c66781590f3631e463187d3174e053c27888df159e2f6c0a8895f134a34cc6a68b5916fe34943d682010e2a157c3558703003a0e7446a805a8063041c2f8402f820e019a013ccc7000a25743cd8c7918c6001c5e987d3168a0e1c0c58ba7029e13c446f8b9106f206a45a08acf17b632cc1dd81510006257c4d2818d001200ac45f80191a661b7409c813b133e06c44fb8d4d1166207440d89cf07da0c244f9858d178e296409787e10fb6006c65d81610946333c57c8d25151a082a001c00512ba006436e80070882009c0018960804f256c0ef818b007e15f45508063026e021c2f040038006257c00484e7000e1104002895d117e006436e87fd11ea1bbc2b1802f000600144ae86dd0ac623d423986990102257c0048007088222fc5a2818d0316064c0ca89250062001c2208b45027235340134031809e1d6c3ac80271a9a1c9c17c830d00ae1a4c375811908c500be2fa8663086e00f40f481bd016a19e419f8b09006210ec1218320800700144ae80190006258400384410bea198c4af800909ce22fc3fe8563005e0f9c1b485dd158200e2017c007088217d4152899b0502158c331830912be002427388bf0dba1ff401781d3007a17740de8ac1016a0472017c00708820a944cd85630bea198c45f86dd12be) (ReplayFast.packedGroup 6 0x143fc86e7117e006c003800b0bea07340018013117e06f40f38009158217742be895f09ce072c0e78663054a00143fc83df0472278418e801d06920d5c08480f70552159432188c700721b0401b837b070217443698705072a03ec4b0883117ce206c00c401d800e17d40e688bf0cc60a94092834712c2266c00e87010d1a07a449a401b92c20fac4cd8039003600845fd83590551008e4ae823913c20c744b083eb133622e41408939007201ec2048a1b0822008c2e880270852263406c8631042e09d401d8bff0a3e07a4260826b0b09009e4af84e70c86105437288c7021e0844360834306fa251427780f500d1008e4b08321006e251c214898d1411006e2e885cf003a1a340f4833f090624d200cc1e9072d004e4af8009000e002c2fa81cd054a00143fc813b0032001c099813b12be0024273800b0bea07340e581cf0cc60c2415280050ff2000c09283070472129c009805f12c207f4191899b11720a041f5893512720f9c5ff84091342286c13a8217155207ac2968507028e148c10e8526803325740fe400b800a009c005818b12b600240fa895f12ba22fc3ee86e712c2037434c86ea80172584152801b004e257445b8005000e064c001819512be062c4ad86e70012139c3fc83df0016000411183550032008c31681cd0c4e2a4c0f3802f0ec600b402a815f0f6e121c1bd85070f9a1ef44e78429142608645e18253049a02cc1d8821701d200c2016c00512be00bc0c5801b0012256c005802712ba22dc001818d005900c6599840e805f001c01186270c5a002c013895d116e158c00381e706aa000c111801b12d60014013895d0dce062c4ad818d07be257c004888909b627840108217063a10a408389c7070a1f2420683948047002c1aa80030446000400d802712ba22dc4af80090316256c273818d000a1fe41ef856300461d8c0f4802f00aa012402983970222207455b810f070200c4126821704822bcc24285b1126a2a4a018c00112be1d8c0f4895d0dce1f3c526402f8316256c013895d003622dc0058003000a257c0118009031a00b6000876303d20d544ae86e709ce0f7c26d87cf0fa21efc10b820d0ce625dc5e386eb156e25fc120813d08460aec4a3402b83ca078c4af895b09ce1fe402e4023800622244f082870006001c44489e10646006c00583550446006418e802f038e14641ef8023073603e427c4023805e2b146a68031198e32cc003818b12b61f4c5c88ba7029a2f4c0138c6309e22d141c3837903522d0447e8577000606540c98b8915aa0dac2c689b502a222244f0831d0646002c69280050036257451c895f06aa088c00c896b0012139c0c687f907be071c33181cf0a32299401686790a06008c1b08a390dce256c27386690ce204f4252858b030a25bc4c588950fe1008e52d842911f62404011802a805f002c0018d25061206540c98b8909b60d54013895d116e0014373818b12b606344af8009035e008401789c705862202016c4db042e158c1aa88b712be256c27383df0202090401681070a46184c06b856b128d00c60058d2506aa006c013895d116e001c2ca8483126a00bc0e0400b80061d1c23b800a805b043c4a0402395fa0d8456f400b800a064c00181950036009c4ae8a390e8e01441a288b70dce257c004818b12b6139c0c687f907be22245c48a830076002c3b187610f9e1f443df8a590cf207a44568351132a12ac08c82eb11ee04f44a383430c2a14ac47d89010a65002e6638cb3000e062c4ad87d317222e9c0a68bd3004e318c2788b45070e0de40d48b4111fa15dc001819503262e2456a836b0b1a26d40a88c6d1112278418e83230e8e2a0c01d801b005a0c24002895d147222dc4af86e7031a0024692802306b20d3c1f98d4d0062078c01088fb1202002c10b8ac5168a32cc6318d33198e257c1668073013e2cfc57485df0d561b3c65d8ccf02b21eb410088ff0e2a04c4202811f0aea3514379843511aa17145a7400b92ba1b9c4af895b09ce1fe42a1870904821f0c02188b105de098c005403187e60d6401d8309000a001c001801b004e257451c85630e8e014445b86e70316256c1ef895f0012071c0188663014e085c2d580d9062e0b442a182f5094a147c0d282cb0b4a1f042f2841506761152018c03b0ac6001c0e38663014e16ac16684a50812061428c402380060f7c003801b0e8e222469289e1063a0c8c541803b0ac601444b5802712ba22dc01781c70cc6073c2d584a5030a008c28c402f998e32cc003818b12b61f4c5c88ba7029a2f4c0138c6309e22d141c3837903522d0447e8577000606540c98b8915aa0dac2c689b502a222244f0831d0646001400d895d147225ac45b895f0dce00240c683df03c6008421488fb1202271c206840903b20d845328adf158a00ac6a6839b01ea0dfc30b8293012e1f6c383402b95aa2d145c8818b174e2f4c3ff8c63168a2b541b5858d18da2e440c58ba717a61b3c65d8ccf02b21eb41008715050a0e145528b5907220ba4205402183c6257c4ad84e70ff2231c01b8a5b045a264c4588020804f064c0ca81250005006e4b08003032a28bc26d8217032600144af88b900361d8c3e787bf0f9627dc09286ea803722e40018195145e136c10b800112be00240c5895b09ce063400287f9004e2574373801b03ea23d43ee83c50252)) (q (ReplayFast.packedGroup 5 0x77c0c5803f0c1e15f40eb80630bea2f7409b8457039e2da40078007000a00340c5803f0886183c5b488bf0065003e4ae8961173e158c45c83e717fe003c426884f10ce1f3c25f400f92ba0c54418824101b22ae45d5821700ea00a420d8274801b000c009800d001e04dc008895d12c20024001801b0009004e002895b0b3a257c481800909ce000c003880b1402110c009895d0032001400181390276258440588b90ead00664b08815002e06340c981950e8e0dc422b84b90002081c00e81e90176006433181c115261ea45ad85e9141100764af80d10c462fcc1f98224803325740c9819509721d1c103845712c222e42b1880b07ce1f3c4af84e70cde15e411282d907e60b3a00bc8b912b616744af84e70ff2001c2fa81bd1582079400a87630ec229640f489b11269004e0098960802b257c4ad84e70ff212a44e780188027001400480031016110c0098015002e006c0028815117e04e409d80328037202c4ad859d12be1b6c4e78563117e240c27384430ff21f3c5c486e500322b04549818d0cc6024c1b884d9068612cc58583f48033257c4ad8903099e284a009c563000a257c36d88bf12b6240c00480070e8e17d404983470ec61744517802b037900162208004801719a4338896e800b000c003800b002600144ad81df013a06f4095819b145a28bc1a380650bea2f744b088f507d622e400c847506b20fdc265863913a1006600e8960800b001c005801b037a07940f18013000a00240fa895f09ce1fe43a885f512c223d42b188b90032007640d886a8037004c002800b0276048c099899f026e258445c89610ac6257c3aa8009000e11b42fa8bdd14e6028c5fc8359143a10543728152803307a44b088b90ac6198c49a89b1161219e408940138016000c1ef8007054a0c242fa8663039a072c00c8007001617d40e68663054a00244af80050ff2139c00987630ec21f4449c866712c20a0400d800b000e17d4152800512be004c49c8667039a2584140807b0fa21f3c3e587630012139c33183090ff2000c09c813b1676262c51b8a4d03fa0bb401d819914f6051c4ae82b9060e08e43348527041e03840738537068224bc06684d509ad006e2ee8ac103d2160451b8ba307ed00664ad816503be02742be810d08422a840cd8a2d0ebe04dc036896100be22e4012899b07d626344c583e701b20ad4318825d0eee18d410b85ed16fa0b4c26082090812268402380f305ca03c4076401392be00242738007001617d40e681cb039e198c18482a5000a1fe400183df002615f40de85dd1582079c0118009000e002c0098ac10bba06f42be895f09ce17d40e68663054a) (ReplayFast.packedGroup 4 0x1eac00f85a480031104000400b92be1d84254400192c2002c4ae800512b616744af89030012139c0068003000e202c40a85631172005c45c8563000a2054001801112b616744af89030012139c006880b031a064c0ca874706e212e422b8001040e007454881e901760f4c4fb8a9d06b60eac00982251526281433182d901be199c16740178bea005c3318139027627dc47c83e70df22a4452c89cf161213643728a3e801711044b08005001a000c40586e7117e003c0048017000a257c004895b09ce240c0c68371000e06540c988bf0006202c373859d001a1fe440a86db13ee273c3c5801b102a22fc3c5880b0ff21b9c2ce86db139e0a9451c856309ce198c049876309b2046c18487f1068603645c4803910c2218c005401b8d862a4c4d68b5a801f04e409d874c801b110c006800f12ba00660028961102a001c001801112be07340e2895b1206002427381230c5a202c3fc875115261d240c68a13000215b44eb88b9002b26b4009c96112be256c48184e712422d6c48886b904820a64502400f92c20034001880b1402246c48a88b7000a257c36d8007088607340e2895b1206002427381230c5a1fe43a88a93031a284c489856d0526275c00a89ad0f7629644a389b10d2a1c3a006c003000e202c50084430012257c3fc8005001a))) (q (q (ReplayFast.packedGroup 3 0x34004895f0006202c3fc8063037a04ec09b87e9001e207c22b824712ba0c54009801100060014003880b001a00040c581df037a22e43e5800e8023005c04184dd00e228bc10382910036207c4ae83151172158c4af801110ca2f743bb401b8036257418a820705221ae442d884f095620c406c85e300f20f9c5ff8343069a2bba00dc799085221345e44017903e257418a88b9102a257c3fc8579002e090410b82910021005e4268ae4802704ec40f895d062a22e40078247102a23e43f4895f152229641a384e3145e15e41038291002221344278622802322e42b18815106203643338079059e0b7c5a388b90f66) (ReplayFast.packedGroup 2 0x1c000812300060034000895d134a0062001c0070002048c006800512c2000c003880b102a22dc000862d0012257c09181cd12b6139c481800b001e06344d2801103c61542008c95f12b6139c3fc8014801f256c4e78a930ada284a006c4410ea100064b084411172158c0028815000e00040c5803f03be)) (q (ReplayFast.packedGroup 1 0x1c00581df031606f45ee800112be01143aa8009000a2c1c091813b14d2258428e856313c5002e0008005001220344ad4003800a0c04000c0010fc6) (ReplayFast.packedGroup 0 0x4ac895312ae258c220800312ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080000008000000060001000000000000090086000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080000008000000060001000000000000090086000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080000008000000060001000000000000090086000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 86, 91, 100, 103, 156, 173, 174, 207, 235, 242] 0x4080000008000000060001000000000000090086000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
