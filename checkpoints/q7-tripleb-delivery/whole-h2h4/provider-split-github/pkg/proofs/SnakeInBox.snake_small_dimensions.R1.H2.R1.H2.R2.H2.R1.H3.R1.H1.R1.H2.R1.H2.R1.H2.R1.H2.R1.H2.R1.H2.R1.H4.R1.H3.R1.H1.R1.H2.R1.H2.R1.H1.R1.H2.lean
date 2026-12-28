import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x11d88a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf75e725a)) (leaf 0x1131d1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb224a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d459893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x10e615428)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcdd94242)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1035ff260)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe7dc838e)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x104a07) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc658523e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x73066)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12f8ae)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16a2944a835) (leaf 0x15787e))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11462126a)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141852))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd5da4246)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c457831) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc53827) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12b826)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb5d64234)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x12263d272)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 6 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xfb5ef25c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdfdb824c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc59893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c244)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x105e04406)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12a824)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x3703e0600b91682a04c038)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x11e635270)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc9d8c240)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc558a7) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1005f93f0)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e899) (leaf 0x1458da))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1288a0)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x116e2626c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c456831) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c8a8)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb9d6c236)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x125e44274)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2444788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc0d7a2f2)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x5)) (.fork (leaf 0x1d62b45588b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf95eb25a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17a2744d895) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12689c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x110619268)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x122814)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe9dcc252)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x11c63126e)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 7 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d638c6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc7d8830e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xff5f725e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe35bf37c)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x11562326a)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x124898)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba15426845)) (.fork (leaf 0x1822c4568a9) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622a452889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf15db256)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb7d68236)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13a8c4)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2f44e895) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2d459835) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1358ba)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3946686d)) (.fork (leaf 0x16e2644b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x123896)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1328b4)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeddd4254)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11a804)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x110a1f) (leaf 0x139842)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(conC h 7 (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12222408809)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd260)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844e821) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe6dc6250)) (leaf 0x1de33c658c7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x63e))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x11862926c)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762744d893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x20238440861)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10d613424)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf55e3258)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbcd722e2)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13b8c6)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(finish h)⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13c848))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbfd782ee)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45588b) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf85e925a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdd5b324a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1348b8)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xced96242)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x103e00260)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3545a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1298a2)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc6d8d3)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x11b62f26e)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc758723e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfedf625e)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe2dbe37a)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722dc598a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21d439835) (leaf 0x114e2226a)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd65a5348)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x10a60d264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722a453889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf05d9256)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb6d66234)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x12363f272)) (leaf 0x10f1e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x11718f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5602c)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe05b924c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62ec59893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x111e1c268)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x111195) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd2d9e33a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x106e06262)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xecdd2254)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb2d5e2ba)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11f637270)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcad8e240)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c4578a7) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1308b0)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227448821) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe65c5250)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1a233c668cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b22e44c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b448831) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10ce12422)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf45e1258)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbbd702de)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x126e46274)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11e80c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x10c15f) (leaf 0x12e8ac)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1422744a88d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdf5b724c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x110e1a268)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd0d9a244)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a2540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x105603262)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xeadce252)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb0d5a2b2)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1388c0)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 9 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x120810)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xffdf825e)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe45c124e)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x13683c)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x114a27)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xa213c2684b)) (.fork (leaf 0x1622b454831) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x133836)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22a452889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf25dd256)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb8d6a236)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x125643274)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11f80e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x6a054)) (.fork (leaf 0x1da2c45688d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12781e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2d452895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2026a)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd4da2246)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10960b264)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee5d53a8)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb4d62234)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x12163b272)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121892)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x15222414809)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe260)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629451883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe75c738c)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13783e)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b124a)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x10de14426)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12d82a)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x128e4a276)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xbf57723a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf7de825a)) (leaf 0x1181d1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x134838)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xce595242)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x129822)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc6d8623e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfe5f525e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe2dbe24e)) (leaf 0x1a233c658c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x114621440)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd5da4346)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e22c457891) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c416)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622a453889) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12b8a6)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb6565234)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x122e3e272)) (leaf 0x3c43c8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc357f23c)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfb5ef3dc)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdfdb836e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62ec598a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10f195) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd259d338)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x106605262)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xb255d2b8)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11ee36270)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xca58d240)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc5388f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x130830)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe5dc4250)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11762726c)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c456891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba56d236)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x126645274)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc157b2f4)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x85)) (.fork (leaf 0x1762bc558a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10415f) (leaf 0x12e82c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdedb624c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762dc59893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x110619430)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140850))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x122894)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1318b2)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xea5cd252)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc758e3)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d638c5586b)) (.fork (leaf 0x12e25449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc8589310)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c868))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xff5f73ec)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe3dc037e)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x115623444)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd7da8248)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x151872))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722a452889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf1ddc256)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb8569236)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124e42274)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc4d82302)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x6704e)) (.fork (leaf 0x1622b45288d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2744a81d) (leaf 0x144858))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe0dba372)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1622bc568ab)) (.fork (leaf 0x16a2cc52835) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11361f26a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd45a1246)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee5d5254)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb4561234)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1398c2)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121812)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45788f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1025fd3f8)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14e29451883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc638a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63ac6d8cb)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x118e2a26c)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b62744d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb035e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10de14266)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x110a1f)) (.fork (leaf 0x15e2b45588b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf5de4258)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x128649276)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11718d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc05792f0)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf8dea25a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2844e89b) (leaf 0x143856))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12681c)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x154878))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10fe18268)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xcf597242)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe95cb252)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x11be3026e)) (leaf 0x3bc3f8700df1b43384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 6 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc758730c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfedf63ea)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe35bf24e)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x114e22442)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x124818)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457831) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x10a60d418)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d22a453889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf0dda256)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11b806)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13a844)) (leaf 0x1ea3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63b47586b)) (.fork (leaf 0x12223c46889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e638c698b3)) (.fork (leaf 0x13a2544681d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe05b9370)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c436)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1da394668ad)) (.fork (leaf 0x114195) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x123816)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc56831) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x107607262)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x112a23)) (.fork (leaf 0x1ca2b452825) (leaf 0x1478de))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xed5d3254)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb355f2bc)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x11fe38270)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 13 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5382f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x101dfc260)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844e821) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe65c5388)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x117e2826c)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3d479873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdb5af24a)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x152874))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x10d613266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf4de2258)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19a2344580d) (leaf 0x13b846)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239454869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11e88c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x87)) (.fork (leaf 0x1762bc5588b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfadee25c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f63cc71873)) (.fork (leaf 0x17a2844e88d) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdf5b736c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x110e1a432)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd159b244)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc568a9) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x105e04262)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xeb5cf252)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x11de34270)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x120890)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xffdf83ee)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x128820)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1368bc)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c456891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12c828)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x125643484)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11f88e)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x72064)) (.fork (leaf 0x17a2b45288d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12f82e)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2744681d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12789e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2d44a835) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2043e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd55a3246)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xeedd63aa)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb5563234)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x121e3c272)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcd593242)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15629c51883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba36c6a8d3)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x1378be)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b1360)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e440879)) (.fork (leaf 0x1762d4598a3) (leaf 0x153876))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615266)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15e2b45582b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d8aa)) (leaf 0x1121d1))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x11d80a)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x12964b276)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9b6136828e88eb1b444da86ce88e7190445b87fc8837106c48e44718e52164423d843888df1c9c145446d90ce11ae336883688d31634491446789ae247a230c461123111960f981ce88c7163422a4457922a17e42838237922a0ffc4278524846308dc1188288889f0a3c21886470dad022e045844f1239092e3aa824b0eb5115648c88d10b55114648881d900fa02a2226c1d90312073221bc2950992140c261415b82b6245a21ac923114a271445044339222021c0ec80a888631b8436d828e885f0ff4370869a885b235448c44258eca1092215c2f105b2109e15482ab0511106e20d8743084b1da41474423895a24421dbc3b70b61108606680cf0519107e46288bd07391076383870b0515106e48e873f04c61d0a20cc2a1053a0a2220bc07f0149105626f8918882708ec1c74409854e0a9414444079b5236e21c1c38317c910161c18be287d30e0c5f043e787062f7a1f2c38317b90bee17d8afa87c70bec57c43e185f62bda1efc2fb15e90f7617d8af286570cac57643db86562baa1ebc32b15d10f561958ae687a70cac572432f865e2b3a1e8c32f15990f3e1978aca879b0cbc56443c9865e2b1a1e3c00b157d0cfe19f8a70878b0cfc53743bf867e29b21dec33f14d50c9e1938a5086630cc452043bb866228fa199c33314650c3e1998a30860b288c182830f14290ee61828a108723242c22840479212011a1c7c2e905b10e3648b854d1316152a1c5c54f099e14aa032c06505110e16062891287072f640008bda82af055c48b437d80fe01d21bbc7dd0fbe0a2a1b6c9150a56261429443379492292c046c44d011a2472197cac3052a2b12195cae115c6040608084e11231040648b810112410c46568895515a50c1e57e8aff024f049c099891509fe245a17dcaef055e2bc2166cab1155e2a1c4a88a888017002c54f8aac80170db41bb833f14e60cf4532833714aa0cc4523832f05f60c1c188832b059a002c6db8db513ad002e00589e4859b0b344f9432b865627f2188c31114150c1e1838a1a85f70bec515432f865e28e21bbca7515090db619f833d064e2a6454d8a87151229d45408a7114c62944524894d14950c1618289ff05222802182c30514050cfe533829714d10cf6193833714a50c9e19e833f064e0c3c1828a25144e287c5098a15141e280c0898a00867f0ccc51a433d8662290a19bc33706660cbc51b433786622912199ca2d000628ba198ca3b052628f2197c2fb064e28a217dc30705f62862183c311060e2822188c32b062227ea195c32b065e36d46d989d4865f002c4f1432b859a27c2193c2fb061e285a17dc30705f6281a183c311060e27e2188c311064e36cc6d889d2864f002c4f04311859a27ba187c2fb060a281217dc30705f627da183c307061e36c46d789d0861f002c4ef4307859a27b2182c2fb13ea0c141838dad1b562732183c00b13b50c1616689e885f70bec1828daf1b5a273a182c00b13b90bee4f582cd921a279a005c90913b10026004898300150b1e004898100150ad6004897f00150ace004897d00150ac600489790015001e004896700150016002893f000d0abe002893d000d0a5e002893b000d000e0028939000d0006000893700050a56000893500050a4e000893300050a46000893100050a3e487890b12550a36486890912510a2e485890f124d0a26484890d12490a1e005890700110a1647f800a850323f4005427f91be002a13ec8dd001509ee46c800a84ef21cc005427590e2002a139c86f001509c63e6800a84df1f2c005426d8cca001a135c663000d09a6330800684cb197c00342638cba001a130c65b000d092e32c8006848b195c003423f8caa001a11ac62b000508be3148002845b1894005422b8c46002a114c4f3000d089e2788006844b13bc003422389da001a110c4e9000d087e2738006842b1394003420f89c6001a106c4c10005082e25f8002841312f400142078976000a101c475000d0806239800683ff11c400341c588de001a0e0c46d000d06f62358006837311a400341b588ce001a0d9c463000d06c621b8002835f10bc001417b8856000a0b1c427000d05562118006829310840034147883e001a0a2c41b000d050e20c80068283105c003413f87d2000a089c3e70005044600383e50009043e00383e30009043600383e10009042e00383df0009042600383dd0009041e00383db0009041600183d70001040e00183d5000103e600183d3000103ae00183d1000103a600183cf0001039e00183cd000103961e4800881c70f1400440b1877e0022050c3bb0011027e1888008813b0c3c004409b845e001204cc22d0009025e1158004812b08a40024093844a0012048c221000901ee107800080e70834000407184120002036c207000101ae101800880d307fc0044067821a0012032c0e90001018e073800080c30394000405f81c6000202cc0a10009014604f8004809f0274002404b8136001201bc099000900d604b80048067024c002403180e20002016c069000900ae0318004805301840024027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x247227ac2af09e923ee1498074815b02b448840a5814a2442053c0a7122102ae0558910870f0a44017415d82ba245a19dc33b12410ace159838682b3056448b414f829e2452037c00300dd130e14a84c2840b001c10248039006247a294c5291229148e291891491bf14ac48a45258a4a2452402c805123d229e16389009143228449148a5914a248a451c0091209227644e89228ff71fec48f489f914e248a201c8a312450f3e44f89228187030c48943998732248a1e5c29308710d1e00483ca86830d041a3892c877f245427e884f0a510116022840312290cce1e783bf15720b3455d8a9f15462a3453a8332877f0efc46f88fb077e29d41998a8f14ee0ef43f2833707760c3c40f83b9141a251450748fb877e2a245468a750665237e5438a8d14ea0cca32fcc9b0cbe32720a5c14b1229237617a879f05b5236e5998557166911ce239891e818f031c48943eb852219bc20783ea8f031dec3c0892e903f207c5104801900235f246cc8011af50efe1df8aa8866f0cdc52647e58fca296a39fc91d0c821ecc39f45458a8a245a46bc1870fc5231648e82f50e8f19043a3428398960a0c62647e385260a843f145bf970616fc5c2476b99361dac64e45c5970617145c248bb8aca06041478005051922be5df81f917791b8e62586e3189916ae2d5891891030294488487790921e3a439c4490f661f2621887c9051d057e0af891690e303fc48c8615122d21be45a88af125d21b616e896f05ad219643384111065217e3b38763125d214e48880ad128602a2426c37502360d6a421c67b07ea1a5a418c5030a120a2a0fcc1f91225208e0ee81c88e1f064c0c882888c37186c491414d922a0d7c0c1814c88cf04940e443c7922a03dc0f1814a867b0b0c3b5891c8673145c28c828a865f0ce4490432b85220faa193c5130a1a0a2a07bc0f708ce2452188c66d108e1a7a17dc7130e1e0a2a005c31110460bec195833115be0cbc0058a75064e29f41e382cd1521002e1e382cd067a2a54555800b1581208e1838b0886232c7458d882316160c44586482386622b6c1ed83e307a30c1c583433187a2208c1df8aab06620cf454b4823957a0efc54f8aa6877f0cc45498a7506670c1453c4331860a0c9c53f4305877e208c41883310666207c1824831866e293a411c7e514b9207e4898a1d00ba287a40dcbcb000e2f3240ccc05000a301a405cc130ce23052404c91319aa0c0c66b4807923e353c42c8d4c9003247c6bc83ad1aed0f166cc82c71b350cfe6d080091b450cf61938a83067e1f9419e8a60864f0f144008337064d20063f28a5e866f292419b89110112292a3fecbf70c962fe23f5c91702d201340ad47e594ae118452c44b3955e2ac425a84b3051d1f8e04080748fbf0ffc3d184ec8faf0a3c14b828c8f9b248c45c857d11491f2e1fc852c8f9318ec34f47c78f5e1ea4497439f8e4e21dc1cf47bb8b7616e421847a591c6213441a479790ba210c41c478f907626e441a4445888a168a3c6c7d10f07212441c477f8cda211c41c43459a560d146964771922e151c1078163051d1d3648f88011362200a39ec73d12391cae0c1892c841f245c332820f0a8d1ca641a89a110791c9e1d6891e87370e6c49147038fa61f5414545278a4e24521d6c8bb075a248a380c2ff05b501062108041014d0d861ae836112591bfe05480af0bf2010c48a46fd88420a3402080ae88231a04343828a80bb104402e891686470c9419182888df70d7c1b1892c8de31bc437d828e8df32474320879f0e2222dc37a46f7923a1d0c4d887448deb1cfc48e46f38ffa247a377c08701491af63bf8783051d19f648e828f087a10943a2455f8abe24ba339c8470cea20d2332c543122d198e0f98117039519861478005084115ce22084a48adf15cc2b7892e88df1ca4237465f8eee1dc4147465d8b9624ba32dc4310d35196621886988ba72ce45a740c98192244a251c747123912663af89930eb9080648884990402128a11ac633046a0a3c22e875489932324264443b887611c22e8c91103fe070425143d987b2174c2e8465791c612aa0b0c91702c2255c0ad465589561a62329c4cb098519466b082b31ac5193e265828a8197032c48944b78bf212da326c28f0c761d1a322c8a11356229a321c2db12ea0b5a317cc6f190518b627e88670cda13c2315cce305623392314c867107d18866c18620818b244c0f980c48c4b25dc1ce45b58b6a2462311c71b0e4a0b5a274c4e91b1918862748d8a8c3f19dc34b461b873e25941cb46198396258c0e345a5922a17e42d245e78d7a1acc34c45a58a0e165a2cec643123d165e48a85270442149224cc1c50931165628388f51075126624c828e8a771ee43d182d889331264134869489ff0eac1cd4499838a1262279c91706ea056a278c839139620da277c5510aaa24ba276c697136a1a52275c773125d13a66c382b51b11139e2ca8593051512e639184b889cb23ac48244e38dbe214c34c44e192321c6c22a88d1049616c410a828e8993233c49744c184060a3a25fc5910b1e0a2a25ec10104c5126e3d1849a897713f441f44b98e420a2a0b0c161122d12de30684ad83120722255c6dd0dbe24ba231c9150a4a266c291426388c62462100c20108620a3c13186948953231c466892e89371ec43dc891d053e0b6224cc263051d) (ReplayFast.packedGroup 6 0x210441e49c18516142c19549b990c6228a13bc27504ee20da4dac5f509f217ba2e3c4310b8e242a4d8c3f30655142e287850b0515218648b88610aaa151a28ec6cf0da609143b845018a0a1404145451b8a36147437947e187ea0caa377c0390ddd0c863f08923064224824d5c0f3134703fc47e49a18a22219c419499f923a110c461898c93371404272498d923a19044824985923e2014401863d09a60a3a132c80304ca1bca046c08d1221260e2838849107d1bbe48881e30ddd260648e83ab01020ae24bfc31f063a0a220b2c16502d20a321d6c3ad123d21de2838876926f24540f180f30295249601d8135070d0be617c87b31239246e12782510511243e043891c921b1f643ed828a921712ac2e0843092131f64483c6490c61241648e879f0de9240e6838d1a87cf33dc66583e69203328465a48c598ee324245dcc77191522be6288c6687770eec61d481f984a30ea40dcc251881202e40d880a90332e245ce480997122e8a403c3c916e520065ae8b728ffb2d745bc437d86fa2d3a118c23116551f965888b2a8faf08c459247cb96222c9225ec3e51a62249468c43e587aa249468e43d587ca0f5448d8cf887cb202468443d587aa0f9c4878ccc87ab0f544868cb687ab0f544858ca287ab0f544848c8c87ab0f544838c7887ab0f544828c6887ab0f544578c5287ab0eec40c8c3c877712f41dd83d507ca2fba25ec7fd184d0eee20483bb12062ed2204c3dd12022e7a1eec3d3118a2e2a1e9c3c9103e2dd21e4c3c9100e2d7a1e4c37d0fca2d421bec30907ba2cea184c23107a62c9a183c293002610241be423187920c1c5894041803a006c0208910805f003c006829100aa08c4017429b8f8a0c2214cc29b0dd21bac14c87d6887715740be88ba880f0a4c22c843a878311840fc84bc86170f041854305860a24da19bc30515460cdc3e58ab687930c141e4840715491946328880092671944499492b925624ca4becd291a7925e66938d3c92ef34a469d49759a4e34ea4b7ccff1a2925b667f8d1292d733042024967992e32ba4b2cc991959258e64b8cac92bb31bc6424957988e31724aacc4918b925366238c5e9293312462f494587c230c21c1cba90705250e5d58382927f2dfc5ca493d97022e5a49dcb5716d1002e0058b469273002c5a2493795460f22182c937060a29ea49bca77151d0cfe6c8833e87c7363c19f43db9b2236521e8cd8f1b290cc61988b2e87730cc4596400b8662002c598433387722c52198c93707a20f8c1ed833306622b7249bc3b9163124d61dc8b16867f364c19f44e99b0a13a2400cd75100124ce6b9880091b335c446c49319ade2362328cd4b0ca124ae6a486508f0b351c3c249299a8a1e122afcd430abd249e6a0855e924b3414404c91b19e91016669840487d333441f4462b999e18ac4048cdc8c5718ac675491b921e246c664880919b1246e3158ce6921f32cc486cc9f12173224484cc75120f3194482cc4f115f30e440cc7fd18450f865fa83e087bf2fcc1ef43d797e20f5a405cbed07a91ff61f2880b10322fac3fe8bfa90332064604480b9016305a1c1cbbb07050f365dc83cc877b2edc1de481b97660eea1f2c90307ca206c5d888af1781206e40d8bce92072e6c480cb87118b2dc440fcb5b100f2d343f2cb3707bb2c8c1e9c307161d0f2655a8336860f1f2c18383dd07a62b5455983c8860f0c1c58047cb9542101e53b8a8a861f283c18743c5941a0c3a19fc407067e0f146cf433f867e369a203c4070f960f146ce47cb867e3692328c6511abe201c6aa46518ca235a23c2c7851aba201c6a947858ca2359a2afc55f1ab6201c6a8455f8ca23592202c40510123382202c62b19dd0fa61f4880919bd0fa63158cec87cf0f9c4048cda87cf18ac67443e187c20f9c3fe8c0287cf206460843e19016307a1efc3df07c21ff460043e19032303a1efc80b18390f5e1eb83df0ffa2ffa1efc81918190f5e4058c1a87ab0f541eb87fd17f90f5e40c8c0a87ab202c60c438387060f544578bc887ab206c5eb43cd880a0f344578bc6879b206c5ea43bd87d20ef44578bc4877b206c5e943bb87ce0eec4578bc28777206c5e843b987720f841998ad907ad0ee61838b04866f0cdc1ef83d5079a2b5a19bc30716050c3e1de87e5066e0eec18783b9103d0c6e18d8920846b1d9c3b1855f084908be11782348ca70494411457385da23122a1c2ed123a22dc4624439852610f421c42c7858e238c4804075852601f403a446b909e11aa181c5430606244a2a1c78505b914ae48a85530f95135e48a884909ae14aa272c2950ca5015e029891700ae219c2a140ed852a04ac07f80ec8013002427244a7922211e42b94471852611c21c5c38b1229108e48884a7131e108a47fc1c912ba07321cec39d1245151e2a389168a9b153448b4627873a248a1cbc39712450cd619a89208b6716cc48c45af8b5e24622d8c5b1123116b62d68918800f001c31345498a92245a2a5c54b122d14b6296891485730ae448e4631800218c23ffc7ff123d238615a88e08ccf001433343c3858e0f0a054c0a91221129625289108f9f129c4884477852e11da3a2c74512391d063a0891c8423000410847438e862472214c00308510ac615887ce91fb0a5407642bb8576247215ec2bd12390b06160891c86270ac418942bf857e))) (q (ReplayFast.packedGroup 6 0x29ee17682e094f324542a983bf89fa0efa4f4c9e9123129de02a8a7094e723cc3e888a894e300e41c34a6f923e0a3c4c2863d04d61a7a536c92311a216f24c7c98f094529ae1b9835a919f1a7434f840110b2052a004c8cf001129a6433891694cf213c25d482b905e20ac44e4a658262298e0f9861890b3216448f4a61922a215c26a8462858f212c16342618d32098434b4a5f922a13f41c546098c12180c0e581171229087610e821094bb00f41c34545842a151252dc1dd024a072a52cc40d122e295e0f98912942b10c450a828e94ab245c2a784dd07191f2621887c8931310c4147863d0d3d133e113854c871724542a784cf0716262429648cd919a0022529c54f051d0cde3aa8a250ebe06e41474177966605dc59a4305970617245c242cd860a0b3419b4a51808a0ffc0524a4f847a08e40f74a4d878a01141874a4b886227d2524cc29187d291e599856d1669150e695880f1a5900ae054802b01491056599816d1669037e48c854314060b743e2841501be23442358a471492245c4e688670a3a2894206828e9493076447f4a4783b223fc48b89cd10ce28c2522ca43143511ae235891894871b844ff454385da247420a8543116e247a520c2b1125d150e20a82f105f20bb448e891f061a276c2128542947f342c68f4a3d8b9a0a3a4cac9950a5128ee1e883e294732ccc2b28b34946f2d645b04a35922e246426e854b044a16d2519c889110e20ca518c917123213742d982250a9528be37089fc945b07cc0e54a2b970617345c246bd99361af464e4a298b6208542d5400990c600224a8c84f10690dfe25181c50de90c3648f87d10c82211c4f0427d86fe245a0f0c1e103ba2454427838a83fb0924121828881bf037c17882d9047a08e40f740df84fa1b8406f89ff122d07d60f881ca83df06140c3828881c31b4c4d986d481bf105448c88d104fa000c0c485bd03b21c9c0c28187145224744f182ed010e0b6415c82bd00da02741448027004a186405280af03ea07cc0f7895100a2037c14d830d03fa0382514c6e113fa24541d681f312250eb60ee8117039509f620a83ad0312246446885bd04fa1f144f1891d116e247a13ec91911a2245c433827d08d6286a316c84f0c59289e6398c7a92172ccc2ae8b3490f301340ac47dd97ce16745f445c1998a0be4663446b88ba1d6c10185b084fb245c433891911a200242de887909ba117c2d9827d0b8208942a583270fba192444e86570db10eb60c48415144e246420a818911a216f43e2846b05b20eb445b891e875b24741d6891303e606140c380870c320ae4097890a944f278c48e891911a216f445b891e9447247c3e8884709a611ca485c06d051111ae46882ed05f224740c28187143222b445988d1122607cc30c8117025e04cc23589150512213c000887908be288c4278863021a1a9c485875f0b661ccc26d88430515288e34c83f506ee0a2c26d84c5098521e622a82150b6111ae098811702662454235884f10f220e22dec403139622822dbc5b70b791f2614787c90c76262434e43118c820c42045c08b08960292510c4c30515198e3318912943f1c0c3bf466383e6030a20ac4150cc6280c17882f905da24744ed891e8b7b16f44974a1d992632a203bc07711f5283e0858107028a1dc2331ca0f082a041c33182f105ba1f1450e81d911fd287648b840d139a219c28e4663882a28743e289b313c6244c331891c943b10543708a0f143a076447f4a1d93e6245a507c18912451056491841505e20b7416c87c5047608f411c870f141e245c4e68867089a07644ea81c9123a247c51188391092245408f828900ea02fc4894415943a287c20a87c505ae278c16e891d122e0e5c2168399139a219c0ec87270392247c1ac85730efe28842124415943e287420a4a258c8e1d7c13486d8882b247c4ea891d03b2072448b89cd10ce288c3bf8653026e04e420a891494470e5c21689191442286650c84250eb5288648c891710ce083c26e840f0b56117c3814a1f943a076447f4a1d8312248a50dc431051e191c36c4a19932611744f34a1785da0b6250ac63d0d35284e292814711bd28464188834941f248c38781d911fd283642b842e882b0e6448f8857123a190448b87270c3610b4506846100ea246c14482d900020be439f85730d2e05ec21283f50a9e0a2c20a838c941b28343e289b305ba1d6417c87650ed2283c34f4a0d922e1d6c212854f141a0e32507c6ad0d5e1dc2506c4dd12310efe1df8995932a149a4fccd231a6d198e37089f913fa245c3318914867b0cf41464a0b9aae0dfc6ac4a09925624a4274893107a218841f1466383ba198a503c6490c6e1f4c3184a058b760a3a501c2dd12e20b62500cb6116ed27fe4f989b313f127f61fe89f693f71b844f949f9881a219c36a49f7909e27d634c89ad0d3527ce20688670da527c622183ca93df117448c49ed88620a3c31e831093d70fd414549e98b7611742d849e7884a0a3c323875e93cb10fc1e549e385da0b724f0c6f3044620124adc1c712b607324efc3fd0d32058c29349dd923213742dc85b293b7211c4ecc64102931a5c0a4869e8c9b247420d8425089219324ebc425051e18ec3a249d5924606244e9c3ab0731274648e864111861bd24e7c3ff10ae1a5a4e6c4fd0a2a208c48a49c5923a230c39f484190ba) (q (ReplayFast.packedGroup 6 0xf5a1dcc3b9168125be1988b4291ab2b3c4b743e1959e34421efc3df0fba0f84619486b87be30ba306c3df18590fa665f83e884fb235448c41eb90d609f20f3c1e7122a07ac306891096731c0c5c34ae583b207bc0e64aa18e122b9254ecaa112450fde1f9891107ea0fdc54e8914958f04b456346098bee1822503c675140d273628889cc92131c844844925822a26aa120c241124910ce48882ed08650c1e006830695eb014c59c4af387ea2bca4d1cd2b1a5a0d1457a43198632268a3a1c743123923363e188cc9757062c09385e3038d0e4604483908ae315c459a47e5926a1f92238c44108be11c22dec5bd124526964d289188b0b161c2c286898d161a241454ba9909e09825d1c641108e1a5a5cfc7c50f7e0b725cec8d108050c5e18b831905110c6e18c831a9737248c191839886370c6c18b83150512247c4918291116e12fc4504b9787f61a725cac8b712452e4e48688a0971732f41f44b8983b6074c4964b8785160c9c26f857916a12e061bb889c96e32dc44914b7f909e0ffc34b4b798fa222dc44f4b7583f207cc48b8867064e2dce207851c96e31c2445e8b698afa29b25afc70911a21d6a5aec261051d2d6e48a83f1009d2d4626684c2969f16f44914b4d8aa61522064c05501912d1e0fc895a95cb22f42be8ae4962f245448f8b17009e14243814b45962e247a1f6c3ed06550e0617f82e082b7245c02d838102b605e40ba892c967719044e7496b92d625b259cc11914e10df6184837d0ba6105458f42c5858a1dac48e4b378f422472598c9110106214a568cca50c572b4465c862a965f05e44964b2d966605e459a4b2b9226016c062404b809601640d44a538aa6294a593c58b0b120a2a4b9c227051d0b1664d82c51939035e5588aaf01ae244a480cc4b12e631321f3c90107cd2c963d0879a96470ba448e4b1d923211742e68b1b8b6226642d749e58af6117c4f2443f88f610fc2bd8b049633047c0918288815702ac4884b1789aa21243794b15922a0ffc30685249627069401b81aa962324645b685bf161f2ddc5c64aa7922a0ffc5534b09923e13443794b07922e153c26e854a8e3b246422f859108a91c6638c871d05152c1638e845f07952c0e5c18b850b8a173c4974b0182720034120803b15f9034606880d30682108257fcb9316da2dda57ec38705112bee20784fb15f30fc41954af7860a28ac1474af5869624b2579c4fb07d5130651485b109821d62578cacf1a1d1be604386f892d325a415e4aef888e0a3a576c34d12411216242848305152416043808912092bae2308754934704b44d14ae9820223f2573c58d15cb2344454408d888218e4145408981120232570c91506ca2b82571c80f00060a32570c0430295085610a8548928f22e4454415d922e05744a3815e95bf03cc0f181a4840b213c41f40c381a20812019c3850066030a56ec6e318a9243e17682a3140509a634f814904d20a3a0c0c2f903b2029c05787b1121d05f65998b3502fa06041464067834a019c0d44adb82020cba0d1c0d101a624b2078c0f101f623f2027c91509aa21242924035809e00d40d14ad98832285a56bc3ab05712b563d687b7125d263e48e898f0e8128261e28a0887cb1704526830f0fba282c1f2496b8b8225aa1f3ca4d0b820f9a493c3c5124d0f565058a4d0b820c3c3ee83d51a4118ae2e0862a926b282c49a480b8fba202a1ebc7dd07ad0f76505830f07ba2e8a1efc7dd07bd25163ee89448773282c1dc433394160cca118c30f141608c2198ca0b06610eee1878a0b0fba0eea403ca0b061e201a1e9ca0b061e0f4a3ebc30f14161f5a204ca0b061e1022569c30f14160f745ce437d94160c3c1be430994160c3c18442cd94160c3c16643c994160c3c1e48b789277002c49d492b878a24aa328c3c50ca124ce1e289328f0b0f143c24929878a24a24b7ca4d12dd25b6526896c87d317041f444058b82330c2024ad1949a33ea567ca4d19f92b3623c847d05152b2e3db88a6959311e423e8376935b04ac0978288932f04dc09c828890cb1454432452b922a14ac1fc8553132d25061ac8d3e815702ac4a080a88e871d044d687428e2b1c5438b828a958f0dcc07f81568a5b24542968997932e149a14ccc4b05323132562c91105e200ec0524ac3970606ec5c24ac1922207644294abf91ea23fa55ec239047a0a2255dc9230b1a2ae6468889c956f11743ac4ab583b223fa559c11f1045268647a89a0955b03dc26a81ac955718fc1474aa9922a0fc4553c6030a492a96695880f1a592a8e1878a0b0612174c1be88db16412a863e888f3113d2a760f180a495371efc3cd494b810e022437a40a79222029c4a580aa85070a0c61f8c21185115c659984150ae224524d2c5ad134a16aa54cc6690cde0a2a54bc84f14212a560ec88fe952719b441c4a8f869e248241ec847107924e63e287bf0c85002e505893915262c7c5348a8f00152a4e1dc800a94d310545854a4d99e20c846794a0b95a203dc56943c5924235645058a68861f0c3c526891108020f122e0ccc7198a1704548c7b912212a3e199833093af275c48e43ad83e60eb2546c12314ed0dc6092837106b52a2e46d8b0c901f203c406828e950b04c4099883495071e7c4ed46ef92221bbc0f74a818daa083c2184a7f956203545574a7d923e18f434f826b0ff5) (ReplayFast.packedGroup 6 0x27e604486f487cb25d457889f907c91fc63f884a298a7075c0c48c5299470fec34c4ca183ae2fe264fc77f123d326648b861514a9325e32088b706fd0836695820d1a5932462a784d10a51323647a87d113052f865f089168483014c1204c8b8a0e08124e2c03b070d07161788847118627142b984430b020712644c3a50c4d22be40f88ae990b15e42bd828a99071da43a14069838e01a40e44c799332151a63bc57d123131d64568b4e840b19b41024c6f89be130a636c91507fe213c2cb4bb9922a13f44248bb89763039c5d84c6b8c821cf255bc769156d317e2c58c5e98d324542a983f90a4d319e0c5858d03ae0722172c2fd05ca0b6a632c2950822318e23e8acd083a2daa630c7b90f420b625a8c50d09be2d4262fc45f1795317619c8b5698a707cc0e84c51884a111c37b4c3b890230ea627c40f065530e659c840f1781306e3828a18978f16242c58411164e1c0c5b549078f721e8416d46398c721f4c4834b6b8c72241a4e8c44b13a1170632888d90b812d5e423866d107d2d260c68a0895ff1c1461c4aa38c821bd253acbb317b508962ae8565051d08561128214949b18e44844a0b970606dc5c243ed88160ce41f6828a941303cc47e49d392460a7c4e9496f852e0a3a2a2c2250a890eee1dd88ae926319dc2898bfc8fbb1efc5e342118c9608420fac1d503e91b9e2dd85b90b6e1b9c14745c189d2188451d455f926218820d8c1b118350df60d88a7506f912f60d88a7515450f965a48a08878b06c453a8aff12de0f92187caff036229d44b783c5141629342e087dd061e12f42af43d595fe06c453a896f07a922be57f88ae87bb29d40d883dc92bb2bfc4ae462f95fe18ba118ca7504610eee53a81b10775201e53a81b1100d0f4e53a81b107a51f5e53a87d6881329d40d8840895a729d40d88ad2861329d418442cd94ea0b322e9c1b10ba50f260d88a75079124ee0d8893a801706c40058b5716d513a65a484e88c432d243104c4995fe31aa5aac1b116a92d4e0d88b52988f2bfc63646298a22211c47a87d10cda18a24e8c7b113a130e63418c38988310c40704c3d884a126261dc91305fe0b5a502c2ff05ad00f62dc8a04805f00f40174c398f4223e42408a9a901f23e424085ee841b2a3c14b880e8413082410686f2986f2e3c5ac8800986721242838834986322dc043891c901320241de4c2f81ee0c62616c05d02ad302642387d110692d2e1fe828e81f7190460440ef81f603bc47e4901986a24025a4cd7f04fa360257fcc6115fe31843868c6295ff24741518c6283772df457f41b7837606dc146411d8a2a047448b41b19692062c5a541af836206bc3a04c2785e20b62612c0e9081e305a611caf11a451a1633f86850515307e27e89ba903320644054c1d88fe1a1457d4c1b94ea236c48a817d01ae0df260cc2ff05b5305e20880e096470ab416b42df8e4a1c6c3848b2305bd303e53a8c0e982b18346214c13923a1ec4225873c982317a45cc45818cea19ec145457f8afe16041454c0f953e0b32606c91d05b60b5c3d987250945302e17f8912981324743cf84a2980f0a4c1454c058112021c3a049bb907626ec41c408d923a263c04686f68baf079c2eb81c881db25fc0764c038a2e130a600c12d026a109a5ffc1d70312119a5fec40f08fe26c25fdc3bd171a2e825fcc18903912fde423891e877b25bc1de480b92de202a1e6c96f0799250e4b78942870725bc1c143bb92de0eea5fac867064e20fa5f9c053070d2fc61d183a702cd2fbe1d383c297db0994114828e97d7244c02d866296a31f545a84a3797222bfc2df8a368e6b1f5443b41c5838a1cd43978268951f2bb4547828c969b245c2068b4c97d3246451a899314612dce48b868516e515d6599857516692f9e323876509311bae62586eb18992b8e5478ae292e7284c4b988de97cb0ea41e147378e6e1cd43fd4be38be217ec4974be1881a154c2a34bdb97b624725efc005051d2b8e5768ae297bb020c0574bdb95de106a5d9c91d0eca2eca27bc0e901f213dc26584df17992f6628a84fd03922f5e0eb891488b7116c21c46f198961bc46264bd583f218542264bd3941e27fa5e8c91103b22cc648880cd16612ebe4188339064e245448b81d711fd2eb6491872511391c4649187d111e61c425a0c63b0ef21d124b7cbaf03ce2eb2198c96f06622584594433186622d024b0cb33166a2c844b08b1e83d707ac4904bcf88fa26c25e6c90d14410afe14f8a16829f1c9c45b82bc8127245402281e3029d02460488093057d025e04d8097057d105e48884170511086610c82108fff24542fa804e82d7247c3ff89af1005059e0b5816712592f2e22083ca97931d544de87568f2b1e5433882d8978f1f1416b4bc5826207425e1c2ff03fa190a5e0c917064e19925dfc1f90b612ef643384ba977707640e444eb8eda13aa5dcc9150a9e134446f4bb78f8a0b6a02ec05d12252ed604381a4976718fc4c74bb188222bea5c3c1d903912d7631b89ce968706f45ae47118e2228424a7cb83036e2e12160c91d057e253c1604acf87620f0a508c8b7113d26ae033828c93532124508493d927a2db45bd47cf86460e5a252c79f0e221e6a0dec7cf037a12924b6c1d90312074244fc923079e26a444f48d5822e235c48d81851355101620288d487af10144b643bd877a)))) (q (q (ReplayFast.packedGroup 6 0xb5a426c91102aa0fe4426882d1a7535763a680f70632248210dc0f104360a32554caa90515356e4b988029ab31ec41ff84ec87b7248c45b83da9aaf247c42b84cb0fb611ca5cec9230b1a2e726aac13106b5336e0b8828c96f321243e886f291671ebc45948e581ee336a459c8e51166229a4c8cb79124504d63268425132104b609a812c8a8304042a08156934f0c8c1ad4925862a32222d6c18d12490c4e06983128847284c50c415587f2108c0aa852c831f16b42d789a7123101d60c780749aa7020c0564c2f85220fc42138c2f0a49210e4218702961f2d845878cae98970d94426494d923e043408884d112e61fea096c12d05111bae09881f312d905ce3e88ae682df05bc0b9828c8dd330d44ab894d189631343758c430dd2183457b8b8d971a0f326a8c5c917be06da6a7c5bb088933be3068cee979b136c2638bcc9a9b04242698d049a97183c2d94d4980960a326a3c1ef1789351633884f0913322644498832982726f4609495d98b2257241ec66d1079350e40c85bf1921350664888070b7e20625d5c1f3175534f6320891e9a7721641b28d318c821a5a350c6410d412b8648a81e315c134be61a86e3115d1b9e5158ac3188d1b9637286e69a530bc416c4c9f8642327a693c2e705fa0b72690c751144134763d883f309d933860fc895a959334745ed49a18a2223d44d085f7159233825e0c4191781158e212856310bd0876121821c9a3b18ec4c74d1b916e247a5ddc1ef177534660eb81ef039103664898a9f01b10f6e486889e867f0f6c19f49f38cee23e441b4163922e27cc20681628eb31d6c4d987589a2b1c3c5e246d588621b52689c9190c2a15dc2dc40db81b62ac2688c8c31905343e2078bce99071124641437f86fe09a42514d098ed210f43a145458a8a16ca1f4cca507d133f64358c4297df329c1f446d5881a1b520f6c1ed17dd16e648c84dd0b7233f212cc25d04b22202510c431143610340704993824a2d02285c50b144116d64c985b4989304845044749888e312206ccb6d12322d6458f8b0d150e303c3e5891101b2245a0d8c4470ed21d2206cc1b1100203620b1c1630a91341e26686f29a0b15dc01e85a29a07283c0704cff8e4e22dc1cc43d187a20f8a37ac4410de933f62da899313b933ee11387fa96232c446574cf98f62317c34b83f3051533de2ac855b125d2ade4d98ab692f7112422e847689ff274c4bd84fe99eb25ec1cc4c5584660e0206cc819060a2b0c62a8ab1155e12cc06c800514151c1e3e9870699e7077408b80dc97a72f4c48b4cf1859a1f2a677cc4319db31645a94ceb990e22ea674c29f17830ba416c492785520aac66a44ff853e13fa11acd0d1a3e34e4494865107a2249c1f1408d8cca151c63084df0ac608d404646c1922e1a0420886c11781339e02182f1014933961d58087035132261d98c888b131f542c484c709b6300a671c11718a5249e31089271a6a240e6808902992f03840a089f482ff2ccc0bf8b3499232d645b6880a9373234c4dc499193221d12640c4250ded31fe086810717b5317e23c8c5e98ab2c3448a8819101628ac623cc5516652f0626f8bc095c734ac5718d2c94e7234453942259666089459a4c2590be023210ec2a904390fb623e80e707d92dd607580e716e903b60c8801301d92d060c48b86960324743d48b4089ef04142c784f6928700440078b0087bf250c1ef438387060f7a4a2c94312892e9e1c1894487b713a41ed43d189d20f424aecc4712b92d566238c8096a7311c63f43b987722d52198c33116a90f365d383cc967f2cfc5a94c0d8c8630325fec79f0f8a1ecc16e47cf8f9e248a37fc1e70dfd2a8e551891c9763324448a4b6b992e2472383c70716d52d460748bb08cf3039c61243698cf22ff2177c36905dd15e62bc8b5093a3274448e45d78316175a563cac7122d00be091802e95a70a7c1768a0293e3117c4f84079811e01e23aec5c3125d0466357875c822b046408a828890172b4c4054ce18c2a15dc2f74809971a2022603cc87191d0f762078c06877b0f741de49b7923e211c32086f28d2b1a744db869499bf11ec23f828a98af0bb420c8a0298931da43a24acb8ba61ff23f8c2330e01170649489270b811fbe3f787f0909700f42d7468998ae3122241c4830d11181e471884b0c0e2b2a66ecabd14b9236668589291a3e194469984e911b1336e3e8847299b32ac406c8aae907b1f4441e40dd83e6074206dcaaf01b6037266bcbcb051504fe145813f1781335658c81c899a71f143314cd191f2333e3418cc8998f0f8469141d583aa07420d8ca87161a331c2e9800503612b766248adc999b30fc22c4ccb83de07425f2c24915192e965d283cc951f34ac5478d2c85df0bbc5f24b3d967a2d4a664c837138e20ca663ca8712222c3448a85d306fa242c2594cc583de2822508c9230fa2284262ac43b1669116662a8c488873116421c4ba1971a2e82661c7cb0ba533060c6818f051132fe02280430d2d2e8661f8ba1077a30a24a9c1a712a606a265ec5d316c528ee2e9880091b328ec493862191b2188265dcc2b187d32e662a8c4918f52a8e45b8aa2996f282c0028af6986f2d8c61b4cb5800a12ca61bcb6d16222ddc61b4cb3916e22a2657cba1077932b62e98b6316ed01e603c88fa81bb03744964be583ca2f92204c4091015) (q (ReplayFast.packedGroup 6 0x24841b98131056a00c4080805d02ae07cc48940978dae03843e28b9f1022278c0be89111336247a047c1ef11ae2ebc230808f012e04040af81d103ae2454272891e812f34fc0988373012e00a40f98912812f247446b8d3f03de0dcc1bb84bf012e247404081ef05da13cc0ec88f51ade02444d540979222118469f8baf02620ddc25f891f012e081c23a81f3122511d630c81d103ae115a04bc15f09ca2f5c0e8408f91ae023c4894091812e024419d443788ba1d44489843103e630b436b40319a7e001c123820509720a5448d83550ce21c8c1bb8721097e2484384891d138610dc48a803108c22352018c15f0062133448f40319a7e04c460184c3104a071c01885af0f76038436c805d19a50ad669f8007040a12e414a891b0e4212fc384891d09be244c46b8a6508c2319212fc45d1a41001e69f8007123e244c5328628800f1c2448e87250e3634fc50b89210e46081425c87211386104c32182d905d60b8c00381f31225001e4898d3f05b205f43e28131140a0c043368897122234fc098837306ee12fc4128821102221744318a6308ea247c5e682c7000e079c2f98bc503122294455825f095624bc1fd848f107e2622003c2c7098a001c08084c301ee338c0eb88a511561fe446788b30955001e0ae815712d205b402e82b50dae12ac21884af000d225e44b8a628bdf17bc2d7499b886219b465189ec930f261c34d489786ee23d419c8b57123d20fe3b682b0898b266c265810117e605b40ae44759222245422b85f907fe277c26285e7089e0806100845d0ead081638d8d3f0e12247439187250e42244c20984751a7e1c94384891d0e36244c209867b052224844e1824f06b2351c48883f3040a0174207891703e62b1c48d8897150111d650b82d9140a190c0be87c508ea245c0f981310c3224441f9867b11ea0ce42e8891f0fa2211c2f3883e950307cc69f8a6503de23d40e881d7122a322c3e8891e912f34fc48e87251042207440886b30bce1a6c3dc859d14ca02042c68d6f057108166a38911122634fc1ac87230e42081448b8a630ba319ec19c8bce840b34fc39289131a8e24441f9824706b2093c33d82910e46270c3908867064e343c3678b9f0ea205f41028b1b14ca07bc30c81c903f2079c2e88a80840b224444b8c67040a24526a3cd3f048e1c94384891d05da2e7c23a8d3f1226093c148891703e6256223ac40f10ce11d23e6cd3f104220743e6891e92b307646a3415f83f21152014c15f0052055a10dc21b12b205626bcc45d179135de070811313e92aee55d8922958b2b141444d758fa230ca6b9c92311ee1c6c55dcb9d13922aea6b8c90d12452c2645c88a084db2c24136880492a3141c4a84d6f8e4e0eac4524cc3908e1ca25dacb1f122e245458588db198518160ec83ab03122ed22ffcc9d193617fc302876e844f06241d580668447089c111836c8edf1dbc3ba892e9ad310b4468839684331dac6394213842608626b3c7bf0931032e57580ca9ac7329c31549478b06251a042c373124100de042803712a534360f18bb499b7245c0b2828d01fa0572632c61508a901de0478076989701fc0554c3b83ce294230fc641108e187a4b4c917022e358a02cc91d12d20aea01bc91d00b225a401b4b7d96c224645be8a36806f016401b82ba82e3155c0b88916985f19c433b8642980303a45e6451f8ce230220a5c0f703ce011428f814a8ba734dc49485d297e70ffc42b852e97d70bb41c04bc7909220d25cbc91305fe2faa0dcc1b303721d0a5b7c7b305da0dfa548c6e1172d202e5b7880a933f0a2448d8bf29207244c54f8a7f0fad001e3078655000d22ce08089190c1e16cc32ac5c30b8d18e66108d2e8bdf04040af45d39266157c1e842f5923a1c4c4cf417d85ea2a420bbcb33166a05f448a88db122e05dc66d45418b1a2272279c18715690ef60c58ab4858f17f445882c686eb303c49a8b29167a1f2c2e98c3716b22db41de43479a2e343468f8d3912660f442af8785120634d2016c247005909e642b8d3084cf0ffc29340798512330403c425f8cda195210dc1f90a8100b648f802d124622dc31c8709173a2462062c7ed0a4900ce3178962805b24641a389111166247c57f802d062a2482016c3750312244c02d82ff0bde07e430a813109e60d6c380825f04ce21b4062803304f22fcc15582a9005a0a2410d89208bdf0bfc62588490a0e30042fc86390bde21b45918bc7185e2482600c3750902244c61d82ff18020aac15482db18ca0c544904c65922611f423c835b0e06099c5f98c65051135962e58476868f1bac48941fb83f60d1a459c8b312221ec448f88570c820ffc2764d6382ce057a459c91f1ac6248c45b86390e122e7448c45fb8bf622ca6b1c6eb122535762fa84d511bd34ee2248d0499031c1445f876701f5318e2a985289677092c52946398c7223d4491484d917a1932134c641116e34c413483f5121a2c2231cc8f90c720c5449046399a7618e437589128c73248431c8911048e209c416837518020d6c48982ff05b6241c48f8b3b04ce2fcc213829518c518e6488824712260bfc16d8907123e24442fc82470552209c416837518020d6c14f82ad102e141c4268b3b1896099c5f984270c720a546608319185e357426b828b044e11046404d618f622cea6afcbb914e934ee123891305fe) (ReplayFast.packedGroup 6 0x2d5a441c25115e9216e11d8c269087248c387839a8d3b26bc34e483f83ae332a412c25108311fe617e82e305b91fae3cf8d308f9b247c26a884904c91eee3a0898f011202922f5c5eb0bc60f3a3dbc91103b202a2205cb1910450fbe1f7840b06550e4e0c583928ebb18ac6758ca687270e4c44e46d5848e1b523a7c5050fc11d2e22e876911a21c2455b8b5e8ddf234437747498d021c1a1cdc92319ea0e6a377c7090fa232ca02cc85f0ede0162350c7b107fe215c35046d7922a140429246d5853e2faa25ec9870d3d0df625e837d12291b0648e8107021a109438487408d7f28ac48c43b987722ccc1988333161a2c2c4af8b348caf0bc45b7426984d2247a0e2c1c51239195648e87b1159105560aa8914826b04d448e412d825a267a322c9df122918964e388428c13253448a460782121b522fdc1111a9917ce35f86c08bdf1c6c53943ed81d60fb20b8c7bf02e10a1e14386548bcf219c60f451f848e147a163c7b7058d174649289228b870c5464f450f8a1e343a0f6c2f703d916d667389108b4b1c2c4f844ff89fe248a2a0cc891245142e3a4891c89b7342448e44d999062472266cd111239131e0878c7e81f703ec48e44c5924618941cb43cf924622944e183ce89872c6c48c44b18c8a248a257c9190b6a16ca247c85b0bf51226640891c890f17346a8431d916a181a10ec31d043911d63858c5e81db003c076445582fa0c0a04fc09f1935111611d8ce88033007400c81768047008c00f8176866b13f43c1407b808624da038c07100f60cd221bc045014901963e88cc2804f01ec0138064885b2aec48c439f83161c9c4428398868f10b41cf433d831610b444583968617150449142b5855e197a158c0f701e6118a14dc9231982274a131c1e70bf2073212fc4d9098e142a122c91b057d08fe1b18ace800f001c48c420b8b3a247404382b9123e1f446b741ff922a213c1ff85a482e31f1416e409f993a0b1419e4029817202ba003c02903ae001a048c87111f9001e69f871b0052247c384891d0e4a04940b88629122e244c0f981d1048a001c69f871b0c52245c391872106721f4447a8b570d4e217443186c312421c9433681f30e1224742098029024a027c3a587530e9e270c2e88091012e07fc3078c53030e082c69f8125108e1f446298187114a246c45888ab0a7624bc258899a8417229448d88b1041507fe69f8847013e097c0c385b1123607fc11f425f8fa223d45ab885d10c634fc09288470fa2027c6298187114a16c448d88b1115614ec4cd82b10eb9091648882ed142e093c377423f8a76266a105c8ab0a7629020b8cd3f0052049438d809f123e001c3a9874f0e46270c3928721039607e42d8845502e234fc0148125039607cc4894171922e137c1458581122607e442387d11a7e023c5ba85c30b96219c4668bf50cae19e204fc12518cd012648b81f30fd5011e0fc8a5a80531c2448e871b02e224443928d3f121e285c128824f0052104c4f182ed122a011c384891d0e3605c448887251a7e285c128824f005208144f140478866076404381ef013e2944052802b03a2011c072804906160a6a102c911086607640f780bb03a105c63908723122a247c0038205051616040b887d111ea17444c186c282e3001c48a884f07fe1c8c39087250e361c2448e8753123e08142c08d3f082605c43e8874b041613544898b9918422c2c199833100162d645b2893d174e345c0038915109e0ffc39187210e4a1c6c384891f040a16040b887d10e9632746438cb118e634fc532808f122e2c7c61a88db14862ca43718bf5167a2bdc54f895711262df4166862f1ad62e945da89630c1a30dc6218caf18b230a45a98c3f192611646548c7b1716323c2028ca50c560f84691897d068e0f9c45d8d2f10322db4400420b922a20c42c0828b07fe213c69f82370a52182c300891314ca023c48b840f14a62fd44338b51182e23ac24384891aca12aa102c9151a7e13dc265891708ae29944894171847e091434d415f88fa26c41f985e6812f1c8c3908bcd0971024614a8ac705162b3402e89b08053250450b40078e461c8410284bf09720ddc0038917064e31bc01480910e3634fc3928247140a244a048c1f9122e137c3908723064e19b4433838d0442097c22a408f848e2812018c867188100a6384891d0e3600a40038917040a12e439183770e4212fc1938c6f09be190c3e2809108ba302c018866d0c32219c30a808f1489024626f80310c32185422a408f8442152a018cd3f024a245427b891e8053001c48b82050972137c14a8d3f0e1224741ac891b11ae1864230861504c5001e10284b9052a1c8c1bb8721097e34fc4908709123a270c3928131000e093c128835512360ad404782b51a7e001c123820509720a5448d83550ce204c449083730e4212fc384891d13861c9401881010416136c1038437012e1eec2188bbf0bde0a5c0ab802900ba024430484451172247a048c91105da01fc5cf86cf1022024469f8251049e077468a87cc81232454048828d02e2237c61d8528812f34fc49083730262001c338871b048e0ad40188101040a12e426d8437040e1c8425f8709123a270c39280970b762efc0ab805d0dae03843e289e31222182422288830f99025e10284b90062136c38d8d3f000e08ec12386710e12247439280971a7e))) (q (ReplayFast.packedGroup 6 0x62c5368918823327841bf4091905a08ec127825106b206bc11d8641048e0d441ac835504a2093c40b8821105e20b447a88f111d2248c14d8cc101221c9c45f8cff073a109c1568707052a046409f86db02ba23a404888bf048e08ec478882d1042205c1aa88f51246093c1288cc10e4e0e7467f82ad0e0e109c14a813f09561b6c13e86910e5a1d640a5845f1231052e14589190c1e117449081b90d52052a0dcc817104220bc416832b0ee21764248831882bb1a5c0dc8d1d07ea057448841b9851619f40dc84ab0dbe1b7413e8045126e2f8c268856911be2d2408089190b160baa0dcc91119f224620d7c1ef170e072448881d70ad90576022893682971abc3af413f84fa190434f8d770e5a0a2c3ac845f123104663708c96812323d411d824706a20d641aa8251049e209c40b8821105e20b4048823b0dc2093c12888f5124633041aa829b0c820d441ac8827102e20bc4168707027e179408c87070dc2248c660829b0c8209f44f08431084a29840d78911193e0ab437982090516328c276832b0f661aa40a5845d1231052e13e83030ead04661cb8427055a0a544f08431084a0dfc0dc84db0d220a2c19586a9023104fe3208827102e278441389b7047610c4128824f06aa23d414d892319821b842128a61122220b438388e911e219041ac8827102e208441780f7027e23a4478835106b20d4c417882d04fa2464143845d0eb216bc2d884c30e16040410381f90bbe0a2c0ab805d06561d3c0ae413f872e109c156829511fa06e426d837f100a04043ac869104f612ac09f8319124104fe145891707d6184409f409193ea190425e8911008a248c66083c7084e24dc0a586f301ee0244490414b8de6146c07b814b0a42329c26b43c793ea190425e8911008a1a7c30d86f313c2328c1e3842f099609f42128bfd083a1d644f78a1a994f0c644904ca3808a0fd41e34c9f83721d620aec045078d046e48b81670236057259bc72512451c7e341871f053e2cdc3cd4c898902071a1c7c013001a10641c74c838756207e18a83a08d1311643448901103d3206178838098ff206400c8575196d2bae5758b9698eb248c3918aba9413321448c46d395d623ea294c85714290bde17b8528878722e41cd42eb92320a1c6a584aa83cb0ec40f282eb07851a4e11d835a8d1b1a3434986d2864b0c945044c6591a212fc44e4b4d97c226645a646d7922a03ac073885707ea1b5a62fc1e70bea0732629c2ff053e0b822e4c5c91231310e1238700987707ac1b98cc8986f2454424836c985b0ab4384839897231ec45c84c1f8ce2330a291caf10a45305e08b8a6297eb0eac5fa891e9817033c601c03f015d2fd64238d31123925660f9895897e70bc41198c1897db045c23248c9919231d25eec7d10f1d2f5e0668bdc96f7245c58f88db0b2528de5be8ba4936b246451b8b6d16f51d365f6874c9303075c66a436f82fa280a0eac1f103a90dae1b5836f125921c645b891e8aff15fc4da42b5820221c4332409f856a027a4aac91507e214b23b7c76f1935252648e82a7130116b618f85ac8f970bb416c465d8756247c3a4891c8bf725244aa8901188517de60787ca8b8f17dc22588c30bf50a1e36f86dd050e19742e34305860a28ac5974a218cda28825e7c66d14352cbe2188ca313112a4647c8b2e933b2a4437083fb13392f3648d82d6964b1c14592459396522cf212fc5c3124103e607480f9020a164c12f47bb923a128c3d987ba8df3022437c4bbf824a319c48c41838306155c48a4bb5924623d41854ba9923a1c142514b9187fe2ea2574c677122a213c5744b6f90ce333a5afcb7b1721099e42782669697336465b4b438e062f1a597c67719852c6e61a86e319992bd63df8a1895d324443d183ff18da19145a14acf90ba183c4974ac9916e0c32024c04919b52b1e5998b350ac2159c49749698aea25a255bc8f51ae92a562c688a495031c9c61882b88b2b21242ca4a458e0a291448e4a7391b62452530c91d088e19043d8850b0e7a1c3467f454b84d612f226bc54b09ae2ba2522c71b0e3e2752407c5f9101d290647a8922828b051436c417391ea05ca407c507101d124607b80f30a491236248848d0ded289e39389b091631dac51348a791ea30222b6cd61122905b60b6856d1229211648a884907e21b5a3d3c58100c917f647b88450bfa1e9c45888a68a5f1354297488b9116248a035c06b165d1dbe3b78c9c93e3245428089df90ae135455349c78c8a0a3a347c6910d1e14924e1c0d7148e32d40bb49b184fa234431343f387e62e8a1a4c8570ff5034606883430692068a4d7c28b1532143a4cec9af0d31174e33b8c088a47348c4bb85d285ef2674291423f85ee08fa03dc07b122906d62d981b50b5526ae47f8916933f22e426a87d1136d26561768a50930f07bc5c3427987ea09e24c1c91507fe29824bec10b020e245452983fd0a4d235648a8b4b11a925ee384890f123925be01e842512f60a3a3b0c45d0ed21d824b4ca4712de05da4afc189152920e6208883883bf077c1e1494d8e06260a445c7d1111525063238bc8924b245c4338be091ab245427e8a531329000e32f8003013d233e48a891f09aa21243e688311ab522d60fc8615039522ce21286470e0a359a262c27d11a2131244bc4f70515089e0438226911722e41e748858e06) (q (ReplayFast.packedGroup 6 0xdba503c6710cd60b624ddc9130dd60f024a3c425128d1a2e0878d3a86a70d4c4e9457f923215dc62c453d8f462cba29cc719140e0a2a241c51111f2245442483130a7a14e44dd8cc90fa61f5434584830afd06fe0df808711012b7622f8754919b185c4664ab187fe126c34c4aa1922212042838ae88a0b141457c4a47984230d43718cee868730a458d42fb868624b217ac91f05ea247432088c30f3e211c38182fb0231251e31f873c82ef291c2ba81768ce71f4c33944b5956212d455745238bf60f94317852281df0c7c077482f8a22219c66446b3988a2d9a026c04d02c10f9661a8cfd07c91a966158c3f15b9160e5c285c91705110e48e842502cd0f963718cec81ff03fc1e0c9230b06316a1d0ca4702ef2f7c0bb40ff831203fa1a9c19713290d4647a8bdc848b2e2c6b683e484171a943598cc881ff03fc49041ed85f20b620a0c79f175103fe07f891882371b5c381844302ce1d9468240ff8236190446180ff028224446798912828324540a085070e1620ba0b3c4430e161d0a07fc91101fe13fa0a0c6411186211c48a85f50a0e0504304882f084a110c3a0411b922203fc27f891c81ff15dc423805d11ea23442f788b90fa22a844a3891d0e4a1c8c39082ed06720afc1a98629114e0d441ac891303f603fc105882e81ff349c18a81ed02360e841d9816701fd046e1d18bf101ff046c0b080ff07820c1c122441f883e11741db4c6b884a1d623e6c91f122a141c42484d50f9a356a540c9151616291c5404c658f460dba344c68918f524d6594893498b723d44454c598b6e12ba62ac5e30bd220ca625c59d15ad229e33688a6988b005c00a8abd17811eb63d686dd0d3119663dc82ed0cb12d562408b54909b2474384884c96ab23dc4b2476f8ede197a2f7c8b90bdd07ee1da830103f5140648a884909aa21dc39a87d30a010a0e67e82829387291c259471398521c4a0a1ccbd13861b7a0a0c1430282149a554ccbd1595140648a850115511dbe2b5876e9203245426a84568137091c04d47138ffa240217dc91f11861c4c17d87031a0d18de334863692cb1c6c5aa471f8f7e1c7a451c7c31145202e14f82e918a9000e0018d0a850733b4141880a8a47324c4b28ca912d62e2c2914a7987fa29e260fc7050c99304e1da83b31259303e48880cd1aa52b5e0438ad6909b213448e4c039222214c05683c5008a34c25d1c5811745300606b817697fb145c41a4b9187aa2d645be49c7922a2e444e34b8f8e4e0e6a5b3c923198213fa1a4c349123d1276044849d07892d9627c8c9896c705f416d4a6b826229aa32cc15d0cb12d563d18598903730ac40d481f87660e9440f43c7878e24421e1c727078518de31b890896a71ec4551421b8b62130c10d85ae969b08ec694423194fe08c449a8b8d03122ddc6798b0b0dbd2cf649184b915752bb634e8b7b16192b7e46d8a8199e228ea422cb1f10892406676880b120230fa530cbc7123d074609281d703a128de48e87170de927be0f385f50391258648e82fb0ded026e33889508133026c04c469d8d3a2cf459f89610bed27960f981c68f070e5c48f83210f0527463df8144932b021c4ca4983903205dc51d497b959622cc3f240038c56000c65249698bee2c2c0eb8bed122524d659e8a690599237e51d8a690e0d1d0648e88c30e8108ae115892e8ac71d9c67b856286bb0d745c443139aba245204cc34101320c4a372c603130500f6372803c919319043cf869e91672db451d45ab923218542d5486b88be2462166c2cd167a2cfc4b08cf0908b11dc5948b3f16f62c34678480d901a2472417c91f122a1ffc5a2881787ea1c0a406c6411186304c4e84521927614821c1c72d0e9e24f41ea8382846311dc118480b98b62d4a400cc5916a917ee43585fa8ffb21ac622460d8c1a17ea1e6cb8f07991f965c78cae87730ee45b2475f87722d9a005c3b900150cc61988b648e9f0cc45b3472d8662002a1bec37d0ff91c1e1be88008dbf0df45b1469d981e1f9233ecc0f12690b3616687e4838b0bb40e240e781ce2112308cc651245183e2c78c0082ab05544884207840e2472303c247183d04fe0c4813e8bcb2d3448b45df9192248a192c233190104860908324856b03fc15a45d9916e2a022cac7d10b2916d608888b2847f1c6c4bd41e983d208fa2d2c1f312250fb6083860681d303a41f643538ce20d4a22dc70b08b506be22e81ae81f31f6c07c439386420e4a287c66f0a1d166e2bd85a48793244c54f8a7f079116663358a9a8adb1c8c4f24521927a14822b2c59b0b32118a1c1cba50705148651b83828a3713f442788f30cee20d226bc8670efd12b611d82da892314445b74477859a24d2217c70310ed0fae47a87d110ed0f5648c8b6d0b7e2d7a17bc2f712290f4e0eb84ac878f07742da439d87a60e721a9c1eb06a613c21e2c91105f202a210dc91703f2040410d433785e208ec16d4145828a0cda1c2c08707560f12065c3850f8a032a1e2c18d15bd0e766a1880a86ab253c00140f59a1a078c07a828d0842300a181c08715bd07060d981c10b610bae218869d165d09ee1ea83c51a6900b6016891c840f230c63541bd808a010c29241b9989624420a2c1450d9d06be22485bb0ed211da0aec91107fe06f20a5cd2b1a5a20345768b33166a00644b4820d122a159420a8916827f) (ReplayFast.packedGroup 6 0x130425c845f0eaa092c35c88909267244448a83ff122e215c5d88c871232236c5858b6d0dc6308461a8b1f150e124c440865f04f6345c187489197c20a3a2e5c40f097d132648883ff10ae134450a87ad0aaa154448c88670fa2299c47588e309de13242e5845d09d6130c448875892572464336884710ce13c4289850d098218dc4cd832709ba1c72260c10f020e246446884b908ba11ac4d984c0920312cc38348df8cd6219c4798a66880f13dc2034493881a124a295c2fd05b5124e48a83ff133a14ac2a986e10925220648a83ff10ae2ec45158305142a10c4206852b0aa6124e24984289087103c1bd446783ae119a203c407051520c66588620873b2d6440c8b4b0739205e14384ae88df11bc55c46e7990e166c64785b50c4117be5b68b7712322fec373897a8b7b19f4576433f924615f4491871b11a216f20b5c92311a21c2420141699a3e0cfc69c85ee809b05a40f9804c807b00f40b583ad12251b2e67e86508d8b26b4531460f90621e3a0b5c03d02d6298c48945ff922a180c133458588f62c9223fc47f164911ce46886cb0d8a2baa20bc7230e42160454b434f8b3a247c26a88b916f109ce3e8888b0b0a2f1a132c8d115b905ae1a7892302d623cc09981310ba6247a12ecb69124505ae336803d1962245442781311a7e04bc095813316160ccc1a78923173213c412e8c21123e340426a899f11721f44604816b04ca247463988eb04e6345c62b869d186a1d3c31686e30ade2c845d385f712ae18bc20b8c8707aa2e94523859b12d628745c58c230c1e25e40a5855f197a0f445888523068624a463d8c8f0005105e48a8c9b193a17fc3bb897284bb2454427812f025604cc1a78923123e13543e88473123a0764178891509aa2a9c56c825d0472105a11ac97904691a2e345869c900334fc49447858b262c3a280c7850a011ffe51d8c0111bd1f363bb8ae28eeb340451f476f922a2d1440b8b168e5b1c0c48f46638cda28ba280c5010cc5150e61a85428e3f219c19a454386860a0e6438283143a2e2c2028c7b0a851c361908a608de70fd4642445180ea02d422846df8dc62002328c6e312b9150e6808c871a2e323c2da8b8b184625e40018650869f00f44af40039a2e248469b8d391a5634b42a18d1f069e000a161cc73123a2b446b18c9b193a0b1445d82c3130618e201ec03d123d08462ce82108da3185c4dc46b390ce2882345ca690b25194628286508cc713a41e8424592c628744b582448ca319441e8460f92f2183a2fac55f0be9196623c856c8ca324a4274462b986a1b8c4ab462192d62e2c4ba8c230c1f157c69b85f587a217be494852287c30f8469245c795e225da2dacc951955166e64989668017002c49f457f927624fa2b7c72d1279158e005893c8abf35ac49545379ad624ca291cd6b0abd14166b6892a8a0335b449944e99ada157a22cc08907950f8e0be878905b90c3e18783b906662ca42fb8b3f16c206ec5d28c1519da324c6548b8b15e2348c5bb8bfb185230fc22c8c7b191e32943158d0b1a3e34e43c28621001624f44a2860d0c5e258c4b589790ca20f8c2748d9689070ba432c448195d2247223ec00f1989113e083868a8787003466e43a789021c7a075c7630ac5039e07580e682870b340a1416782ce24721d1c57d0bdd0e8656b891c86fb2d4c48e4105820a183a1bdc47d0a090d8e5b2891683cb0c4c1be418d86c60792090c18d02410d4e08585b481d31a1c074428385060f92189c69d0dbd099e1338914846307644ca415b8cda056c14741bf847a1aca0adc43113f9046e64d8c9d0cbe1dd42b740d393c229ba02dc1a1180500f61e0803d19c6244a01ec9150bea212426a85071426016c46189190d1600f43e688c3122a21242fa84d50a0e284c08d405b923a00f6490891913760f0414f82ed007a0dec48a85070ffe011442483130aee2b4c2f7848312260bfc02d8beb03f62cac33182430492034c059890113e6210c0df83a3074e056a01ec915007a0c8442485f509aa141c509823111861f34345891884630f0401e8321123a0bb414f83530782248448a891d053e141c3ff823107850d4e48e89151092135462586f28463065c4ca40ff82fa0bc413c403d9376246401e80ff046211d42804231922a17d44dd8507123200f443b80ff1186212426a8a130236245428387ff008a0bb404381d9110103fe4dd83c1122a247414f83eb13a900f657c88c31232245442485f509aa141c50987ff06a600f4225849f0b8e251c682403d922a17d442484d50a0e284c57c891911861a2c47888e90aee0c4c07f82311642219c30a85370aaa294c257857f0c8e00f43de86d0846303fc48c8af906a624542fa884909aa141c50988c30d161d243ff80450bda166c227891515f224645858a9f16da16fc4898a7f109217d426a85071426230c34583a1122626ec48a83eb15f224646438b0b06662a7c166874f07aa2db439685bf127e0f04544823107be0d4c63888490bea13542838a1311861a2c552831311d223c43b788f91962345c6b68d3f1a02148a227c6d70cda19041458589084a1f2422782f9173e1c340ec87ba87430b3454486df16ee20244038bd107410d4e4dd891507d6141c1a987fe95f326ec1e0891d122a0a7c1f589d48edf197c2b4876e868730841a14ae98ed2112426682070e1a))))) (q (q (q (ReplayFast.packedGroup 6 0x2363528c7a8013002406c8919123e23d42c686ee8013002448b891906da12b448a816b122203640eb88e311d6247c45b808d0a2a143428981c90e2a04fa046c917095a24540eb840d0212219c45b84b30ce21a043438709027e079c4ad81f9124e0232259c4ad122a245c4338709027e2d1c5e944ad922e219c27e85e486db0db4488891701b2075c48c8867123e22dc004870917661d2409f81c912b614540fc874b051e2fa42e5820e86db24641b6891f0fa2245c433891101b222dc004891509ee13f419a84110e2e23445d9845f0eb21d2c2128a53061d0db606c891f06da246445b8bbf17fe1c24536436d922e05ac48a891906da12b40fc84fd124a2452256c915122e186428a88210bc90db60048917122a0364488891f116e124c11d870917662464468836d120e1d2c3e289e714a6134425681f909fa2952256c6190a2a30da1b6c8b7122a1c245d988d1122e131c53a8a5309fa099648a84d1122e137452a836d0c3a184c42a885110be1d643f785a709e905ae48f80d9122e24640b588670fa2099448a86ef0b22163c4328c6682d7246406c891f116e12b45df8bff02d512b648f87d1122e247c48a891909ee036445b870911a222a42c887d1082221245de447182721862125c24b0bdd0c5e5c481f10399092e3eb8bfb042b12d45a54203884a1952004c0d9122e2444004891f040623cc34187bf0e922dbc2c283268407244c48b8009123e1f4406c88671222085448b8009123e1f4406c8867066a19c438486430f8a080a10ac91503ae092c3bf87b10a2a18640e481f9031624aa0f3c4bf14d90026489891700122ffc48a81e7088a051448f41e781b200245ff89151222124c48f40099232036448b8911123e079c48880d9095a247c384823b1272104c10a838f053a265c30c81f9122a080c00441e788e20c5c48a84f703ce1a1452644ad92320364488891f0c6e22dc3208709108e29b468e84be8927190442b8d5888df0f9412241bf924606fc67440d9923a0364491818907560a7c1cd892081b3247c48b80d90c51101e680862087872d640a58aa514761afc40c435595a20f0a161cb5905860d5456843c39a020da668583e103ea000c2fa430f89a230da06cc0d9123a248c0c484ff1241036618780d9123e245c48c831791a21c6c34188670fa223cc18b88330a2a14342898ca118ce11ba18bcbff177e2272187c0d9123e245c0a2891484f7304c641414590ce1f4434188f3109212ea06cc0d9028a09ec489428785d20e3c16c829d130109ee125891c84cb212427e883a8497092c527823912b6260446b82a1017e21b2125c2e905b60e3c16c829d130207bc58c81850786030430c421585d208ec09284ad0826186414e80c114ba34620a2c917122a0514433891f0fa20cd433880d9123a0ba416c87251272080e3408687122e13f4433891909ee179425f88d10822117c132824b0eb2130c35d8203042a0a3a0a2c91901b2247411d82e9123e244422284ad05b21f141c78725053a265c30c81f90fa2002441686870d021842004c91911a2245448b88670fa2212427e8bbd124a00245128a5511c60a3c0a2845d08d619243ac84bf0bae1dcc3b684ef12a9036606c891f122e219c41e88e311d618b4336884709e2245448c851503ae07240c588b5123219b4433863711a20c9c22f871d098614fc14380e083eb345c4bc41e7983a225a06cc919123e245c46880d90e361efc31b81e717fe04940eb866b12221e8c4ce8bbf116a11ac270845f064e234438d86370cd60da4145890d18de041445087f70a79079e48c80d90cd6247c48887a3133a245c48a885707fe307427b8b5d04c2101c145828f09a22ec426e8463024e079c48c88b50e39072e37d836b06b50366489891d04f6063409281d7123232c46808c73150e19f45ac83310b7a2df45cc8ba5148e1484315862f16c22c7c48b8bff177e07240fa81cb116a061c0c281f71236190c3e2892105fa02ec4d18a9f155e1f5c2f7834318f60c3c6808cb118e62a1c33e8b59066216f45be8b99174a291c290862b0c5e247413d81d7024a07240c281871236190c643859b12d606340e581f703ea246448b892105fa268c5b08b1f153e02ec55787d70bde0d0c63d8c8f0b6a2e2c2e388d1177e2ffc27e80d90c7222ec6b18d0b07c234dc29b83d10a4624a4003882a861f19b448c88d1122e345c373800710ce290c2358a31143509ee489891f1232245c48a84f712220ffc42b891d099204e409b841904f6234449086710cde2a6429d87dd09720a4c22f84ed0eaa265c18b821084f732c46398a8716b216f45cc8b61163e2c2c2fb8917122a236c4bd834318f62db451d8911123e246426485151102206431c88c507fe215c5d884930a52043c2598d010dc6308461a8c870cbe0b0c6858a9f04f6345c18742359a2e08d2264cc7316b22a1c2de8b6117322c7c58585f7122e245446d897b068631ec5b68a3b123e24646588d01123a18640fc86b90c32245c48a891f03ce13f40fc8919122e245427b891107fe247429684c90ce219a43378a990c8612fc3e284c111a212e422f8b3a8993245442b8917122231a41ff852d08c6132235cc1c90316061c0c2891b0c861f1405d8c87153e2abc6478d430c7222ec6b18d0b09fa24644688917122a13dc48883ff10ae2ec4499866f1532) (q (ReplayFast.packedGroup 6 0x124a001c921000613fa0bcc30f14ca00220b0cac309c1006600c8cb68137111c39e4003923e245448883ff000617e40d38913123e2454488800308ae132c07b85f90a0e099c47a81ff06121f4414f885707fe026c11b83eb191618a433681f3124207ac641831903f6246413e83b30c6e2b340988bc50ff208042418b8912360b740bc88d7017a05820d3c91d1ac21ec42538d570b01026e47a87d10136099206dcb5916162db43838919122a31fc6484003923e2454488834b123e244c2ac851b19623084543867d16b20e741988b0b0d3a2df44a28b99174a183448889150cda3584639862f0fa234fc54f8d0110ae0ffc48c8b6d09661c4c0018919123e244c2ac851b1222245414f866d1ac21f441d5885707fe319450284e304c21a64121859d11a2036c48a862c81b7245c5cb89e5078607cc47f837508c2049c4d6889510fe224c47588e304c62c5413a808104ce19142cb80f70fea0aec0d3828f0eee17343ad88e10b6209bc1154003986a00241a186e30c5a1eb44f283c303e623fc1ba8c7b1642248468b812711d6238c13181db03d621742fb81fb1606099c2cb8c870236166c64782c3143a25ac1f48d0b198e347c0fa8003046a17041f38d33117634ac69683450296036c1dd434b923a355c28740db8696036a28dc7d1122a146c4798917122a07cc4888263109e19dc5508a8513c915664898a6500120a7c0478917122a247c3e888de8977323c2da8bef0975146e3e8851a8a1f24746b086410f6222dc51b85808407080c48e44e38cda0dbc4e7449b85520aac4d689e4874f23e41d341e588320ba417040d7950e079406b8b5916161a745b0891512f6143c2714201922224541ff849b156224e432284310d4e0802287c10f02ed0086010810f0d7e20245858a8712222a0448045019a7e345c28044e396b22a1c585869d16c2245448881e5138625ea1e6c8d10cda245428786dd109e1ec41ff84e30e12186409384f110c61a9c3568761079a182c3008263125e062c2ef454386de1ad434c453d8a5214de60b891484970bf41254529909e298c09984f086eb338c53189150266213c278402196162a1c2fb8b590d3a2d845bb8915153e0dd400c857502ee32dc01087ff10110dd62fb8b590d3a2d845bb83748a1f0ffc4fb450191e620c2184c911122a17e455041e596b22c2c34e8b61122a079418484f597f62b0c5ac897b17f6138635f817687870f0c53144c994c60bfc6178a848977308c69b8d6311b10f3648a884f18da271a1baca3b06e908565ac8a9f059a2d845b68b7712322a1c33e833116fa244c4888b8d079a085438344b396b22a7c1668b6116ee244c54384b317f61f940028a0b19b21c1a25acb59096912de0eb8bec896b2b2c0b544b3859a2d84543891116ee2fec3f2858312010f0e542866c86eb2a7c4898a871222202410a8374873b0cc42b743658e5219ec3084317831213fa187c24704c90b8e27c81270c31099617f864284970b8c17041bf8b36188437388b11439036627e86010aa2099a004c009122501a621886a0801306fc0048923123e246411b8bff01b2244403487a10e0a0d4c48a84ad1246245c49083150926062427f823b04ca0aac1548997096e0c3a034c919046e002449181bf17fe24542568189123e245c49085d1062a30d4543867d16b20cc42de8b7d17322e945b08b1f161617dc46d897b19fa1484315865112220364249876b1962111411d8c71190e0b941f28963143a2e2c2028d1700d2248c5ff8b0b0bee2d640c48b6d147608ec1728c87088a31c465885d1062a1dac5cc8b23185a340418083a9184607d41258d370a0234cc68f8d0b15a2323c63d86a5153e0e72034c26505560aa44cb8bf9038e01a40ed81f706c212ea187cbb9050731441474265922e245425684fd1ad21f746308a190a9e0992125c345062e268a0dfc91f0cfa2d6419885bd16fa08dc5cc8ba50a420024491818901b22d8458f89171222246449081bf01b2002411b891f12322444491891710ce06240eb81c90a2a092c5b788ef11ce0d4c34187050f42248427f892712b60e6c0fc872717a62f6c26e838d0ab2156c42f80fa837f245458588db095a212427e85f712f606fc3d08b6f183a179c47388ef0e061f5422084ff12c21d8c3b3842519ee0c3a0dfc76b190e30d467e862b0ca2258c48a8493124234fc65881bf18e20f9468b82830d4a2db41e18d010489092e5ac85bd16c2244406c8009124608dc5b68b770312075c48f8919190e248469f876b0cfa0cc45cc852116fa2e943158cb109fe249c638862f12c60d940048923046e062448c892103ae249c1cd83a91a0219f45ac83310b7a2e642908b7d174a18ac27f8c710c5e256c0f881f7196203646438d3f0ed60bf44d18a9f04960f9468b824486cb21b416b82dd0ce205f4423830517f6150a11bc91101b2247c11b8917123211d430a87b10a1e219c28887490622221459389af11d223c426f8816846f245c1b28919123e244406c84750e92245427c85f9046e132c4d743658012248c48880d915fe0bbc259823b06ca248418a8913096a174409282e503aa12ee1b58692896b00240c489228967244448b891f01b2246423a84b284972d6454385bd16c22db45bb8b1f122e092c48844b38a22219c2878a1e86db179450c416b91660f32084cbb3051d) (ReplayFast.packedGroup 6 0xb411b8913124618dc48c88d116da061c0c28cb10cfa2d641ce8331184223d43e888470c5223343368abb0dde31d45d6811b1642248468b8c73067205a434588a710ba2d845be891b04c22ddc4a2853b190e2e34374899d02be291c3178097167a166c4c4865f03760a5c50e804d151e101a016c02d1225001e48f800303160624491891911a2001c38d80d68287248c133889c800f001c00181891246050c004891314ca18b429b41438006247c489802d85fe06140c381fd0312248c1328623005a2472003c0030312248c48c88d1123e062c003871b01af248c47987d11139001e5cc867d16b20cc448b8b210d162df45d280d71222000c0c4891303e6248c5328007182e24641e68c73148e2d845b68b77122a2c2c2fb84f5068631ec0d38c21186a30541ce8ba70c1a1b8c4ae818d19622e2c202891f108e19b4475853d10ba098469f8d010a02052c51d8819190e086206bc0030312248c48f80d7000606140c381fd04ca244a06bc91d0e1200b645b813e800f32c433e8b59073a30845cc8ba70662245c590868b16fa2e94306800316da2d845bb818912462464468891f031624443e888470dde22746398721000e1c8c317802d148e19b40c680d7122e299448940d7907a21044d4886304c224545868bfb082a17dc1a18a3b18f620640d38639046a050a016c0030312248c48c818b123e1f44377891d108e245c26489128007247c01680d71232000c491884706a2145c47a87d104962cf20a1cb8b080a34040a141bb922a132c22b402d81ae000c01689191ae6247a0b4c7d118b900b6016891e8287342c1f081f50abe345c0b4402d8006035c01689230c51046e49188d1000e2ed2016c913005a245448b81f303ae2f12016c0031246035c3148917122607cc5e281d701ae000c4918911123209d4488800301ae244c48b802d09262a7c5908a87161617dc0a1891918e61b8c61a8c210cfa1a2c3a7856f037625144ab862f19620854523818d124623442c68c8710ae17e41ff81ff11ea0b1c3e8866d0a0e115c5da88cd079e1eb42968d17000e046c3f98a1d1a5a101a13ac65906e100865ac8a9f1642008448b402d861e00b2133c9c90805035e488835f122a247c001892301ae099c31b866b11e61f444b2847b152d099e48f835f122a035c001892304ce051448b426794ca244a10cc219115e1b8a06bc35f122a09d448f89111226124c48e81791226000c491827506be24543168917123e1f44336852910c62444590896903e60ffc42b87ad1a7e2e64610867d16b20e745d3833116161a745be8ba50c1a124c639862f123a32c44f28263025e04ac093841918da1e9413385430236291c0c68c87143a2e2c2028355191e31ec1a18a9f01ad0d2e49187d106950d9648e88b70e8d0d2e27b841706950d7e23380031246247c48984b7122e0cfa1a5c84712461f44032867506c90cfe3e88bd909ad0c261898b7685d7219c49189190afa16dc12e834509861d4451042bb94ae322213ac00304ea247c49188b9067e246213dc7d10c6e0aea13ac0031246247c3e88003124624642be827b1222247c13a8ce10b7223441a288b911421c8439182eb0006248c48c857d11a2247c45c88a10e4a09ec1a2891104ea33842dc880d12260994338836f108e2cba175c4311672219c33c427b923e244448b826f13ca244a137c133022e09ba10ccd01123e31f40d38c8f17160da456882190469080649188b904ba1c8459c4003923e2444001880d040209ec47a84ff12410aee19384d684032444001820112260aec48f4201861209ec0018911110e223c44a887f123e0804423829f1226256c33681f903e627a448b85b906960fec5218c6505d50d2e48f8985051e18f42a540d38292034a15dc27504de0aec48b43099222000c48f880d09fe24820e3c1f3135a071a13dc27b00060c24488835f0696247c1b8c63713e10d7e23c856d12310d2e1a5827b061218a448f434b922e338c4894345923211742dd84c286130d144888003123e0c245ff8274868b09ec184866d00ca247a18cc0f701d90c26336827b122e247c42387d1150a27944894201923a112c10043058faa2ff2026c11700990b0e2bc843f126214e213dc003123e244413d880c8577049c4f2427b89fe248213ac6e5122909be4ef891484c32e0c5c285c5060a173c56a424b8a3219ec41a4235918a1d720d3cc070b690636643859a8007247c49081a712222464001891d108e190468e866d0f6211d43a4828b0b122cbc285809b055a1c245c74003922606340d3800319c608da0c6c921123e069c0c68003122613fc11a8ce3122d08d647a87d11522181c1328912831b244c00181a7124206346718236831b091c18a837106be244c092818d053e0754125827a8443088467d409b923a1da404d422b8b9228f2100c91d0e120df20d3c003123e24440eb8847034e249c49084ff0736247439386410f6208ac4f08261040108ae001822b022e069c49084ff03ae249c488891d0f62247c320839b0e4e08d41308200846b247448f864107361c9c00488471222201411a86710cee281448942618e161bd211ac91d0f62190442389db0d3e10941358aef0e7908ae1e9800284031ec43e987d5051616041f941a7834e000c08b891f024a04743e8891709ad069e1e980038006244448a891f123a))) (q (ReplayFast.packedGroup 6 0x239c479891d0e0a24443d08849022e0624490849b0f320e6c0aa872714ea13441118597186e200c1f885690ad61f5461240e7803207cc488891d005e045c30c8133031223fc0e981db0cfa12dc585869d0e9e299469f87490ed6321c4248b9918e2345c49080030f1e126c19087d10faa0e6c30d8d01033a06645b68b91076a2d645c18ba516c214845bb8bfb0bf618bc0108cb110da0bfc17e83e513460912010c683046e086438c4019923e03b44888919123a11d401785070e9217b42f48197122e03b42f485ed022e062448e8749005e212447a8911123211d428385f91242338c0aa80e707360064393844b09aa2d6c22785a30e061d3200cc67d022e244448e8aff19c62c2c34e874f16b22df45b08919005e141c23a874901da17b42f48197164217dc2b785f902aa062447a8cb11242000c1cd886d1a020e9417f82fd16da09bc5bb8d3f00322c2c34e8b5916c22ddc010401982ba12d400c8b8c82bb31c41ef862b0c5e24743b58c8718e2345c48883e5048a1ec40ae8aa481cf212428389110bf2045c490800305520aac4d680e705160a542658427157a14940298401070d039e14880e70632109a0cbcb510e060136026828a81db246448e80ed04c2247a076c91f1222247457f891908ea00bc08b892100060624076823b0ba20b941378917032e219c421894c81db045c488891d123200bc0c484750a0e17e449088770e6a099421783210822338c14880e901ce0dec66480f709a21fb43f4820b0d861b2407684250cce109c1478d691af109be11d8315031207cc1b98a6b178a07ec1ae4265922e065c41742618e121f4445b88f515cd00be48e8261122a09bc4888921022e06240eb8bed07a6047c08e8009122e2ffc48c8265123e000c1198927005e0e6c382872710ce2474498898d0882287a137c91d123e1d2448c81171242000c488847515fe0ce467189170012219c119802f052a005c18f811f051611f420782b484cb075c48f80030e1222dc0b98ce317fe2fe448b8009023a047c119802f11e62dba130c911101a247a0ffc91d084a230c5d9848d12dd00be0178427140906fe4338749187100b6478802c82f310745668cd6822f248c08b88f502f105fe5998b3502fe1caa0bcc91f022e248c0bc891d116e1c245ce891882f305e448f8923022e229c48f81170a2e146459e891882f3000c48f8117124607fc21641179232244c1308117001207cc4918911182e245448f8179116e1c2409f82630e92212453181330e96079c1f8859700d105e608b8b59150e19f41988b9904c200244918179122624841328c1716161a742908b7d174a18ac48a8003190e298c097812b026623cc6588d3f123e30d468b891d18e60ba45e084190c5e34043ca8abd149e21b43c687e311fe0bf418080b510ce2db40e981db13462a7c2598aaf16420f9406d86a5037d09965328008822f045c48a891f09aa248c45c89110c0605e448c857d1a9e248c48f88b9139609743908723119d045e132826102f2045c001891f124622e4433891911a215f45b8857904ba0d1448e87250e421c8c25c82e9173e1e54193840f0a3a1b3c4cc86470ea6058c4254265982e244a08bc917022e298c489426184c224620d8c8b70e121ec4320830d036201a6336806884c3247c1308265124622dc4688709169e062c48a846704ea0cfa132c27504c2248c45b88d10e122d3c0c5826f122609ec256826112461c2445b826f11a22d3c13a89131222000c119826517661fc43dc84c714a613f42c8828f09a230dc5df816884f713f442480030466244417f826503e612dc483826312fa357a13ac261124622dc4688709169e062c0bc891704ea24540eb8abe84eb245c4918261116e23443848b4f0b22163c0bc89cb1092244c5328bab08e620e2137c92311e605e2133c9230afa2c22130c91d124605e400182e9122623cc3f8417982f2248c48f87091422246211bc7a10f7e1a0c66f879a84331efc23f40d9922a180c06c41e58cfe29320bcc91f02f224640f28915069624640f28179122a212449187d11226245c3c7812714c5079610c8913000608dc49188d1123a08cc17f802f05be050c0f2811f18cd08de60b8008846b212430742199246222c2be891882f3244c48e8923043205e4532871b122e24644688143177e24540a24219924631dc445420189de14ba0ffc7250e36104a0ddcc790a91065e34086870c2a2ce42f9800882d3219c27e84f708221e320afcc350d9503662848b5a805b1f0c368400787da1f22001c0070312000a003c007005a0f0448f402d80060624016409799ee0e32016c911012e24540038913124605a44888097122a0ffc016866d109e1eb44918007063a180c001818b032e036452f84fd0bfe15540af41979226299448b41698c5a245c48f826f14c5057e49184a90cda290c4338345179e1f0c43782ea82370b145684097923e248c00388b91232244c12e87230236248c00388b912320974391802d0cda2344001818b024a057c1008345081e025c018415f9226305c48b411b84f6305c48b40978b72065c45a402d8006062448c802d16e2001a016c0030312000c0168249048607ba016c02d123a0994489402d800e247c001818b124623cc4454007923e000c003802d123206246b9404d89be1392016c9110006062c48f80070312) (q (ReplayFast.packedGroup 6 0x2474212878908362ea42248aaa842f245401e891705d6246448f892311a21f4445c821902d10666291821703310bae01e8917122a13f44338139026e0bac48c85e50612109c336835906ae0c3409c8309026e0d64215803d122e245427e8867123217942138357062604dc09c8309084e248417581e68627247408681891ad10c36427830d007a245c48a84fd10ce24642f284270626079c4904313923a041c1a3810c861b0afc16c891d02fa21cc2128207123d0bae1848359007a245c48a82eb057e051448f430992460d6448a82eb12460d6409b8139007a245c56c8145123d0bae336803d122e290c433891d109a22f438488dd09b21f145e742e9868a0e7c26c42df8f8a3032163c91d08921da439e426f923a16ec20f84d884cf245448b838b04de2952037c06f10122db413342bb9246228421a82a78e4a285a152c71b13a10a0e20c8bea813b0274496427391e609ca122c089092e045a09ac4d5123a215c3cf8641048a04d20aacb7302a909ee02a8942838f24545858ade82c7245c4338bd31332058a03fc07f060e02cc057410d8f7e306a083c84f046e08f2046cc71174a0f9448e808d0236043408386bd038d08f611e891c84eb0c8419a891e84df07e462f426792262a7c53f880683ff35040ff41db99e2076a122c245122903b6491818903ce0a940764265953e211458f89171206098e1848a8b1959052e5fd87130295079e49183ab03120e6a0a5ca1d1716308c4bc819107a213a40cb81990296079c51f4257831617a432941e795a228ec0f342538312194a122c3fd18c508f63cf8c1e846f29e448a4223831207220d3c845163e245c48a8b0b11b633c4656417796160ccc48a8a1d034e326c64e82c514921ddc0bb87848437248c46882668433248c2c387231141079e40c81e6842f340451f42158772158a105c75f0ac508060d8875e833b06743af41db955222cc3f2405980b20e3c36241a7943a069c3b581da838f30d401786e3038d07fe40d868883f7103c642408d986a02320f3c81b0d12323a0edcc731971074e48a83f907e2180c48e8579177210740ff404d8e062c9c02641c78066064a0ddcc1519da28741eb897503220f44274819718462e2c1f48cb1191e23e465c8b991741064e0c98ced143a2e2c2028cbb1972323c5688cc712f206440dd83d0836f28745c581b6837713a43ba8198836f308c0cb84e88237323c2da8b8b184607d40c883d109d2065c0cc8ae3023628fa0d8c67d0d1616f20cec84508ee24d20cccd391001065e69b8800832730ac3fe41919a7e14120c6cd3f0abd0596317859a82bf23dc16b4117886e2442082c76f123d039e0f3892281b723d453140d98c2a3382040c3150e1901be1e48913153e29fc18940598022311201bc37903f500260048912805f0f7c31540198a4218aa004c9190032045c001880b005e006408b800303261114674829f05d219c411c800901ce00dc1a7891f0fa20fac03788490fa224443018b9f03e627940e3895b024e2a1414980d9112601644a4406f8e3e245a02cc8490e92041201bc91f122a045c00c8193053e000c1748b9f01ce00bc004857d11a233a43388445122200dc4338579134233844ad89dd13d207cc5ba84b9144a0a3c5ec8bd2806f045c48a8ce3122d0026017819311a2000c08b801919d208f411c8671088a34fc174829f196230d468b8921150e19f45ac891f00120eac66083310fa20164674823d047233041d588d10ce20ba414f844511ea163413083eb122a16b401b8191052602043f1894910da254c23080bd016a167410b825704a624240b2806f175e06dc61d821a80b32e6460b8a63173e24545858127135a321c43688ff0d3a2f1c3c687970f4a235c040830105fa074c0ed852111d6224c4338b6d042a118405a8a9f0966268c3698759164218ac55780db19fa057c35380590d4a31342e285710dbe0eec0c68c7d034e2e2c2028975032e2a1c62683bb122222ec3508c72832f340425d4193832600bc1d1891e83271a0c01788f3022e244448f80090fa2062438d87bf19c624544248a85057627943cd85fd0b1a323440788cd0f3a2b3c45588c71151064655e8ce882ab1efc512891913a20a3c3248c85068904261d5839a81db0eac4c082a70735039e0c88193157a33a2017c019022e24840c484fe8033247c08b8019031200bc48c891d1222039c48b84ad10ce055407687090e9622dc08440ed9222246401780e7095a006408b8189122e219c0aa84fd109224840768911123200bc07384ad0032045c0c4891710ce05540ae8003055a21b417f880d001103b60cb82a90556260407680090c0607fc02741979222057448b891d000621b41cd87c505fe1c9c50c800914ea234c465860303fe1ed43d5820081db244448b891d00060bfc119890714ea03b445f88c117ce1f0c3de86cd09de06ea0aec91d0f420d4c38280ec82ab245c27e84d1160e153c0fc895b186d03b6141891c81cf006408b8189123a00bc25b8b0b01ce000c24d886d1242345c6388b99190e1dac5328d3f0d3a19f43a788ff19620bfc18081d303b60bf44d180ed03622442082c8d105160414265842281db30d40c4839b1a0206740cc8b6d17222d643718b83174a2d84290895716ee18bc5fd846e81cf039c00c81f3122200bc08b86190266062413184b711de) (ReplayFast.packedGroup 6 0x245c03b84811232344c2bc8155083a26f433d820713b20a3c2d08a7c81b301dc48c80d3123a01fc01e89170a22022c02740d381be058c569807711f200f448b8511123e248406982490486147c5b340d381be0bb41c0891280ff00f448b80770c2a246203bc163031224642df8b6d01da247c4618d010ed604d46438b9902c6037c02781dd007a2c7c48b89cd0ca62acc49380d900ee058c02781dd124e0734076891f026a037c1768ad30f3e19dc3208847197e24841cd82b7043a102c03f891280ef31c43208847101a2a2433e85bd04020e0c1ea8ba5011632c41b78a0309020bc4610860d006625ac4898a9f120629fc3368a0504c6034c0fe8bfb1a2e0a4c03b87130c4a311c08d8b0d03fd022e48f880d108e190446181dd007a245c382879f0cee263465f808901160f1c32b87eb05ea134c26e8113099e1fea076c04f026a24740768920826b04d451181a0826b058c02781dd026a246448f80df047e0e8c0aa8a028343246406f8163123a2b4c1d1891e82c7037c491823f123215f453688b9123d055601e89170af20712083c2ed14060a845e1891281bf00f448b80df1a2619b401e8919122e037c30a8577020e055414f851110ce2f4c0b1891e82ab00f448b80df1a2619b401e891701be14444338155123215dc30a8bd3123e058e48e87491186110c0f04155807a245c06f810710ce0bb45cf89190aee28841a288d1062e248206fc03d122e013c0ee80df0a2a088c08340df820e013c06f82ab0552062420540df820e00f448b886704be041c0c4891f035e0e64393804f03ba058c0dc891d0cda00f448b8a431232219c2bc880d0c82244c06f870b083a06fc33c840f09ba1b6c082896f058e03540d083c481bf058c48e8749037205543368919007a245c26680df03f604120f0c91d1232245c433864111862ce433c840f0db610c42a3896f13d20b1c11688d311961ebc25541d3966606ee5fd808c8373041c0fc844c82c706bc4ea415582aa1e4401e866d122e219c0e98cc9123d0556083803d122e219c12f81bb007a246433687bf02c606bc48b886702aa06ec01e8919122619b43df8163035e041c48b8867009e07740c5839f067a208c55981cd024606e419e89190f7e245c4338001190a2dcc490831705d106e614481b9123a08f426c879f09ba2dcc4d28a0908c218d44fc88fa82ab055413e861a837300f448b82ed060e02cc48f82c30371055648b85b90f7e0d140aa41d3809e094c08341bb820e07e422641af820e00f448b81af009e077428a8222835f00f448b8867020e013c0ee81350cda06bc51989190afa06ec4ee892111322f4c4f4828f0c8e0a942e180de8377041c0fc844c835f041c027812503ba088a09ac395124d041e08383c1123d041e49189190afa013c0ee803d122e041c28a88b50a1a144c33684c1148612e42dc828f0062191c29f871d064e0ddc3198630820f24640838b711239041e176891f1232248c46889130cda15f4027803d122e15e43e884d704360d1452d872509722e7c5ba405b8f3e016a082c66d122e219c107803080b71c6c2428598809f013c01e8917122a246427e82670a9e016c08281891245041601e891709fa078451189951239016e48a884f077d013e02d891d007a245c48a884f046e041448c804f123e15e426a84810c82230c4db88d50ff6110c381826b0b020fd434d8bf31225041602d891d007a245c48a84fd0e0a04d448f405b9232013c082891900b6248448f83a3062d0416569890f1246097445c891e80b7016c01e8915122e13f44918273123d016e0278915007a245c123884f046e041402d891d020e244c17f8b2311ba1934461891e820f00f448b8915123a041c461891e80b7248402d83170209016e01e8917122a213c11b804f048e016c0278105048e0bb4629891280b7016c426817d0e02244a082c04f1232248c11f857d14da22e448f405b922a247445e8106809f06bc0c4803d122e245443384fd12321794082891d084a016c4f7804f123d059e544840882130d4c1788c2705b60ab43e28be6809f247448a84fd0af2230c3a4804f02ce27aa082c91f007a245448b8921035e016c48c84fd10ce1794176829f173e0424082866d0f1a0c5a082c29f10ce245427e8315049e09443878a2113de13141a2857b073e041448f822f0de6013a084c1af031200f448b8921035e0afc14f89150212051448f41af92322dc448e82ed007a245c48a84fd10ce179449188d10afa0d145e78b9f0e4a097445c891e834f1a1c340882d10521842034c71b054d016e336891f12420bac10b891906120c3448a8317007a245c433827509fa17942128849118601a41568573122607640c481a708ba06bc224875901aa1bdc4d8849500b5069e147863f176630143a081170b3e013a034c03d122e245427e886705d63324490821712320c241868317043209d463885e50cbe321c2df8d17186a2c7c585833316f6082c3af8b6d07aa244c54f81a7171a0f7c315803303b206241cc8d691a02068403481d9122a212401e8917035e0d1406a856503a6300a034c6f1154a06ec610806904b2309a046cc71174a0f7c315803307ca28745c5840514762064680808c843300f448b891510ce13f42f2891f0e0a230c10c8cc8861b0c2410b8921062e2472184c91505d600f431689168433)))) (q (q (ReplayFast.packedGroup 6 0x7e448c807b01120bc401d8849123d024e48b886714aa179457a407b80162d6415482ab000e26b458f83b916322c2c1998917122a236c2c98b7d03862e645d28b6d123207e410a8127132e0a7c48e876b190e31c415687c505a60bfc6588c35005e2a7c084886714aa179450c8033011605ac57b88d11032345c0c9403b922e247416d886714aa1794012810d144e106a012c7890f0e20da003c0250556003c490897f00762d2448a818911fa25b40f989171682001c28882f101c203c448c81f703e207e414f891d055a0764433810914aa17941478425052e11743ac827d13620ea40cf86fd00f60cbc32584991ace2eda02bc2f103b2015a03dc34105fa026202bc6ff037a02ba01dc00705e203841558025001e24844bf891912da07dc0f88b41053e24740c48057020225b40f989171682001c28882f101c207e401d87c505b61efa01dc03b0719015e48a807b00860bbc48f836704c215040d1892d014e0b9457f403b85560094007892112fe25b40f989171682001c28882f101c20a5448c81f703e20a7c48e82ad0312154c2a784250932219c0848a190c920ad452988d11362103c36386bb0a820ea41458b27123e10e401d84850a560dac1b08198800f2fdc0ec829f123a009449082ab001e25fc049896d03e6245c0708867028e24640fc8b41055a062400387b30f6223743d787a90f8a02ec05480570e4e067c60288fd0ed21d9c08089cd005a025c5104057853e247401289210556003c4bf8093000e1ecc3d8896d01c2237405d80a7008a0ab448c87c517ce07cc48b81f9168206244d8805701ee03cc15882f7122a175c2358a5280af06241558025001e24844bf829f123a024c4b681f3122e219c5a082ad11fa247c28880f1052a07cc48b81f9123a076415a840f14b21d2402b40938c82247a003c96d03e6245c012892101c2219c0a3891903f22d040c4866d0a22052434f84ed0556003c4bf891716820a7c48e82ad012629540038a2706fd024e48b8915169203cc08082b501260e3435786a90aba30f20a3c0e112da07cc48b891903f20a7c48e82ad03120bfc4e6886711ba051c188891e828f1b6c35886ab0d6e12643b487708243011424b8c0e81c306245a0896d03e6009449082cb0ce20aac007897f01e20a5448b891903f20a7c48e82ad03b203841238233139a219c48f8749105e01743208847164e0a2c2f6805708be0f2c370824513e903865a0896d03e6245c288829f123a247c1568b41004a2484155800f12fe19c4165803b047619044b681f3122e07e40bc840d0dc228340708915102204844fa8101028e0e320bcc2ab004a248414f891f055a2d04338896d03e6245c433805e81b323b443488d31145017e48e8641001e25fc0c480f1052a25b40f9891703f2076402e874900af24641458b2708be28d402b405d8312103c15a8b4911fa245407b87e10bb61b5a02bc91d084a117c3ac89b10e4e128c26d80d88077002c0c480f1052a25b40f98917123207e40ec882f139a219c5e987490bd217b42ee8be9084a00ec3ac89b100ae040402f82b5095e103c145817908b200ac24381ac80af1d2414a8b4911fa245407b819f1092118c08b884302f100ee14a845d08be0a3c1458005081e313c21082b5008a2d24053884312290096490866d084e0a444b681f3122e24640fc8b4105560ab414f818903b200ec0fe891b004a219c4e68a4300ae2fa462a858b0e59015e2e1891d084a06e4147863b0f761c9c4d8875908be287c48f403b830224544b684270076213c0f98917031227343368291123207e45a0829f123a0aac15682a910ce179452a85c3084a06fc48b89cd14aa219c2f28291053e2474156805d00aa015c082800709be26c4393865d09b60a2a0dfcafd008a27d4218845d0eb226c4393865d123e136c02641b988ba1d644d88727123e136c50f403b96820bc401d89c5016e030405383a705b506064b681f3122e06244e684270cda07e414f891d055a29dc538803900ba02dc433820f17a6109448e81d9030204140dc8089088e02b2003c42514321d643e289b308ba237400340dd935a03720dcc91d1a7a1d120dbc4970d2906be49188d1061506860d08922826f04dc0c28b871246247445b87d111ea24640d0c8d11529067649188b70e2a2e4a0ccc137001e004c4d3417d801600220b5c2cd122e2c7c46d81da82c7331c4bc818d03320f4208cc17d05da046448e416184a2093c1ac8cca82ab002c0c28302826b2d645c6816102d5046648f86410231046e3bc877b0449033604180cd015103be17680a881db07e430a81cc81c7047460440df9816336a069c1451355028648e82ed0741027605080e30139030e31b891e81172c7c0e3891680ff117c635406f836e0f42027cb0b163e17da01ec1f10185002e0b180d3007a245c03b8d13055a248414f807f123215dc15580df009e244c5f2897f05521c3c1378b19084e03bc58f8a9f033a21144da8a7f1a2e16fc5b6800b123a1dac6388c870a22077448f8d010116230c4238641101a09840aa8cb117e6310c544866d184209941bf8945171a1834019896b01b228e40768c210e2601bc5068b0c81db28745c58c2303ea06441e884e9032e2b8c06680830f6d036648e8425051e1d0c00284210939034e06f80d914060bc4069891d123e211c461836f007a) (q (ReplayFast.packedGroup 6 0x2cc03a891b052a0e1402d891c807b0e6418b8727123a26343cf82450c3d00ee0c481d103ee246409281d5123e001c01e89930daa0e0448e82e704c200ea01ec91903120c540038d6903a207dc09281d513261bac48b891f0cd61f7401e82ed05ce0b244fd891d0076057c08681e501f2016a01ec18903a207dc09281d51326247c00382e105fa02ec01d8b550df202aa01dc315073217441d481ca805f001c0c481d905e208ec5a682e1005e24640c480070dd6245c49083151ad22d345228bd509fa00ec003891f0dd6245c5a6814480770c5c049891c805f245409281d11326010c57080bb014e02bc490819f16aa0e6a015c51509f22d02013c7b10789009617881d901ba2af41098c27051a2bfc020401f81a202a200dc90514a21faa003c2a90556001c4cb8b19122a006c4278127135a245c14f891d055a06240ec88670cc62a4c336832112322f545838425003e06e422e840f07ea1d6443085471362234c46585510f8e2fd200fc91d0cc61094336884f02b610c4323863b13ea199c02287bb0fce247a00dc91905e2001c155801b004e0c841548b19122a265c48f8849135a245c2f382db0f8a219c13a81270f1e0a7c48e82ad17aa2c1c2f28109084a286414784990d761a8c3328c4d09be16a403d8411089a17b422d401b92420bc400382a905562c6448a8127135a245c4cb829f123a0ab40ec803b0036007c22681f91232247c424802b0e4e219c2f3868316de0d4c2f28a55004a1e640ae841b051e045c21e8c4f0e0500ae00f8919089a07e400d800705520aac58c8915024e26b414f891d055a06244d88092803f006c15482ab000e265c47c89ad122e247c248401b80162d6415482ab000e26b458f83b916322c2c1998917122a236c2c98b7d042a265c14f891d0ed6321c6388cb117e600f4015801b003e253c5478d01009e2aa409a802f006625ac5b68d17147625d4404819107ca01ba015c03b007a0aa41558007135a245c4cb8bf310ce32c41788b19122a049c46d8b1f16160a7c48e876b190e0ab4005818903b22d64031802b00c600ec15482ab000e26b44cb8b19024e0a7c48f82f1122e245448e81d90e9201fc026891880572e6422681f912322db45f08b07053201ec3388abd052a01840d2891f0e4e19741458d1700562bec5d9848b17b501ee178807a80ff219c343807f0bda332203fc687081e210c08b832a80c70aa41558007135a245c4cb886716322454093829f123a023401d803d05520aac00389ad122e265c5f9886719620bc458c8915024e236c58f8b0b053e24743b58c87055a002c0c481d916b2026401d82a90556001c4d68917132e219c1788b19122a049c14f891d055a0764045800b03b2062415482ab053e2474003803b00fe0e241d489ad122e219c1788b19122a049c15687c50602247c4248063123a11d448c4063958a2b0408b806301a22ec419789190c96179461e408b85b6247c3388cc90bc217a42f685dd10d62f8422d8bcb17720a3c598808a81332e6422681f912322db45f08b0708be10943ac89b11a2e1c9c48f884900562ecc5ed898f0942127c062408d811a247c43b83350bc217a42f685dd0ce22f8422d8bb9051e042448c408d85520aac00389ad122e265c43382f116322454093844d03f224645838299123e0cd4338807b80f60b6a015c3330b2628041dc8b7d042a00ac2fb8cb70375022e00286fc80ff0694030891908ea2b1201ec2a90556001c4d68917132e2c6431689148077001c15482ab1632245409389ad122e265c14f891d055a00ec1578919123e00f446888670bca01fc0b4403d85520aac00389ad122e24645ea829f123a00ec157800705520aac58c8915024e26b448b899710ce002c0c489190bca10942a0891f16b2022c14f891d00760abc00382a905562c6448a8127135a245c43389190bca109417882ad0ce21a0c17282db0f8a0c045f082af122e06240ec8a19093209f44d8864b0d760ea40cd85470cca155c56d803d05f5022e48b8867122a212414f82ad01121bdc0128bf3186a32c448e8749129e0abc58f83b916160ccc46d859316fa08543b58c8718e229fc66483351a2e0a143ea808b01121c9c3a1408b8c4e24645b6827d14021d640468b8d153e117422f8b99005e022c378828b006620244218167032500ee005808916b20aa41558007135a2c645858917122a049c4cb829f123a0ab40c4803b0ce22af416a8233052a32c4433809900760b4400381c305520aac4d6891710ce022458c8915024e0a7c48e82ad0312246430a8a550bca109404b875913621c9c3a14099973211340fc891916da2f8452a84250132219c3c6891e8133247c66486f71a2e0a1404689b10e4e1d0a046c91d0e92245c4338be114aa109458f83b90666236c2c98b7d042a1dac6438a190eb22a7c3de87c308be33c40b5828b011a103c4308b02812f118422e8661018d00ee15482ab000e26b458c8915024e0a7c1568097089a00ec3938919122e219c044891d0c2a29542f284250e8500ee15482ab000e26b448b899703122c6448a82f1012e113401d88670f8a049c14f891d055a247c2ca80990c4d038648b861514aa234450c4099923209f430a8a5506d900ee48c8089122e1854093829f055a00ec424891e812f1b8c00382a905562c6448a8127132e26b414f82ad0312) (ReplayFast.packedGroup 6 0x245448f866d03622df44a28b0b0bee2adc32081f312da04bc0958507109234040c481d9073600dc18b8727075231c430486bd0042247c3208849052601f403a802706fe189413c801f136d00864bf8397190e2db45008135004218340198d1712d625d40c883d109d2065c6118b8b143a0094523403b8ce6254418283211242345c4e98399072e33fc643803718e20ea45b6876b140204d43068033007623243f58a45090a1e7c24480fb120a09dc52886570f3609c430487c117c500ee48b81f31962349c4b5802112ea06441e884e9032e308c5c58a1d148e0dbc5028625052607f2012c1fd1409008648b8d2b1a5a2a944d1820d065a0ca41a6829702de21e200fc4cb08390076015891703e625b4097812b12be338c48a8507123e2124003818903b20bc4490801f020203f448c8021007a23e42f482dd184e12bc11c8abd00f201f403a86fd016a007402b84871559008600d8007007624840158917003e246407e81f312da0544080891f19c62454424895f0a0e0d440c4839b074a0ea401b81eb05e204ac5cf866d025e076404083971ad20cb40108239157a01e4149807d00ea2d0c37e8461000a063c5e4822b0d862ab41bd8057014a068c12d82550565008600d80070cda257c67189150a0e020448f873503e625b4095874905e206240ec82e11a52008406684510049007e003891f003600ac48b8ce3122a21244af850706a2062401d892107360e941d4803703d60bc40f9896d02562e7c3a4866d03b2007c178891703e625b4095895f19c62454283891f1092001c0c481d911f2177469382dd184e2af403e8075017a02d40ac80af00ae0114556806b0a59007e39a8081072e09f448c804d0a0e248404081eb052601f403a8b4308c22f2432586c306760dec00f404d957a34a4010810d019a0abc012403b800e0bc4015891703e625b40958b9f123e006c67189151092257c28383510cda06240ec8cc919a21e0c01e85e905ba309c490827d157a246403e807508c202d41db894100ae08ac556402b807600aa01ec1f90bc2113201dc01b0312273448f8007108e1904490802f07361c9c48c8bd509ba11b4110838d12be338c2ee8bb8805f2b2448f402787c602d4013402b884a247c320801b001606244e680070cda2484015802f07361c9c0a08cb118e2345c4238c870d7a34045ac803b06421f541cb827d12322db4371886708da00f422a836f0f62288450c8c3515121afc20e867d0afe103c33c83310d1a1a445af8c21189e25142f689571732257c0198ba5163e16f44b58a011206052a01ec01b123e211c0058189139a1094003866d124200bc1cd872707520e9401d8641005605042368867064224645ea8b6d072e0ed413e87d51962345c64386bd03b22d6439e84a301121074207803d00621afc04d81c10afe2a2460185e9182219f40d1895f06622c7c2de854716be28040c1890303a500f6212832513da0c440d986b10d561d5a01dc91f003606244e684d6805f1f4426b402b923e211c00581890c0a239427f401b809e013400d891f005e190401e803b10ae002c37589170056001c0c481d90926016c16b82d90f8a0be4276804507fa0fd402e87270736248202ec91f0c82215c48b8921062a0e5c48c827d17aa295450c84250e16107439e84df09960824044838d0ff606d42d980ad0aa20e4413f80cf08a6121c1ec405b809a006c48f802f0076215c37589170056001c0c4879f0cd627644908315072e246413e8bd514aa0432027c04d007a00bc48f803b10ae0afc118866b0fd5013601e802f123e00ec42b80070016076448e80a107560bb40438227057e167415e87df012a1084077401b8cda006a021ca0705f213b200dc709123e22dc0178641007a00ec42b800703b2006c17680ff0cae04642b9873f09a2222444d890d0e6e05ec10f82290b5d006e320885700360b6201ec007049e246401e88d10dd6245c01d802b17aa2954338802f123e215c0c4892101860c540218007123200ec00586eb122e247c01e84f700562f5452a8671005e215c0ec829300fa0a2c57983f50082247405083ab05da089c2ce82bd09da025424584210789010e4cb8b410b1a010c3208cff0e12283432b81711431010e005818903b224740508ce50462167458e865a80831d2c525403d8076001c0178671123e215c0ec8921007a0c5c03e8075123a124c60180b302c100f63758917007600ac003824f12322f5452a82510ce200bc48f88570312246c1918b9b052a0a6c393891d0c8200f40c4800704a2093c4cb89210dd6245c01d802b12322f5452a87cf04fa0c8c14d891d123e19c40178641141a2d0448d829508aa286420e886700b900f61bf8279083900ee4908189122a07440fb812503aa001c18a803b1a4e207c37d804106d60d6c48a891f0dd6245c4c98629049e09443388007122a00ec6938315031207440fb81f9024a07543758917123e07641cc83970ba20c5c1d48c130df6247432089cd108e1d24433809116ae1f5401e82f9197e24dc0a6828907ba151a020c3a905e6077a01ec0070076023c0c48125062a07443758917139a247c18b891d0122219c5ab87d50ce2290c4c982dd017e01d448d805f00ba107201dc315031200bc48f800703b200ec1678a45007a0b3c00589930312074448f800711ee2d5437c80c30156))) (q (q (ReplayFast.packedGroup 6 0x6ba010c023122e236c48a804b188e001c491800903b2008447a803505da00dc14e82a11632261c01c8bd7122500de0048023122e242c01b804b006a0bb451c89e314061f144338bce806b015c004800b000e248c01088eb11c6008c48b88db122a012c6238083044a0764599891d0c76017c09e813b00ba247431d88eb11c62cd459985610ace1c9c43d88ad006a2b1c3e380ad0dda06dc580405d80c2046c02e40618e121eea02fc91d0012001c49180211396016c0c5891911a2247c49188b70e122282025c00712460024010805f0e4e247c025891d0c82018459a8b330046245c2b080071246008447188eb0ace012c48e8781123e190402f87270012236c48a81d9027a1c243dd406180b6062c038404b923e012c02f872700d5012e0108023122e236c48a81250012095c48f805f0e4e01d448c8023122e008446d8915024a00dc004806f1046178412b8007124623440da84df166a14cc08085ed123e017c393808705da0184338825100f2008c48b8037000e248c48c87250e96012a03cc4b106421f64624891b08320a4c02589c107ee0672030c037000e248c030800880eb2474320807080df00dc0038923001206140c3891b00c200840048023122e236c48a8257024a247c02f8727123a19040384061942e1c94037405f923e001c4918023122e2cd459985610ace0084030805f123a238c4758781000e248c48e86410012008c48b88db122a0764599891911a21c245a787bb027a319a038c00712460024011891703b2246446888b503821b0202fc0610012008c48b88db122a055403580210012008c48b88db122a095c09280071246209c47a805e80df008c48b88db122a049400481d9006e008448c88b5000e248c46882570c861f14235405f80be246448d88d1057501ae00389230046245c0108847139601ac28a84d680d7001c4918021139623d40048023122e2cd402d8619031624640fc88d1036a0aec29885351a89018600389230046245c59a8b330ac2159c010887b050223ac2758919007901763be8ac6806f00dc0038922806f23cc01040238012018420a89150aea24644688b35166605b4011803700c2002401088f5156a2464468818b000e272c20a891500ae213c0ec899500ba1c2445087390e761a5c336405d80420184479800905da021c47a8ab5030a13cc59a8b3302ea2cb40ec8913145a01740a88153135a2b6420c807100da278c15c82c10762027201bc91d122607cc01b40639a2e058a030c0071245017e00e800880b723d45c3405780120084003892311ea015c009800f002e06145598987135a016a02bc05f0042015c003892311ea00241788061149e2b6416d805d0c322714060891280c3008402b8007124623d400481d9170e2ad40e6891711b624541438123157a106446b8913017e278a02fc91d00be001c4918709004223d447588e3001207640058b35166601843848d1b027d018655a891711b628e4485856101d6245409d806111b6245459a8b330e4e21f443a8b1303562c7421d40618e86022410183c680bf001c4918709004223d400481d9039221c409f405d825e048c02dca73122d015e01088f3000e248a027c8f31245008648f80070042248c3848a11123101360a780950bb100ee0c4803b12450086490891d009a001c010404d862e248a010c04d123e246401087270fa2227a010c919123e013455d803b0042245c46d89151666075c004800b123a021c0d2813b170d00ee0c5803b0285013648f891d054624840108917009a012c38d81e6809b008448b800712461c8c3908327181219b2025c8db122a002448e81e9024a021c00581d7142e0bb4128824f13c620fc0f780e5009605fc3fc8912809724741d781a901620af201ec45d11a21d6201dc8d11231008601d80071246008420a8915122600f448f40278a0e009a01ec00910921f441f5878f004f049c013403b800e248c48c88d10316008420a89150076001c49187d1123d00ee44e87230e4208d448f40378e1210944898a190eb21f1404b402b8e36248a012c8d10049009e0ec8464804b12fc20140218042002400389230e12247438d872503b2285c0b081f31225008600389230012246446880210fa2247a010c89d035e0ef200fc12709f2072200ec00d002a2eea00dc42505bd001e4898009001607640c48007123e00940108921003a006c48f8007031219b400f895f19c607cc47c891512da141c1f58c330e6a212404087d3004e0e5c24289bf04fa24641f78b271686117c582872f0eb1009e47c8a85060a0c843e98485148a2a6a010c66d000e247c00d801d0042062401381f312da04ac4af8ce3122a141c48f8849003a001c0ec86630e92309c4368abd052601f403a80b510a6015c074864e804f245c4e689ff10ce283c01e8cc8804b247405083ab0c0a0bb404382270b3a0af407b804b012a03d437e8421122a10cc424866d16fe115c25e84a11682049c3474021864a0dbc4ed401f8036001c48f801d003e0c943368189122e27345b78867081a00f4681401f8cda2a0a00ec01b1a02247c003800b031207645ac802b122e2c844af8ce303e60ee410a8915161625b4424850702560074610866d0c822adc0d885f716fa251401d8921000e002c015891712be006c47c8d271962177400e8c2116b22c8410a83b919c6) (ReplayFast.packedGroup 6 0x96003802480bb001c02e4023800e008a069c00701f5034600381a6819b001c0a140c7800e03e2062c00701b5030e00380e68183001c07940b1800e177a057c00701d502ae00381128153001c06840a7800e0332052c0071575027e00380c68137001c1ed4099800e09a44914095800e030a049c0071421023600380c08117001c0554089800e1c42041c0070151020600380a680ff001c59b4079800e2a7203bc007014901ce003882a80e3001c5a7406d800e29b2034c0071ae10196003809880c7001c04a405f800e024a015c0070055016e003808c80b3001c0454051800e11a2026c007010501260038080807f001c03f4039800e2e52019c007114100c6003889c804f00645208081172a0682010c66d0061006648f8019122a001c07880811092009c3c7804f0066245c01c891d0042293c02c89128043001c00c8915004e0204424878f0066245c01f8033122e05f45ac8019122a001c0788b9902122c8458583330042164c2908b7d174a30843068c87004e020468b86e3001221243c7804f123a0bb401c8185030e32c45b68a01010e31cc09789ad15b2315c20c806d186a291c68082b9058205944b5819517062fec0bb8a49171632e40b18c23191e07d456880ff193a0b143e68196807f036c48940278066001c48b8133004e036c48940278032245400385090a06009c04d803a804f00cc48b8019122a0024013891280732ad40044033800e006448a809c8033001c489803900b6002448e804f1482285c4f189710dc630d403b80870ce20bb45ac81d9004232c45cc8c73075a302c48b8b1f12322db4643809d1486027c5868cb70666164c5008bfb00322b446478cb91492308448f8a4f067e248a00cc91d001200e402782ed1482076403b80871816016c50b89e312e219c41d689171486027c6438c7317322db45ac8b1f0772246465b8b5f174a008404e8b0d0666164c5008bfb07ca287400c803319622e2c20280628073247c02d80490012247404382ed01621c9c0f1800b00a200fc0268079007600e406e81ef00da01a2024c081079e0124004818b1046002402d891d023a247c07180e90ce2285a028c91f00a2038c3364051923e02040288cc30cd90146004891d05da247c04081e3010e016c48b805f0012247404382ed02360144004891d00b6021c48f808105da245c42381e3018a1e3c0f5892100ca013406f891280cb0f3c2f5818b0b4a073a02fc0b1079e062c0248bed1225012604088470496178c339805e8073247c040804900722462024c917198619b201cc0fb0012248406281eb0cda01940408011001a045401c891d010e078c17680af0522016c07980991ade229415e804d00a20124489405b8012247459b891f03c601c40c5805b1232008c041808901a601cc48b8465122501ce08f81230831016e0048a4100b62acc091841880e3247c48e891900122cdc0f180fb0046050c5a780d70e4e0554150829d08322c64148861903f201c406d891280e3041c48b80fb010219b407984d710ce01cc286853f01ee01c204bc9191ae6247a048c091012e100a085c5f1095501de03b800881ff03fc003818c81b31e7c5b14043821e042c08887c513cd000e0218002817b185c06c404d817a0134491411b83b202ba01ac251006900de48c80371245008e520802281df001c077411381f62ed2072c18711f501f60c388fa8003000448f401b819a0a3c31d801a80f7020c044858080e70c9c08e88b5014d0006004829d123a0aa45ca811b000203ec0728b4f03162ad2000c29d123a0aa45ca891301f601cc000811b01ca26440278b4f01ce062c0ec81cd00f60bc45f98119019a1a1c5ba407b8552046c14e891d172a03940ec80fb169e062c0e681f90002039c4c8804f122601cc33d807b0f66046460c80cd16e901ee33d8847123a190448b8513172a03ec5a780830112264403e807b174603e41bf81130ec61d9c26e8cf70a9903fe07f83d082370ab459b41198f8a1e2c16d4117932e2e1a084cb2102fa2d641dc400b8016002207fc0070a45006e00d892281b3036449140418082248a07ec709124503860708922807b00f4491402f805e248a012c0251245016e02d892281f7234449140e381c6248a034c069124503e61b2892281b7036c49140f78982248a07ac965124503ce31b892281e30fac49140ef977e248a075c871124503a62e9892281cb05cc49140dd8bb2248a069c7a7124503461c98922819b1d2c491406580ca248a063c48f1245031641e892281872a8c49140c196d6248a05ecc31124502c60a78922815713dc49140a9894a248a053c71d1245029655f8922814313c4491409d8c5a248a04dc4b91245026625f8922812f231c49140958e42248a049c9cb124502464568922811b1c8c491408b911a248a044c58f1245020e2c8892281031f44491407f8fb6248a03ec8e3124501ee475892280f3019c6a4407590ae09b4035c85700d501c6620806f922e246426e85448037234400d8a1880d70ff4276406184a21f2a02bc057000e248a02bc91f1232015c0c5804b122a16340ec80d280bf139c491405780ae24644688007124501765c0892280af001c3c987990286247a025c00712461c6c0928007124624644688c6701ae247a014c129007200a453840378b1a23442d54035825229c2011c9230fa2)) (q (ReplayFast.packedGroup 6 0x21c003804f000a019c01d891e800f000c00c802b1232034c003872700e201440098060800f0024001891d0016021c000802b03b2019c00380090006006448e802703de061c0c2899705da310c073818b00020abc015891901a603840628471122e07e423586b2800f00ec48f400580562464069872700f2247a001c91f0012001448a8003122e219c015891901a600e40248071031603bc4e6877e800b000c48b8001055e00ac48c84ad000a001c027809d0026007448f80390035001e01589190126247a002c02b1232008c48f4003805624640018093123d000e004802b03b224640698077031601c401c891e800300140008007102a000c02f891709ae247a003c0010006245c014800910ce00ac00389cd015e04fa003c02b123202843438681018600e448f4005923200a40158093123d000e0008919000e00240f980290056076448c80d3039a062c0388039123d0006014802b1232034c48f803900e20024001800f000a245c48c81d9001a08ec694800103de03b401480d300560cdc02180a700a203bc4c38915024e2954256828e801f247c48c8089005100160048919006e2994000809710b5000e004800d005200ac0ec891901a6000c09881f312b229945e28015002e000412780970042023c5e680a70f8a0314055881d102600140178430800b034405486d904221a7a001c009001a00a40ec8919122e003c00181f90c2a03b40098ae5030e246c00080210009000e014800d0022007c0078003123d0086004879f03d9000e015891901a600cc149845f14521d6400488570c822464212806b0e6228341fe80db00060004144401f802200a448f8009122e003c579866f09f60fd4015891901a6215c06685ed00822ec40238a54802300240088029001e245c0ec8919031603b400f80a70042030448f402180ca103c0824005801200a401581d91232034c48f80390c82215c0358493129613b402283f5132a02b43dd8025011a02542108075000a0164034828f02f61344261822906910046006802900220024007891f10ae0bfc12380d900562464028804d00260a0c04680c700f60262008c029123e00e4015891901a601c2007c91501de00ac48c80d3123e00e4038400d801200a40108421001a00840188097001e02dc238400f8062008401e8028801b002402981f3005a001409c8011001e0a44006891900b600d4532812d122a011449080a706e6213c01f8915013e00ac48c84f9017a294c29385dd0be20244255866d13e900fe0ab8101018a2454015891901a601740ad8507010217542cb403d801200b404b813903b207240c58917123222d4335879f04a2015c0258387122a011401e803f0cd61abc0278082807f213c34c403d8cd6245c48c80d3109e27d443386e100de0432018c009122e0084210802d000a035406781390022003c00680290056076448c825100b622d40188021016e11c40708919001a004402d802b01a6033448f4031806a0e1c48a804501460b6c05387c50176294c23882e3109e0d8c03980dd0862262c214402d801204e44a180b9016e186404b8336804b00e401589190136040c0124021801204e4008800d0052076448c802d122e008413d824d00aa2a341c38915008a016c17f88b501b2018c4278919001a004402d802b01a601b401e882d105200c201ec02b123227d434b84310e6600f2010c011001a246402d8029007e00b40048139122e24640ec88b501a628a4053802b0eb21d94147840d004100fe48c845f00220a44006802900b6247c019c02b1232034c01c80d7007e00ca039c009123200a4053802b03b2034c51885e513ce0a3c3e280e7000a18ec06c89d709da0484146402d80520024120805303e600440078291001a00ac48c80d300fa029c32380850c920194490831b04a2299409688831aaa19b4022891510b2056c058802d00e627d404f810b0b2d01f6015891901a6032a030c0090032247401381d91232062c028805b039a003403040639232034c51484610191016e004818b00a2045a00ec00901c20d6400e891a805300a4015805b0076247a02dc009003224740ec805b00c600ac48c80a5123d018e00981c902721064030805701c610cc05d80b314f6235c48d406180322474013806080b7002401581d912320734052891e805300a4070800900320764009805b03910186004808708320a244f180bf00f9016e0278009003204e448e835915b100a60708009030e06140c5891d010e006401581d91232034c532891700b60a4409c88b5009e0c3c176891b05b60464014846b122a247c060808b0516117c51486b280b7006448e81ef009e009a009c0090026005c0c28116806f00241208958805700ac06f891c805700ac06f80188057002404382ed00fe00ac50b82dd00c2009c0f7805b00c600dc0048959122500de48b8913016a00dc5728117017e039201bc9af12320a5426f891b006e118407240b58866081405a88d7132d001e003891e81cf00241768171104a24e2013c0090022005c1278ad8800f001c01340a1800e028200dc00700350246003809081c7001c07a4097800e025a03dc00700f503860038a40809f001c027409d800e027205ec00701790106003804081bf001c07e40dd800e038201ec007007900be003802e81b7001c09b4037800e00da06bc0070339) (ReplayFast.packedGroup 0 0x244c00480010056002c0ec8003123a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400080a000000000004000000004000010084000000860000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400080a000000000004000000004000010084000000860000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400080a000000000004000000004000010084000000860000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 54, 59, 86, 91, 100, 122, 158, 205, 207, 215, 230, 235] 0x8400080a000000000004000000004000010084000000860000004000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
