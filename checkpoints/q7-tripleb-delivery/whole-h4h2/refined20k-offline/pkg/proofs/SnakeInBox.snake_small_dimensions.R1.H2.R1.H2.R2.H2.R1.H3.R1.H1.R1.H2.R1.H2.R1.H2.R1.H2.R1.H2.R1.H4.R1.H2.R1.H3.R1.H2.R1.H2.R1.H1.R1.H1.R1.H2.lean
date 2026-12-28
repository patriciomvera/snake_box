import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6394718a3)) (.fork (leaf 0xe619c31823) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x11f80e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2102202402803004)) (.fork (leaf 0x15e27c4788b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfcdf225c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145e84506))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12781e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2744a81d) (leaf 0x63e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1358ba)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1b42682d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1328b4)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2022043f871) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xeddd4254)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb4d62234)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x139842)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf21a433849) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x121892)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xda1341680d)) (.fork (leaf 0x16625c49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1025fd3f8)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe6dc638a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3946a8c5)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10a16f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdc5b124a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xba15426845)) (.fork (leaf 0x1b22844c889) (leaf 0x15687c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10d613424)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19623445883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf55e3258)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbdd742e6)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13b8c6)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 26 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da394628a5)) (.fork (leaf 0xde19c23827) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x120810)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14620c11803)) (.fork (leaf 0x14224447889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xff5f73ec)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21d42a835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x10b13f) (leaf 0xe45c124e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x14227c4e89b)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11562326a)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd85a9248)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x720dc1a833)) (.fork (leaf 0x13225c4a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ae0e264)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf15db256)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb8d6a236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13a8c4)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 22 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 2 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa25449815) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1318b2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021e434839) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe9dcc252)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb0d5a2b2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11c63126e)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e61d439833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdf5b724c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb215c2a853)) (.fork (leaf 0x17627c4d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110619268)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x5702e)) (.fork (leaf 0x13a2344580d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa213425845) (leaf 0xf95eb25a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11e80c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12be50278)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xde1a433847) (leaf 0x13e84c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xc758723e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4780f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfe5f525e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1d439855) (leaf 0x1448d8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe2dbe37a)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1de33c5788f)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11462126a)) (leaf 0x3a43686b0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21bc3384f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd65a5348)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xae15429813) (leaf 0x109e0c264)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x18622c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12b826)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb6d66234)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12263d272)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 28 5 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xced96242)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7a0d40e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x150870))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1035ff3fc)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11a62d26e)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021c437831) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xdd5b324a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xa213c2684b)) (.fork (leaf 0x13e2744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10e615428)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7)) (.fork (leaf 0x19626c45883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf75e725a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbfd782ee)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x129e4c276)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 23 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 26 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xcad8e240)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x16228448889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x130830)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc39837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe5dc4250)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3ac578ab)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x116e2626c)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e23b4758e5)) (.fork (leaf 0xde19c2782f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12581a)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1722d41c835)) (.fork (leaf 0x1422644a889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x10c611266)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x19226444809) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12c8a8)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbbd702de)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x125e44274)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1b43584d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd2d9e33a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2744a815) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x106605262)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1478de))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12a824)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xb2d5e2ba)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11e635270)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61cc29833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe05b924c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2844e88d) (leaf 0x2b9))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11161b268)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x6a054)) (.fork (leaf 0x19e2444788b) (leaf 0x14c868))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xc357f2fc)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12de54278)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718a3)) (.fork (leaf 0xde1a433863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xc658523e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2402803004003004)) (.fork (leaf 0x19e2bc4788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12f82e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x17e2bc4f88f)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x113e2026a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63ac6586b)) (.fork (leaf 0xe21bc35867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd5da4246)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10960b264)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x12622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee5d53a8)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb5d64234)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12163b272)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23a472869)) (.fork (leaf 0x1d21a433849) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcdd94242)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16626c49883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x102dfe3fa)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee19c2b837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe75c738c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac678cb)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13783e)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021c43786d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xdcdb224a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xde19c27847)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10de14426)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5)) (.fork (leaf 0x15623c45883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12d82a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11d88a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x128e4a276)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 26 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xc9d8c240)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12222408809)) (.fork (leaf 0x14224446889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xffdf83ee)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x128820)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da394568a5)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13683c)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd95ab248)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722644b889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x133836)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19224444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf25dd256)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb9d6c236)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x125643274)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1d61ac2582b) (leaf 0x140850))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd1d9c244)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2744c895) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x105e04262)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xeadce252)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb1d5c2b6)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1388c0)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1e61cc31853) (leaf 0x144681286))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdfdb824c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2844e895) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x110e1a268)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x6604c)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xba14426845) (leaf 0xfadee25c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xc2d7e23c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12ce52278)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 35 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3a4728a5)) (.fork (leaf 0xde19c31827) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xc7d8830e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11620c05803)) (.fork (leaf 0x19e2bc4780f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xfedf63ea)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e634c59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe35bf37c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x17e2dc4f897)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x114e2226a)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x1418d2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x124898)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1622b41882d)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10a60d264)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x18624c41803) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf05d9256)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb7d68236)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12363f272)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239464869)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x122814)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a2540e815)) (.fork (leaf 0x1aa2744a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x103e003fe)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11b62f26e)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021c434831) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12689c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1348b8)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x4e01c)) (.fork (leaf 0x13a2444688b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf85e925a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xc0d7a2f2)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13c848)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 4 6 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xcbd9031e)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x340580a012223846010) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x101dfc260)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe65c5388)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11762744c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1de1bc3382f) (leaf 0x142854))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdbdb024a)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1b22644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x10ce12422)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x110a1f)) (.fork (leaf 0x11e23445883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf45e1258)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbcd722e2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x126e46274)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f63bc7586b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x123896)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x16e27c4c897) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x107607262)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xecdd2254)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11a804)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11f637270)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e440879)) (.fork (leaf 0x17a2844e81d) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x111e1c268)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x73066)) (.fork (leaf 0x19e27c4888f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfbdf03de)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xc4581300)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13d8ca)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1c61cc33863) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x11f88e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x610a212422843084)) (.fork (leaf 0x19e27c4788b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x146685286))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12789e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x17a2b44e88d)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11361f26a)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1da1b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xd55a3246)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xde19c17827)) (.fork (leaf 0x16e27c4b893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x108e0a264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2022043c861) (leaf 0x148860))) (.fork (.fork (leaf 0xd212423809) (leaf 0xee5d5254)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb5563234)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1398c2)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d21e434867) (leaf 0x13666527e))) (.fork (.fork (leaf 0x720dc19817) (leaf 0xcd593242)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a625c49883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x102dfe260)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe75c7250)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c678c7)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x118e2a26c)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10c16f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdc5b1360)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xbe15c27847)) (.fork (leaf 0x1b22e44c889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x10de14266)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13623c45883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf5de4258)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11d80a)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x128649276)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 26 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x120890)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18620c21803)) (.fork (leaf 0x1a224447889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xffdf825e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe45c1380)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17e2ec4f89b)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x115623444)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd8daa248)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1422644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ae0e41a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15224444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf1ddc256)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb956b236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x124e42274)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 22 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xd159b244)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2744c895) (leaf 0x151872))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x105603262)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e42c839) (leaf 0x15069928c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea5cd252)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb155b2b4)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x138840)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x114a27)) (.fork (leaf 0x1e61dc39853) (leaf 0x1438d6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdf5b736c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110619430)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5b036)) (.fork (leaf 0x15a2744888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda13425845) (leaf 0x12e8ac)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11e88c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12c651278)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3a4728c5)) (.fork (leaf 0xde19c31847) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0xc758730c)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4780f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xfedf625e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1d439835) (leaf 0x148689288))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe35bf24e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3544e895)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x114621440)) (leaf 0x1141d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x141852))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x124818)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e27c4b817) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x109e0c416)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14624c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12b8a6)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11b806)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x122e3e272)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 28 5 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23a472869)) (.fork (leaf 0x1d61b435863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xcf597242)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xba1540e815)) (.fork (leaf 0x16a2744a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x103e00260)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x129822)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac728e3)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11ae2e26e)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021c436869) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12681c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xba16c2684b)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x134838)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x87)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf7de825a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc05792f0)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12a64d276)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xcb58f240)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19222424809)) (.fork (leaf 0x1a22c448889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1308b0)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee1cc33857) (leaf 0x1458da))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe65c5250)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f63ac5d8ab)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdb5af24a)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644a889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10ce12266)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1922a444809) (leaf 0x14a864))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf3de0258)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbc5712e0)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x126645274)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x123816)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x106e06262)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12a8a4)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb355f2bc)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11ee36270)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63d479873)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c440871)) (.fork (leaf 0x1422744681d) (leaf 0x2bb))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11161b434)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x72064)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xfbdf025c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xc3d802fe)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13d84a)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac71863)) (.fork (leaf 0xd219c31827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xc6d8623e)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x640a813024043084)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12f8ae)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21d439835) (leaf 0x144858))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe2dbe24e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be33c4f88f)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x113e2043e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63ac5586b)) (.fork (leaf 0xe21bc3582f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd5da4346)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x153876))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10960b414)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1101f7)) (.fork (leaf 0x14622c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb212422809) (leaf 0xeedd63aa)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb6565234)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x121e3c272)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1d21a433829) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xce595242)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde13c1780f)) (.fork (leaf 0x1a626c49883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1035ff260)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe7dc8250)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1378be)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021c437851) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xdcdb2362)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xee19c2b847)) (.fork (leaf 0x13e2744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10e615266)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x85)) (.fork (leaf 0x15626c45883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12d8aa)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbf57723a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12964b276)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 26 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xca58d240)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1322240c809)) (.fork (leaf 0x16224446889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1005f93f0)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1288a0)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x17e2dc578a7)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1368bc)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd9dac248)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1b22644b889) (leaf 0x15587a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1338b6)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15226444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c828)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xba56d236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x125643484)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd259d338)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2d44e895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc214426849) (leaf 0x105e04406)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021f43a83d) (leaf 0x14785e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xeb5cf252)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb255d2b8)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11de34270)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1e61cc31833) (leaf 0x144e82286))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdfdb836e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20238440861)) (.fork (leaf 0x1422744a81d) (leaf 0x2b7))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x110e1a432)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x6704e)) (.fork (leaf 0x10f18d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfb5ef25c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xc357f23c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12d653278)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 35 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xee1bc33847) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xc8589310)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12620c09803)) (.fork (leaf 0x12223c46889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xff5f725e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d439835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe3dc037e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be35c4f897)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x114e22442)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd7da8248)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x114197) (leaf 0x154878))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10a60d418)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023e4748b9)) (.fork (leaf 0x18628c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf0dda256)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb8569236)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13a844)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239454869)) (.fork (leaf 0x1d61bc35863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x122894)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x131832)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43a839) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc758e3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11be3026e)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1e61d439863) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdedb624c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762744d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10fe18268)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x4f01e)) (.fork (leaf 0x15a2744688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf8dea25a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xc157b2f4)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13c8c8)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d21c434867) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x121812)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13a2340e80d)) (.fork (leaf 0x16625449883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1025fd260)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe6dc6250)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc5b8b3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x117e2826c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1428d4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdbdb035e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x20230440841)) (.fork (leaf 0x1722844c889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10d613266)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13623445883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf4de2258)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbd5732e4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13b846)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 23 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 26 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d638c6586b)) (.fork (leaf 0xe21b42682d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd45a1246)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x15a29416825)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152874))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10760740c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xed5d3254)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb4561234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11fe38270)) (leaf 0x1ee35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63dc79873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe0dba372)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x111e1c436)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x79072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xc4d82302)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12f65727a)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4e16c82d30539021e043853b11f1130616186730bae174225ec125082512ee47f8673115a224225bc25f03aa094a25ac1c904ad12ce1cd8397054102f6476808304be02f2258c58b11d912663e28498895f0f0c1d684ad86ca0d9c14e44a384de1e8424cc7c9057912562c788ec8913127c04c822488f325643424475893e11ea1b1c47b06c30d8c1b0829c88e708bc4a2822a88e30f0c476446f8eca23da137c8f90f3a09bc3d0446d86a20d3414e446b85be0d52234c32d06660a82233cd711b010cee19d8bcc88cb0cec5e5446386762f2221cc33b178d10d619d8bc485cb0b94571442185ca2b8220cc2e515bd103e1728adc88130b9456d42f385e62b521fec2f315a50fd61798ad087e70bcc56743f185e62b3217cc2f9156d0fbe17c8ab487db0be455943e385f22ac21ebc2f9155d0f360058aa686570cac52a43cb8656294a1cfc32b14a10e661958a4e826304c451a430d861a28921cac30d14450c5618a8a1685e30c5450a42e7940e0b9c17889f887030b9c4fa437f91d617b21bec8eb0a990166474805886f71c9c47d436f915a14dc34243578f060f741d5435587760eb21a5c35d05390d2647b844f05720c7a1a2c5bb0b7a242a045c08b05390cee5e080011785067e0cf88f0866f23bc072803f01d10c864018805053d0bee5168a2f011314e404488f885f32aac1618aac85e72b245658129825223f2175cab9127e2aea0a6cae5029a2b9a172cad7058e2b6216eca97152a29ac49c8a6c8017296400582f506562a4416e8a4514aa2994005832b02622a4416e8a9314f229ec5358a6d14c2294c19b8a4285bb2a0c5408a3b126a28f2005c33b068a0cac52b82f514920c8451c830d14560bec17282eb05e60be416e800b1afe35f44dd400b8016272216ec2dd13ad0be617c89e085e70bcc4f742eb85d627fa172c2e5141d0bee17d8a1c868b2964534433b86560bd40988a7d14fe29ac5368a5914ca29545238337946a28b44968a2e85cf0b9c4f182bf13c90b9e17389e68657292c1628a4c85eb04c41908a3682630cac19b82f505e20b9c5048a0b140627dc4fc89f313ce04c44f24337862a2862195c30d144d0c86190831505f6286a190c30d14510c56508800314250c3650f82c114410bee17282f514190b9617582e513f90bae17982eb13d90bce17c82f313bd0be617c82fb1afa35ec4dc42fb8016271a17cc2dd13a90bd617282f113f50b9617582e513d50bae17982eb13b90bce17982f51af635e44db42f580162712179c2dd13a50bc617282e713d10b9617582e513b50bae17582f11af235dc4da42f18016270a175c2dd13a10b9e17289d905ce0bac6ba8d7313610bae00589be85cf0b744e642e585ca0b9c6bb8d7513650b9e00589c085cb273c16ec8e91395002e47289bc801300244c0800a859f00244bf800a859b00244be800a859700244bd800a859300244bb800a800f00244af800a800b001448d8006858f001448c8006858b001448b80068007001448a8006800300044898002858700044888002858300044878002857f00044868002857b23ac4738906854323a44728904853f239c4758902853b23944748900853323840054297919e002a14ac8cd00150a4e464800a852321d4005428f8e8a001a146c743000d0a263a08006850f1cfc003426f8e7a001a131c739000d092639b800684871cd400342238e3a000a10bc71b0005084e38c800284231c54001420d8e1e002a0fec5ff000d07e62fe800683ef17ec00341f58bee001a0f8c5f5000d07be2f9800683db17c400341eb8b9e000a0f4c5cd0005079e2e5800283cb158c00341c38ac2001a0dfc55d000d06ee2ad80068373156400341ab8aae001a0d2c553000d068e2a880068343149c001419d8a4a000a0cbc5230005064e29080028323147c001418f8a36001a0c6c519000d062e28b8006830b1454003416f8a26001a0aec511000d04e62878006826f13a4001413589ce000a099c4e1000504c626e8002825f001c26d8004825b001c26c80048257001c26b8004824f001c26a8004822f001c2698004821f001c26880048217000c26780008213000c2668000820f000c2658000820b000c26480008207000c263800081f7000c262800081f30024261800a81ef0024260800a81e712f400440f189760022077c4b7001103ae259800881cf12c400440e3895e0022070c4ad0011037e235800881b711a400440d988ce002206ac4650011034e1f88008819f0fb400440cd859e0012065c2cd0009031e1658004818b0b2400240bf858a001205bc2c3000902ce160800481630afc00240af857a0012056c2a1000102ae14f800081530a7400040a785320022052c2950011028e0998004814304c4002409d825e0012048c12b0009022e085800080ff02cc002407981620012038c0af000901be056800480d702ac002406981520012033c0a700090196052800480c7028c00240618142001202fc06b000901760348004809f019c002404780c60012021c061000900fe02f8004807b01740024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc0618088f48e6b206c47d4733903a23ea395c2cf11bd0ca619488f6863f0c7c47b4729912623fa393c89711fd1c7644788fe8e37204c47d4719913223fa2d3c89511fd169644888fe81cb0394477447d88fa23fa2d1c5a311dd14a616085288b43169c477459d8b3a23ba2cfc5a511dd12fe2cf88ee87db1684477439f801212fa18ac3ed073e2a7c5508a97152a0b7438c839f153e0b7454a8a97154216cc5418a8714e2296418a471991da03d45408a8714e2296418a439f873e1c6438d839f14b20c545398a5b073218b417d839505e21a1c1c089f1123e27ca38dc39f14da29c452c83148e3329ac5388a5906291c5e0e4871584fa09622a5cc870a963222389cb190c9e2c6a074c0e911dd1c463e987db12151c3e02e82a08d0f1a1c50246378c6e3512386c6371a850e7e1cf8a8c85f70bec518462d8c5a28fa384c8f5006a017c180468d85be0b8c16a868d10951c1604d828b044918ee31d88f08dff074c03d46d19a3e348422d88fc8d970f0c47a4335986a0cd461b407b85820d4403d46bb96d61aec5b646c3990e1f2c64446c1866e0a8205fc8f505fe02fc18046bf8cba071415e86bd800a0a82358cba705022e92357cb7916f62dac5b68b5f12b62d5a356c7d512150c0e18188f48d57049420d450b80a6142c47746a990ba17fa0d3c1a711e11a9e45288a112151a661a183b08d2b0ec44b583aa808b23dc16a83e100891a46436805510951a3643688f68d131f1c3e1890a89d7026c241c4a50449105e119822c879b182c308829e874f09841274325890623fa18ec14b049d0c5e1d387cb11f10be619288f685eb1884311829e85e7105c47e42eb857e13aa172c61d0c2a0a7a098c31d062e0eaa005c2eb0d120b94179830d158e0be40058a59026229841e682dd14e9002e1e682dd05ea29e4547800b15511a260a68af085d72c0c580868905d62bca344c30d15860ff421083ef829a2bba186c3ef0d120e7c547830d05ea29ea344caa5073e2a2c5408a8315462a5c49d8a94873f0c3453b8a59062b0b9c52e430d85ce04c453142e7873e1a24346830d062a1a1c173468d85f628ca344c62d14811a1e344868711de28042858a028d1323dc344868711de280c2848a008d1323c4501805714011a1e5008053140519be5d98007176919b65f6800517dd19a647a8bfb05c62ff2331c66311de32e41f48cb68cc732dc1f38cb88c8323d468a84431a2d18de47d8d41091e34fa1e5cd61059e358a195cd69001235aa17ac13114ce0cac31682f5148904c61e5863705f604c231bc62d14850bee51682fb11da0214517462f97c223f415d8bde8c5b28ec04f8a3c8c5730bc6218c45186a30dc614896f183d01ee03d80728c530af416282a08c4b234c42f884c8bff214c4d2884c8a6714cc342454791da0f141dd8547096117f63fc85fb90ba21422fcc58b0be10a362b484ef09d5098e47d88f70e4a2074131828d0ec117de094809f0d4208922fac8ef0b0217ce2b38569053d0cfe19f88f4842323e429a85690f3e084414f45f18e960eb22f6ccf9083e33ea0c7c8f10c7a07b40c782bc8bd723e42ef89a70f45179e47d88191342206a2f2c8ef0356070c2cf45df8f3623e22ebc1c7121107b6478850d03da18f22e7c34106720a822e6c8f10e0e17a428645cb91e223bc383850d09ba179c29e82bc8b9312942ab85c78aaa170e04982a08aaf04742ab45c1990e32241ce87dd11f10dfe478850d0c7a04a40f6837e8b7b07140b945bb91fe223c4d3889686970d641a5459b909a266442a4595891e23ea23fc47f11fd164e380859c808b23dc23482a1008a0c8a2c8c38701660e322c7c14b087a05da2c6c7fb0ffa0a7a2c5c3c311e9123e455848f11fd160647785a1034a15fe2d682bc84f3242413c8233045515ee2c688ec843f24bc10f4577822606b40bd4563846a044c1104561892208e410e42d182460892075c1cd00e501563a38749053d014e02a805311e1039e00280eb01ce0b422afc8f90f4226843d141a591de16840d2859c8abb093c12c895d0dc5156e3ce88f88ab3205447d4557846a08b22aac225045602442a9c237054115463ec87df057915363ec87d50fbe0af432b890a8a1b18e4478441d883a250c20b405580aa143447b42b185620e841c444e5893e13922a5c7cf0f9a0af22a3c53511f1150658f8b348a772dac11d8b6c8a73261c2d345318f4a23e2297c5d90ba10b2e69482cb1a55149e4ab824e899f09ec267439d990e0e746444525875e25cc1d5452398b231ba290ccc30592331228dcd4b0a35147e1ad83aa8a3b0fdc23d44e389c6355228dc4e31aa50f9e3f983e711ed1466380870d099d120e241895508f5145628a85a28a2f09444a9824c8a2b26142d2451387b223da288c7f30a0e1372287c5670a5113de24684f5839e11fa274c48d08fd139e42889af109d13960e7848489c7353c1668d5089bb137447744db91de141c26d44e18d061a0414f44cb8f0e132a26fc8d711c513762ce89910b3d136e47787010ad6167226cc1e50579135e33f867d053d131e26388ec89ab25d41d644d38c1e214a268c1a1053d133e0f0824c899b181c42b44cb8f0a0a7a0d4c1a911e113260ea824e898f161c4c88584898b22d445d890a89870a3c15e44a386860eca193c4a311f10c8e47b832712ca0c8a193c32711ed)) (q (ReplayFast.packedGroup 6 0x23f243bc281013e167243ac7f9064a126c47e412182220484086481186ba2042439c61910da212a437c237012608a2143c735050e1562433c60f0dc5218e45485a481130224476485f836200d40bc483d845a24dc117448f891a123c2d2483b8c1e217442b4835856e0a8a27bc4f711fd2076476826900ee02e240dc40107fe0a7240cc173128e05d240bc1ad03620a8240ac3dd076d204e13d8261027a096220ec41d11f9204604c807701d5123e24788fa8d53183c354480f84d204440ba480d91fe229c3fc85a485df0bb4177829c8fff1ffc400829e8fef1ffc3fac7310e3d1fce6498c95073a31ec3c6cc5d18cd030647680c1125602ea3b6ccdd19d910e66698caf08711dae6458c9c8ed3318c63e476798c631da3b2cc3b18a11d8e6078c248cdf303c61546698cde19a23b0cb7117091d7e5b88b8a8ebb10245ad475b968a2d6a35fcb4516c10fc61f88b34829b053458846b195ee2c42336c14d1615190657b8b0a8c6f18bc3b68c8c8c5f18a43b58c788c5318a43b48c648c5310d43b38c52886b0fcc3588c3c87e70e543368c26872b18a41ca83f3086a2f5a314c62f18210e562fa83950eca2e722fac5ef0ec62e1a2f7c52b0ec22dca295c4090ebe2d72204c4090eba2d1a204c3f10eb62cda108c12d0256179447785810ace17d4109821084f32554245848704f10fc6169840916410b4e0a683f1161905361eb814d15f100a6007800d057e012c169802886830d043b78777067218a2287c655037a1afa233c7870a560b0433a85450a1d0fae43985ee80b70fac02d42e785ce1e3217dc2e7150e0bec3208a9c87af0b9c1eb846715110b2e16586368efb1df431b478985961e223f3c77d0f111f7667b8d068fb733d468347d399ee34123e8ccf51a091f3e66c8ce88f9b336467347cb994e11923e1cc8519311ef66418c988f67321464b47af9906325a3d6cc5918e11e9e62d8c6e8f4b30c462347a39866311a3d0cc3318911e7e20c8c1a86772e4419d479d97260cea3cdcb6916f91e665b38b7c8f2f2da45bf4795967a2d423c8cb3f16a5002e0058b2c8f1f002c595478d950e0f5a173c78d05ce297a3c6ca5b14e50cae6ac832a8843355c19543fd9ab235721f7cd571ab90c361868b1487030c34589400b861a002c58b431587022bea186c78d07de10841fe8315061a2b123c6c38115fd1e2e1c08afc8657356c19544e39a9a138a31bcd3d0c6d1e2669d86368e1b34e438647839a6e1c32165cd1305951df668882ca8d0f343c34346639a1a1a1a316cd0b0c59119665a846488c732cc2314521996214843318cbc8a431484664476d98ea1dae6308769989e1d9e61c86b1984619b63178c0c88332f7420c440f97b6103a1facbd907e919a65ea83f28c5f10d4334866d17a618bc5f1466d8cda2fc2334c66917fd0cee5d1833a87c72e841f14399973e0e62337cb9b072910d63b284350cde2e643588ba88cdf19bc5db476597061d8e5b7876196b21d7e5a1875d96661d6e58e840996120fc60a68af487af2a6c17d414d8c82053420483f1157a2a641eb414d829a2ba2320ca8508cf296c53742f193e60bc21e5c9f105e10cae233832b0796359a195c32b1add119e233864107963592320c32b1ad90b2e1658d270c823472165c2cb1a611a1e3438d250c82346a343c2cb1a5d18b63168d230c823462316c2cb1a5911962328663198111962908ccc88c7118c3318cbe88c7148466544398872198c65d44398a42331a20cc419087218bc5f544398cda2fe220cc669180d103e20784190c5e2fa220cc66d17ed103e3348c0487eb0fd4207862f17cd103e3368bf487eb19a460143f387e60fd43178be487eb19b45f943f38cd2300219dc33b07e61ac45d843f38cde2efa1f1c46507c61ac45d743e38cde2ef21ccc46307321ac45d643998cde2eea1cac439072a1ac45d543958cde2ee21c0c38108320c5456083f48703053457642fb85f6103c1f983e3157d0bee0a68aea85e30e6431682fb072a0bc41c0868687d332b41e28caa87cf0f9c1f488ee851b0f3402a829f0a060a322a6c7dd0a990d8e47f849b06c51ab66438c890b821ab2039c2c100ee01ca34cc3bb0d31158e2ff885308b623da04ac2c1012a01ca10fc2350226087c2b14639857e0a322dec0350b7914be161852e89bf0b0404c807281d70b04075404d809223c4025804d11ee21b431c40098012137a3acc3e70a3d1d56160850e8ea723f446084bc8a231444477475184be12d23a7c655037a2a5c54a85b90b661afc07f88ec871f0e344b3838e8b13018c03c838a892b23b42c4898b09291d2e127894b04a505e60bb893d02f11d16385800910de1fc44714481890223fa05ac2c5016918f631e88f08c87190c478447b88f623fa209c41311f918fe31f88f086e30dc447c471f80021c7a3a1c81711f50b3616688d089731d7c47b42cf859e12e22c3c58711d916162c288ec8acb0b142b247418f3e23e2151c00105450df604f837c8e7f1e8447c42c985921fda39ec76111ed1cee3b188f6821b0b0c086437386e623e21bac37511f10de61bc88f886ef0ddc47c4739858201ca060c0c111d902e605c88ec817702ec47642ff85fe23d239bc2bf00510bf617e88f48ba3105447e441b883623f2036c00300d90a6e16185d0800f001c14d4307860e23d2182c30511e9) (q (ReplayFast.packedGroup 6 0x277e14086fb01360892268c08106e9088e09b822309a1277660f8c4118161d8a4edc0b900d202ea482c8f10df224124eccb19163606f40e282a087cb0f944ebc09b070d15fe2d5857e813b05d404e817681430864050821c93ab23d415383068a17141c1f640cd819a0a8202bc0570a1623da4a3c031029205d207ac2dd07ae03d4540492b88da238246ac2c705790dee47c88ad06f5234647c89470e810f2e1e58cf30fba260446843e987960fa446a8c4518ae30fc49543158da22c1c4788af3122e0c545878b2291bb0f2c1f488d511b9274e1e588d08efb0f2c3be47cb87d21f2a21cc8d507d210e2316c3cb0c5914861f485208f171b443c54669830a19a21cac6d1030a0bc41ca8c2a87eb06141fa45ef8da20bc42f78b8a881f0614207479f830a1e7a1c0c6d1070127463688314829b0bc4368814c861b1b44186462985e20614368862918ed0fce368818505e20fca3aec6d105e21d72295c6d105e214aa317c2f1030a1b44317443585e21b440c2843518a119b617886d10cd917d636882f10be9273e17886d10bde2e121f8c6d105e20fc2169c6d105e20b4a1ebc6d105e20f5a16ec6d105e20b72204c6d105e210245b0479580161e523c8c00b0f211f9e1e587e685970f2c165478987961e22343c3cb0d0d198e1e586628f9f23543e747cd91aa1f32231c3e908c511961f48ca908c9273646a8cd49397235466b49c98ada15bc14f41238ada15bc190410d824604324e3c27d0ea1271637489b6938705440a9829c938323f44dfc125045918762b4861d05d526f630f8690937714ec5bc46c790b2216c48546c58d8e1b1415e49b987b20eaa4dbc7010c321b8a15dc2bb11f926d63bf8781053d26ce61a8341186d26c61408707045526965b5824716d9158e2b188fc9347236c3a549a185b60b8414e499991fe19ec45f871c9327097c3a544f591fe127c27a498d828a0e9a4c5c8db10e5262654b85b315290b9e47c8c5f073a0b9a4c2c4a5024a089a3c7c7ff0f1e0a7a4c0cd0319d633ba4bfccf901a633ea4bec27d04a525ee17886d105a615041f88713160d0cc61978331121125de23482af065125ce04180850ab525b603e8237044125ae478827b024a069a0f1c67103c609ec12b4967984223dc6218c45066a30a46048c1289470efc251496589c61e0c28d895692c7097c3a5495f884e23f24aec2df126f0f0c26ac4d5075d1e3e47d88a70e461562005c6d10f1e002c48b8b0480170e0400548d5999e100c66846d19572045455d43cb8da223dc47e8d2111aa24da178c8f5079600ec1784185830a23d21f4c3e911e925661e888ec92af357c1954955829620be227843683431c4c5794197889e104a020c1a1032e1672015c04100561cda069c82f105a0af2067c0d3019e0e324a9c3d3076d03d654b80f5152900b60168736929723fc45f88e4929316bc2d8890a86f723e41bd85370ab5251e4c5853089fb23bc15e84fd0b01250e47b88f110da141c172860c927f23bc2d5853d0b4524ee22884369273150c3aa493790da23c249ac15512670a0c28b47e591ee21b428384b8856b0ad415143d18fca0f4447a47e58fca23e22dbc0310e6d1526477854909b916d62db85b5121523a60d188e8925b0f641d5492b98aa23766368c7f11b924a624e848490d322ec43449238c8e0af2482c6490c7906e617082db1209068e0dc81a3097d0bee3898b070c810b9e6338c7b191d0b7617382dd05f5244612f892312220eb4127802711ea0b6c0a2829d1021248e48883ad11ea247e17082db1205247661f891b982630a2330cb190cc22c6a423c6ef06dd210642388410b49246667c882f19f5245e58c81b51635245664383a51911244e66f8cee92230f0c47a490f87de1082486cb190cba2c6a2a8cb411691057e18a8b0f16462c9458c8b1b0c82057c3a783cb05cd07966438551191106ae0d581a30e7d06ee0f281bb0e7d21a64348008837f14c40df855a920f0adc209445d88ba23c2482c1dd03be0a7213ac27504a1240e0e881d30539240658c8655163512a625488fc8ba7174c14d48e58b4e26bc39448dd8f861fcc3e58ca30f9a118c46e46b38d66239220ec41d11f923ce47b83e707ba1cec475c50711dd23a62f2873e820300cc1504087810e14dc05c40ff952e2a5407f81010541239e14d829e883b0adc20e48e58d72242a471cc7f192505be093810f02de063a0c2cbcf05522f4209cc185027212fa470c3bf0759237e1e6884c91bb1f4466b88d111b3338c6788d00862f0c5c15048d59a3e117469048d18fce198c271878307de146c21048cf8d6e0af2466c27d11dd232e1d8896d075923263008605053d231e5a48b5e918b23dc27f886d0e75230e1df83b0918309344a48252917316844c783ec915723bc2d5853f0b452296246847c91431514294458791da14dc37785869133187c1d348978dd60a4a382c4a5024a1c122a3c7750ee6242a238c471078616ac2a342a986f60aa447c4895845225041154893853e184c175460383c2204a149c6030dc5056e149890a82b305640ad834a89ef23fc24f84f69123229c47f8595039e11fa447c53d0b5616a230bc235023220f2309c6170c260a7a43dc14705391cb604f809b0b391c86390872d0e3d201e13d82588c1b12e439d8243031d18263068609053d100e40388ff0806) (ReplayFast.packedGroup 6 0x2a8e1e788f89543234c46b8948953f23d41a783bb0be10a6e13d824c8093012439b41f58bc60a6c0fa8644940b23bc04d8a0492cf21b44b341fd850e07f415e40678722019c1c34a9d8936129c3934a9b86960a74177883495330eec1a183b69527097452247a791fe22b43bd87288e17304c617862b0f42315c3d38c6b0f5e31fc3e58c930fa2201438589d28c5730bc3154a918ad61ba43714a8f8216041c4788507148d28763fe8a1c92af319c64087c30f961f443f384e312ae146c3c186631a0233c44fc880519261fcc546c6c318e515465bc86af0d761542545c7fd0d5127ce4f9895f0541286647884ff14312a2647885070e0207b23bbcc350eee30da543c53b16e92a1666d8cde93db257c4f64a7f89160b3a53ec4ff0c9618f2193c32711f127b64f989ec947f01f4061409184fa08ac048822493eb027c11447c58a8a1672193c9f5064d176647c87c5147d15ee13e8224832f065c47e44cf8206041c30085d90bd2299a11cc08f0af508ce11c82331211055e0ab84ce94f704a45334a79825208a2492c235023a24c22b1c44f0ac50be647b8329124a0be253bc6730cea0a7a53ac2f505ca23c412e874a94e7116c214885294e3116447b4a6f81360f741c349cb972e09b45ca430d93960c344a78b0e861b0c34593494f96322c6c583894f160929a6626835f1895116e22d88fc94cf1ffc4734a65869e2382531c25d02961c5a2dfc5b90b7e0af2530c19d03d60a7a0e5c1cb07f60432247c48f14bf1fe447d4893850209640e442ab91da097c4ed42a385560a8a01dc6810d06224c01d8178897b23f424e84bc8ae315c42b9829e94bb06cc0d7890894b71fe4270889a8a5314b42944a5785c60eb252ac2a10aa6020405ac06900de018405a4a5391de0f7419b4a5198d6340463f8cf1192620144fc4a3986860f6451c4a4f95e61ac45918b25122e2c1432048eb84c20942293c8f1050209f4475863c84a3149c1284a4d8e7e0f161e288f494730b5451c4a4b84ba240c1274a49822606f40bd4a4791e20b942864a458392201a433c8db0dfa15ac4334a438ad61b8a520c521099b323c64886c318e61d9a02bc86d0999014e02b805311dd283650682ea8b5f23bc37b85af0b4108660418218947f1c944684639820a18e2282c0550a0928f61e089089477097c1274a3987760ed24ffc9b513fd152647787ed0a9118e61e68638925f2dac1228b6c86f323e41bb892f06f1283601d88f492b70a3447748df914e1f3a3cdc85d11bd1e5e3cd879716d62db45b18b5712b50a660ea825882b70a640ad44818b2a229c24042b38022005c1a582b307b20e1a3e7c8ff0b4a267c38c47cd9502296416e46c191de0d2c1ee85910d81119623287ce87eb11943e6439987320fd21c0c381164d272e1868b288f9f272c3e7441993963392207c40f030a106460e4871881e306232bc40f182d118e652846288bb0e7447c81e50cb6195c356445b88b623dc438845c93ff042450649c584be240c129478f8f1e23ea4e0c56b1389057e52c86d102bd21d612f8155100d21ae2018874801321ac00444a9917e12a44e049fd87b20b541d948f387b223ca44cc61911311bd62b586f50b5e0fb23fbc7850fed048609d81208d5723f424e86aa817b23b41df80bc90d314044fe47eb8ede173c3bb88d4882b33e467d85ed13fd077e0ef835d09bd032e3f58868816323f405880cb08291ac63c586b0946f0a0437e8250946b22fc2d34a3387f20fec14e4a318ce21692517c2a3053928b645388fe94571bec33d8896900b328c23144bb91fe201425d4a298a0e1432511ca2311fd289e3fc88a70e31289647886fb0c19288e3bd88ad0cd6252a510c5e91439287e3bd88fe943b176c14d44f18c3a13c417f461d8a02187250dc8f111ee286c3f247558a5a1d52472c8e511fd286e39889429433192c31f4643831a05743214a17850223022e9c5e30ba524a60f08928942b13b41754a138b1a166a3e5c7cb0f9928466058c128a130b4c1f88541122e2c1202bc0570a1223c2030c06100ca08724e6cc8f0a43273464f8520930725bc61f4825904a33ea037c06f00fe0872034c06900e208722bdc021003209f42aa44b191da12c44c1857a9247192c4914a0f8dfa1b8a33bc6790cee0a7a3eeccdb19be33cc3ee87e709c6255c28d878313032604331472b91621caa19fcc35067e30da506c58d0e461c7a19ecc37186a0cf447a496f986a25bc61b476b8ed610e2505c5070e7528260be892102f5281e1dd88f8940b23bc13e80e8940705140a4829c92cf0b9442542e385c623d2063c0c7054123665af8b7481eb23b453680f48e17272c46c462b8c56259a004c70b0011154e11a855294030d3c20dc48d0909104e20980b70835177647d85dd0ab1120647f849d039e120228ac51511dd181639b829c8a0b141430284ef05d527fe211890893fb181431c42d1894a0b420bfc11102fd1b165b586c516d927ee130817692c323d4181896106011c2605f8709054127e64e58ce293ef25841ba49f58a6a0af24f9c42511f91c6e08a871a93e314b44f7c723053d0aa615488f4932b265447d408981360e32042c085011127b60698003054126563a189950e6527ae00189e987420a824f3c03702e927960f7863e93c723e439188a70a6124c611689310451278608882690431)))) (q (q (ReplayFast.packedGroup 6 0x23c20cac42f085210c421988f7105e23f208fc431023e15ac45588ee823f0d6c24f819504f223ec22d8b0b11b61fe408f883b085e10a42188433039e1394245848706361e043bf835713720da453a88ef07ce03c447a8383088e114c132827b0306045453d8416870723c454488f30a32141c1c1431b885e127c0e78a0104f223ec585811f114e10c4219831b085e10a42188433127623f218dc8f10c32298c47883d108b623bc3ac85190a0e0eac474831b0c190e0e3f282430b0108462c88554832b0d6c47d8b0b023e23d43408279114e10bc21883ad07720eec2728195085e10a42188433127623f20cac8f10c3223f424f84310866116c2278445089a065447888ef0eb21f9428c85070422183213cc431085e10a447b8433105e23f20cac09b04f1047e1ad845b16162c4c47d87f9107210c447a8849114e10bc21985f116220eac1e083b907ce2b3445588ef162a127c07888f5088e09ec0e78233107a225408f819501320e0c2db8a2e962b23c454485190a0e098c2c04b1391ee0d6c588c43107b20eaa48ecc2111ee23d4605833512392316478816f11890f461e883ac961b18542f48a1c961723fc1ad8b0b03aa23fa585c42f08f623fc24d88fc93cb0a0c12c45358cda279224cc4990a6a157a584c3d1075d1fd639187f496071a1c4b24aff8b6e23d20adc7e902b529a653488f693d7245415083a1990e0e8464449e58a82068417844fd824e13f249ccc87191224544f581e48c3b14b449c44f191de15fc28084f10c3a16841e883bb09da06ac15e43278bb20c9a1d2c3a50541061e391855a8307140c47a8a0d02f20bfc0c3818307820ee4119883c8cab195432e82bc83ef07dc4f2472191de23dc57f81e9151d072e08881ca807704b4287803b0efe1c823fbc7230fed2c06255849d0e31261e47888ef0e022bfa21ac8ef0e0210d2095c12d025615fc2d08987127d09165b5824516d9263e4c785a0942b13e417a8a15053d2bfe47788f70fda23c4283859d032629a602a8a6895fb0d6c192415d82ba063431e48a591fe0d3c452483f907e21142d24afb885e10a42188433105e23f2567c3d10c6d2b2e1a1846a950b0d2c1d54a6991ee23c428387ed034a286a4dcc35f1371296613781bb0579114e22384530119096e47884310866116c42483ab115623bc28c85cd0a22150c02a425584b609c412a49cb8ede0af213ac25b04e9255e47a80310e6e0c3c18147838ed60614385c39d18b91b463c1851a8c6f0f741d7426588a60994046450994d22b3c3854439959e255a1e5cacf08322a141e542f195962964284418594d2296456589cb0872061417886d10c6e327219dca69159e0cea3eecacf0fb90fa65348acf07d125ee5658a5912f5237656788dc8ecb29a43b24395959629644e583948bdf296456585ee8f5b29a43d6452394d2148a0a6ca59029918a65348a591596272c314475d94b22b2c3ae452b94b22b2c295462f94d22b2c52c89cb0c5d19b652c866c8beb296456585f4939f296456589ce87e3296456583f085a7296416942dd94b20b722a0cacb0a8110265658a5908111e56565879480172b2c0058b3d16a5138e56784e28a372b3c28d4af994d2315257bcacb16752bd65658b3895e329a462b408d947a24241e983b480eb023403a873884cb09940d7817a8a7314e42d14aef91ee1fb428184b895db23c43808501148d2bae1f083aa919f1ad44674029806200a2024c03100912ba63f687e491570f7428f443591de15ac3f688ab09f90fce5658a6914b20fcc3b28ad108692596567878912c921de49d88fc81a727cc16280d28aaf047411a855710ee08a2573c8f109f61974553471b822a1d0c4d5871a95cb2174307884c95c72aa40bb49e791ea2aa442e89e695c3229c04188f895bf27cc2e84add8a0e2b6e0d2860c95b323c4283886d0c792b5e3af839895ab04a42864a3191fe22a4518496992d20bf202ec07900ba031a569c12510792b4660f896f18412b3e47e8d47094e35223c8cacb16761e42357cb650d5d091e30987010dc50916123824505412b3617183ab07b20f7447b88ef0bf215ac47641438c3e050c4784acb965e075c59849bb96ae2d8c4dd4ac987860eb2563c03506662582562c3dd11dd21ee4fc8cf0829f053c43d4ac38ec62b063b08668957f1d9c3b54abd96d608f45b648d9968214ec5a488d8957709f44604a0784fa052c130825886d30da41d543d786be1dec50383b2845f154c11740f594b20f5c07a4ab996962d7c543457b813615ea55bc65718592ad614e8099070d0f5e1eb82dd13122a0a559c3d915312ac60aa8a4493e323e446889f10abd2abe08a855894a309740ea831c807b011c01e8302947b0ee451e48d587421f6446a49d7894a275a1f2c2b9094a0f922e7cc350b9e30da4e9c39916ea2e223f5cc350fd630da051c0a3054125c61c38971071112d612e84b4913b227438e446f84fa0f8e0e482568097014c025846e8733272c1cc433b93961e5c5b2833b16f21e7c5c687a507c6148c32b87af185a1f2c62187d118ae29444e94669939619a2556c9cb07c51e764e5879c933b272c19d43f393960fca21ac9cb086922764ce871886ef22744a442d191f20a8425982a706ed077616881dc9557165438c48d591aa0a82554c44311e92a9e30c87010c792a9643682e510ad) (q (ReplayFast.packedGroup 6 0x23d416a84a513aa05240a282b519b60cc24eac8f711ea0b540e482d90aaa336c198492186962ad22aac4a5021a0ad2198c1c919360cc2224c32d13a90cc647a88f7066a302c5c08af313a20c343c88af714d603d45278af5169e1e5c4ce879f18421e944dd8b8d155a195c6168c4315e21eb42528b5711da1034202857b0aa903e647a88f7066a302c5c08af313a20c343c88af714d603d45278af5169e1e5c4ce879f18421e944c389bb171a2ab432b8c2d18862bc43d681c916ae259469988ff19d623f447684550892097422d8d091552110449088fb19b61fe4429814308de095c4778a8104e226241788331157203e45c484150732247457c8c9b0a09261e4b288fb11bf23fc3fc88de92cb23dc1ec8965028a05241b0869511e925d6554885310d623ea4b2c1d504ba093a4a5c487090910e666d8c7318fe1f0c3e588fb18ce1fcc63d88050871155667c88ef150214144c482f10aa910e666d843913f233e467d89190fba109c49cc939139924fe0ea825d049d0436088810c856b0ae41a582b5156924f6049823092770b8c18d4937987e2be2497c8ff115a19d42d2490f806e27ea46ec2d5126d0c2e18582fc91ab268418d48778c82150216cc8f505b2255a33cc6790c39089e4a8822690cf0f7434a484982521222324cc1f181623d463987610cd2277457c8c670fe631ec40289f919e2340433182cb09c6243c28d870d0c5a33f46778cdf0a42323c3248430907f2a04178421b843624f410e483b8a822d2a41cc5910aa520be50182588fe31c0451447c58a821d6a1c8c34309660e421c3cc87191224541c3476587ba1a52095c53d02551d56316870b8e1a146a36dcac30ec919265798c87191224541d087df13b214643b086690c6f1d8c3f587648b5b2bcc2d68c3e870f1f7c46a4313893e0f6404c851f06260e1a2facad504510fa660f8c2d18e62bcc47a8c0b182618ac6148af10f5a23741f48af90b5b30d461b89dd06721dbc16285f48a131e8c6398af311ea302c18383bb1826317461785090a460fa43378c8719120e8433487d9058a16b2313cc3f15f2319a30bc0d501b605ea19dcc2111ee326c47a8c0b14720cd462e833a835723bc2d581ab0b4117d62d68668814b03cc06d80a51479170e12e813d1411155657c8ab90aa916b628c8760858b2c6458d89d9058a195219dcaf313a20c3457b80f5149e2bd45a786af171a2ab432b8c2d0f221e5c4ce879f0f4a148c639833b07d224541d08c2913b2304c20489d28aab14d448e450598e631b4282454d98f627321c8c391071a0ab42e14547914e226a29acb890731149600f8023125e27645ba854116962d7a066c39100ce0332199c8f5006a0ccc181451994d623b44778a8113121d72282cc7f0f861fcc3e588050fa227e46788d010cc62592183c30711e90cc647a82d5147a0cc418244f1892e121c23f44e584d629fa266c91d15f10c1e1838921060912ae2fa866888eb202c298445384ba07544f240d399f2034c67d444f85021bec4ef89510136089a223ca7d11e110ce1478530886331a463d84cd0e16323a133c26702ed10be2b8829f0a060baa214c35b07860eda017c02f0e6d0e8e12f871687070cd4604436991de23c447b8a690a0e1fb43e243418ec61d9218dc8f507860bfa18cc3af0a4a293213ccb6b047e2db213ac8f111ee23bc28389910fda09d42b38a1a84eb14fc25f426587a225d45844185830a18bc63986c30ed5096e30b85c6811f023c1504197986a151c61b419589e616b424a41838cf6219a0bac9490929034607d8504809b0d6c23a403b960a14d44784025885e10a4218843308b62c2c01d802506be1e043bf835713720eac025893b11f9012e1f388f711de23c417285070e0e14442e6853d00aa250a012c8fb161600ec0ba8afb11ee10cc08f818304ea229c3fc842f085210c422d8a510a2e24d412e87cf0e52210441f894b050203cc478824f11ae234c45b88fd03a2074c22284a707ba2b3c31b8a9b0a4a0afc57f805301a201340f6863d0bd227c401283dd11ea0c0c51e83a307120aec02585470682192452441838862236c455880c82eb2c2c47d87f9114e00ec4778433023e060c57d88f7085e10a4218845b14a2145c12e87cf0e522104140824f106e23f40e881d308a22a6c4788ad9057e2bfc28380250b9a143434f87550f1e04543138174830723bc218845b11b615ac37e880d11fa113c228835b11ee23c43ac86190a0e24fc12d860c823f075c33d825d049d00ee219803b04ba094201dc8fb161610c446d811f007615ac47783570db6203201dc11f1616236c47d88a70ff210c422d803b101a0d7c3c0877f06ae26e41d582f511de23dc1f3818308662a4a0c1c8f115121c0428381a50b02250c41c826280772c2c46d88fb0ff210a4218843308b6075c3408683032a015441d826500760d7c1ab89b9136a0eac47783e701e2140c25c873b141a090c18180d9030623c454487010b0100ee5318b0b11b623ec3fc88a7023e1c6413c88f10d061a040ca805511ea12ac22d826510ae216442d883b03ae10a4218843311de2a24380850715b21434094803b0d0210bc4c38319032d00ee565886f007613c42bf858109c216841f387f10e4627fc04f88d1057615341c44279885e10a42188433127623f2132c42f085210c4219861910ee) (ReplayFast.packedGroup 6 0xcc612e846e865f0f741a5869486370974128431198162bcc4e8830d0f221e644ce879f182630bc3d087cd149e2bd45408a6b05e22d2c64d88f5080a33e4675833b07d20cd416a83110a110c2e47887470e92141c26b85cd0c3a015216cc1c904ba093a159c91f09a9016647a88fb0882035455488fd08b6126c0ea80590566016401688fd093623d447d8aa908b624fc0a48145027a0d84435885105c62b2447680a5064a2224455851f0c3a0f6447b874700950ace4b28149028a0d84435885105c6067424284870a3e230452b820181e209c451e419d8292075424d840b081a0ffc40d830b013203c40ce40a585c60d8456488ed06621d1c289851e80b3050c49f402d91f60164052802d08b6203436b823482f733e44f98cfa80b323ec0bd88ef00b2029447f802d11fa203446f81d7094a1a0c3408055013623dc15983e506ba0804206857a8403280c16c417b91f6016401680a51a6623fc47e880d11be1294341868100aa23dc15c83d90402000418588fd005a016405288ff1a66203446f86810d0601546108c0b15e62744186879115ee0b8c1818a6b01ea293c57a8b4f0f2e26ec3ce879f11ea23dc19a87a516ae19c446c8b8f155a195c6168c4315e21eb464d853b168212940eb88ed1312342416c840d02f6101467c8ceb19b61412185c149028a248216cc3d905c60b642aa42018d021a0c02a8c2118162bcc4e8830d0f222bdc171830314d603d45278af5169e1e5c4dd879d0f3e23d447b83350f4a2d5c33888d9171e2ab432b8c2d18862bc43d68459193614ec5a084a503ae23b44c4845b1a121384576812919d621bc0bd8333057208042028cf919b61412100c2f313e633ec66d850482f72be448e83990ebe1d6c2bd883e818f20744d040a5814a031a086c3c109c9031e12e813d1489029647e805911f600b422d88f10c3208d405288f105c60c0c47681d50c32126c22d824b018e0f9c1ec83dd11ee23bc28384db0e0217dc28640c785c6147a052c45b11fa016447d802d11e2186411a82e3093623d4100835b060620d447681d5021a031c47b87490e8e23c40ea88fb09020d6c17186190936116c12e8325090a1a5438a83ad04b2296c24383e711de0a0405284db0a0e05ec04f86a50a1a080c53c40c785c60ae412e80c68403116c47e805911f600b44788619046a0b8c24d840b08020ffc1ad825d018e23dc3a388f111fa102c1ad849b14de23bc283830311da23ec47a82010d2a03c401e40c791ea0f644908067018d0c0e47a80370635031e0188303013a11a202cc02d11fa116c55488fb0616116c02c814311fa118455488530806031a185c8ff101a11843fc86830d02186442a805514e223c20f5c9250aad031e0ea8149028a0d8a02cc1d5005a0164063419d84520f4c11940c788b60d6c478861912e9016612e8806805b23d422d8059006e00b449d80c7028608d447d40c7805a23d402c8037101e204446a405f80be031a016c02d00b209745c08c0b11fa2bcc4e8830d15ee1e4422d8d09155223ec0ce88fb1552116c0f5814302920514429836110d507ae0ea8a3b00b1067647f8d33101a237c23087f903ae2d5c0a181eb10aa14ec4e3805505c6162c3cc88ef0f9a24bc0ce819319360c1c4ce8a4f1682095c188879f15ea2d34140827b183e26ec46c88f1171a2e242838aad0732167432b8c1307ce1d34616862b1852128c61b87a115e2317461f852318d62be46758438805b23dc47a8059006e116c20888ff005a050c23083c306150c3e5918af4805b23dc47a8059006e00b41e1830b86160bfa016c4111a6623fc47e88f708b22c1447a833508aa308402c825d1702302c57989d1061a2bdc3c8845b1a122aa422088fb19b6203446f88a70ff2075c5ab8b0110aa14ec4e382e30f321f344ce8a4f0c821e7c57a87a5169e26ec5c68aad0cae30b46218af10f5a0f0c1ec8257060e09c4187832f082a00b42aa840d10de33ac234852517120e6448e8af919361412208c8f500b200dc22d8411028605240a2836112ea23ec11a82e3063510460ea8a3b00b108d642789ab109503e62c682e510a5016647d88f511da03e411a88ff00b2050c47e814502920d2c22f813d11e20724252880d11be1fe4346883514060b044de81e90b5a104453745ad8392097422d88ef151e0a041294411882215ea230caa914be214a22fc05908b623b407c88f5046a23f4205840519f233ac47d8c0b17022bcc4e8830d15ee29ac07a8a4f15ea2d3c0a28149069612945378a8111da23bc4c482f116961abc5c68aad0cae050c201884b0e921d1c09e88f111fe326c5828d330a761e443cb899d0f3e23d4684880d11be29dc5ab8b4111b21d6c5c48761073219a4609866f0c5630bc57887a10f5a016c57c8cdb0a090366102822880b7260c2d6405984ba094201ec8f508b60b844ab80310e6e0c0c01e805901b2016c230845e846b116c0e488fd094a0d6c55d88ef12ca050c0a4813d12ea23c447d850710d6212c34687470402121441a88c10d2a280c14083d90582026426f8a470096081453c420186b60724252825d08b6102c206881b066221bc04c84df00f612241e8838b0452021429382350402157c2de89e892cb0974128433186b6206c16088ab0d2a0f6402542b5934220d207cc8fd1a1223dc1ec8ceb12ca34cc4c380f911ee))) (q (ReplayFast.packedGroup 6 0x1da452040db96822d2435f80da8ee7320464941c19632070458d433199fa0cc23b0cb410a562b0429d475f926208a404f84da8d171a2c342475d99f227b467d474f9632195458d473788321f722b7c3d90a3d03ee2b780fb142904ae09588ee8e57041408589fe83071bac0c1471b83aa28ea267c10b0cfa133a207c79d081d1c364ce840e8deb1e743cf44e3933a1e7a1fec4e307f90fbe27183ee8d9b2bc43d646cb95e231b235ecaf118d50e061c08af6861b0c3457b46a5971e2ab233ccb2515e9129e25388fc8cd30b54559427786b609da22fc45f11fd13c627888fe832b065447646498ef21fd2068c10301a118e656388f48c03078450345ef95d223da2e9caa711e10e6e07d863887270e6c252834307b2024c15c83928a4f09ec2934441839221d2086c441021917363338b0c8b7b1c6c47d45ad8c02174a2cecaa914e510c637a88ee85cf10c41734135826a2982014c149005111c62388668812b01dc04a431b952e2a5418d80fe8ab30d3c1df88ca8aaf0974501871680930b84024413b8276203a2aac7e30e55150e09e8a92827f04fc09d829c8a4b273c3344049827e012228dc22500ca08b2289cb7515ad0e961d28ab88a130d3c1aa45058fc2242a1ccc5ef073113960f0827d04b10f8e12e83e289af0efc23688ca8947072455d448191de15fc4c7858088eb150435f44718eba14ec3b0446f87ce1a5222fca770f4d115e4048474862b0c5457a4439949e2bd2214cc4115f1104616a892c881b0d6c3b243a586422dd2158c2b10749102e1a1840587760eca1f4c9a10b6d012e2a1804a8797027c288433b9342135206cc8f10e0e036219cc8ef0e0e1442199c4fb0b4101662a0805916350cc6165862d09c61c341fe851b06550c96141825886431aec5ab405995e601620cec19d0cd10c6e00285be862705f408a85588623280c127430b94d623b457988ef15022624178423f87ba0eca11ecb6b16da1b1411f823d0d79099e1ee83b0835f06bc13342f7883233c2151c3d905aa10a213bc56b158a1a52120cc350ee630da100c76f067219a4162819d8f8a1d820cccc0b11ea23dc61083350681057e61a8c370eee272a07bc8f1160e245c43b40f395f225bc4ee40f1985224da075c27d0969001e120800681b714ec5ba40d98bd22a3a06ac8ff09362bf202dc1d5049d01662a082f10e9e2c6201ec80309ae1874190402d91fa23d4016805911b623fc24d835b064a102c206840107fe00f4016805911fa016c47a403d839e13d4278848b007a112c22b80d9121202341e982e1124100f624d81cf081a036c205849b06b629bc0e7814911ea0b8407585b701ee0354029803c81d7097434a82590402135206dc81b013208a410281de81b309dc20b40a58a2223da02dc45b00b6052409e80a480b7236c47f835b09361a541e980f103aa11fc24584f10d9a1b8412e899b08b6096406c869507b223dc1ee88ef07ce116c17085b715921354029819911da11c42e6867900b50366052844b04e62422052c8db11fe126c1ad83250802266c052405b80aa289202cc02d181623d447e8c7315e627441868af70f22116c6848b8100b203cc0a18149028a04f44788b0500b603cc09e81450292050c02c88f511fa116c06380d906960cbc24d80a5064a0bdc34a40d980b203cc0a280c702920d2c47a832f027a050c22d88ff05ee1a5202dcb570a7607243cc899d0f3e036446b88d319360cbc1a580c711de2a044c4815f15ea2d3c4dd8b8d155a195c02d88ef028a031c0a4834b0392129409e88f1028609745c088f508b604340758c0b15e627441868af711de04f458288f11502057c57a8b4f13762e345568657029205141a58c9b16ae1e4429d8799133a1e7c0e484a5028631cc22d8d09081a101440d819d19f233ac66d848901320c4c40881df067e036c14086ff045223dc60f87a516323174103850715b230b4291851911b207b422e8c430f5e2e2457887cb073231ac3e88c1318fe30a432440eb890a230434a828107b223dc2838ad90a22143404f81290452080c10285bd03be154c50189a10545016e699805b11ea0c0c40889a080b729ac1788ab917120e64609862b185e2bc43d087ad00b6302c5c08b5715e62744186853b15ee2d3c4dd8b8d155a195c5408a6b05e22ae45c48399160a23c46848cdb0621016e460869505020f6447b8c1f0a0e2b642888c2903da117404f805b0f5e2be46368c7f19262014232831b0dfe3174633830a81b3072425288ff06c20d8c23f840d1036026406c80ea861731ec185431b829205141a582b514050c2e4e683ca85ef0f6417b40c791ea23b401b83c3018e0c0a17bc8f111de23dc28383e70e0e0c2c0b7c5110a7a1832052c8f1065e23bc383834b014a206c34a83e711e60f640b788f70fca141c12185cb11da1b2c01b881c85b32e3455640f384ba094202cc8f5066223d466d844115522e0460588fd15e627441868af70f22116c684805911fe34cc64d80f300b223fc47a8aa908b60b640a18149028a04f4273834b05c62b24476830b11ee0f6434a40f396ae14ec0e48abb0f321f344ce8a4f0f3e2bd45a789bb171a2ab432b831b028605840a48145027a139c58c834b11e22c1417186411592150455c8b890732230426a80f304e20ee417b8415186a33ac284433191de0cc40a48145065d) (q (ReplayFast.packedGroup 6 0x1dfc1af878111921ffc4ae88ed05be040c15f856909de161c1e283b507b20a3447b47ff936a1ffc5338a21025212940e48229130e027c34a80a587b20292493c95d11da0b7c3bf835f0f0229dc33982bf0ad213bc2c383c5076a0f6414688f68d8b0d7c3b288f48c130d7c304898f11e9182647e88ed11b6178433886e7115214dc23c87810efe18241af86c50dce19c42b589991522225c14088f103922b4a362c8ef0eca23d20d4c6c500062af415041a791e2069c49381a892c707544b149998cf6283a413c14911d51f5e3fc89988a9722cc35c87d7104e0b3218bc54b00060c5a077c3dd0815038e05380e301de242208dc0a302360a8238cc8ff0efe1c624ccc8a90de1053e16f814e818b0b7c062498f85be2b22143c8fb0bc2217414340858e82234404280b8930f0a04383822c92ef25dc15044f994060e9a175c4f905d5260e39b89b2844f089c112476f926e1ddc3b78c3492f714841ce8c8e92f322fc2a346498e8e192223ec8ff08fa11fa2a3c77b0ff2151a4b5c079054116de02985b68533097414c40d591fe0fdc06a494d8216041c08a8a6711f524762b58ac507652336010801903921722458c1c904be25b2345c34b10cd199e526850185520bfa072c0530a0e2334072442f812214021c0c38116320c344e88af3129a2c6a190c6670d15036e19080da856b0d2c15a43f185ea10ba1d2c3f10749126624c88f881f7041407d407b839a01ea2a0c6710a810cde19b88fa855b0ab447b48978ad6225a05dc0bb11d91f763ee88ec8fc71f8c47f47fb8ff623fa210c42111fd1e7e3cf88fe8f5b1bf43d64461887a1182378c8ff0e4e26a42d245558de2155204ac1cd01290c5e18b8c8685f70bec21c425583c20952457ca0b11ed020604083729147007400c89d88e6f008c00f89d8871312941c447358c0e17ea381c037101d0e5e478813d12d50ca6476813b103a0a7218fc8f9054e0e5c1bc408b8b2a22a457089e080f7026403d4027815a009c04540478652011c18f466191de026c52946398ff228c21b8c59506e10a9615288f886ef228c1bb45e3915e22c448545d5923a23fa051c1a70086028a2c9c09f09b9150646d89c089d3178c2ea84e8863733f46998b02831f23bc26e853f031d032e38180ca862f322448a8316836f29b44768a8111de15044bd8b19163619840db831a8ae723bc2bf82bd0a7e167a280c25d0c722952268c8ef0a0215cc2c942a5854a0dc2174c2e915d50ea647c8491075213420cfc74915dd010e0d38043033d17762ee88fe8e5300dc47a45dd914a26b44cc44c391521ca219bc5e111521cd2144cd330e6d092646d89b6843f0924144873c8437177426187328167020410d40918392097410f408991de0f741ad827d14de022404d833701660244150421984be12340ea821892eb1b0c62f496f9922148217cc8f7124a0a8423482af05f101ae040806b043521561348218812f025c39c407980f2018c1c6437391f227dc1b9406b91f201fc4fb806a8c9f1e2c4788b07161e21522a8cb4913762d942a8406b80fe01ac1b941b78c9e06dc478434980a6141c1a449658696275a217c055085d256647689e711ea059c1e189da92af0b5447a4409819a297c54e43a581ea1e2c587830f169610241d280da927f10f447a484d90ba213249dc811028e0bba498c1b100660c4a43ac29712910c8629583208a4b2d5c29247c18fda14fc3e043c987922562353c6a710e924be12f81c912f9036e07a878b161e0c3c320854101b62d04295853b15ad1db621e8954808b006400d801d00891a1e343876d19fd053e0a7843d086d1c6647f88a70e31120e0928482912f1c0444b47198ffe1692254c8ff0b4a1c640eb84a8923b13842d248e791da09a43ee48d98132213a156c32d0559218629187ae8aab21842aa48d5813e1ce2156c2ad0651126648c849912fd02d62a980b50541232e3758a42914b23fc33d8a34818b055421b40af818a02ba20fc423083e2422057c0af0ba121de51388fe90eb0b3448541d983b2048242ac917061d20964128cf883b7076c03940b580fa02d2427c49d024a089241fc49d137d0bee358830f05f619e2370c35f12591a965ba86a48d1722cc2ed868b14390ad615a829c8a671adc29946df8dbe1b8442540bb806e0f0c05d47838f021dfc17a888b110e212a3b0cc430d991aee56086bb0ec118a63148782906b0f0c4fe473184ba016a2b2c7310bdd03c647b8c21066a03c21fec5b90ac901664778a8100b10cae1fe832a81130d6c0444399839e2802190cad706420e62044c3dd0111118e647846290130754192465384f60f8a309c871185913a630988e68397298c5404147828e072a044c49f011110860ea84e887df0fbc2104201981623d449b8429186a30dc100876289d30d1c274415d82ba0af2328c6510ca6242a199c8ef11e2057419947fb914a25e43f1447d92f211f2324c7fb0c910c96130813d0649201e16e86408feb310c35e436787760eb21b2c36506ce0c423cfc35b0f3d1f8e1a784e88f2333846778d030cc60b2c1f7879108411f7601b83c301711f3624680830439105e13884168f5b1994548479f893611ea3bbc93708521ddc3b186c51581152647785070e0e1522229c13d08a51e766708cef1a06198c16583fd06561e46385862d19fe1db666d876c8ef3) (ReplayFast.packedGroup 6 0x259c478813d0ca5102647a835f11ee0f6434a43cd889a1114046425584aa043424383e304fe0232146c88b110e1e043bf8409136a0afc295859903c20a341e688ed102623c22ccc8ef081a23d2295c8f706be1662204c35f0d2e222c443860111ea2234443840d11de14ac2a1840911d918063058a510c011a5e2cc88f68cbb09843ee46018bfe217447d452b91ea257454588fa879b0f3434888f512ba10344ad88ec892f125c4a545258a5614922ccc3d90d2a23d22cbc35b12510a96570808b054a0a72292c6bb0a4912e62cc85970971128647c8343063d0e7e250839e88ff2c6458d88a301a6197448b88f081e703c4079893686ab23fc1ad847e8027004c006846d06a912161fb8484885324dc2148ad10ec50a9655182a48b8f075c14086970b8d163e12e858e89cb23b403b88e6877b19fc30e42cf84d223fc30086dd0dae180c27288f10292051443684ad0bf208d447d426b892609ac1de82ce8f270b7c21b44ed87ce0eca175c4ed05d50d1e0ea83468ac3020c2b04447888e265c50c477791e223f422880b68edf0b542b740e991de0f7407444c18bd2130220dcc870faa32221a3c34708350e0e61088f70d721e941c186568e670b5447a469b840a17d204ac0951341159602a85648d17240c03945a98a0e16a22abc2fb05ba2a0434d88f50aae0034009868a8e4f0f741ac83aa8d3723d417d80f514d60f0c16d869b05f60b741ee8a808d370d641d945e78ff217fa076c0ed147d167e4788b050e261a6a0fec55105b107e60fe85e6823323c409e811883e307e40f8863e847716c43f4859e845b072411d822c8623097418846c593860a6a0ddc26f0376248a355c7c90f8112f63f888f0810312cc04082a0807700ec3ad40658126019411543638dca1bb44854017802e004447f83ff06c510b61718aa9085a166a05bc8f111fa1aac25e80b70085076620081d88d731e843d18ad11859142e28588ee8d3b0f9c1ad869c8d6f03d432046b591ee23c42838707111e18322d4c7ed0b511ace54385348d3b0bbc1d5469b961e0c3a298c9a107860eb2274c6970d361432083c103020e042c34084e8843b020c10e87cd15550a4e37d8292810b14c41e2808482e720640b981bd15b117d644a85f48d1f09c413f89088c6318f434e863e80ff19bc03f438d96c62de2182c8231052242a03fc3050eed0196032807f0719120e4368482855b0f641564625968214ec25544fd821e045c27e45e58cf61c9a2efc49f0af5134e42e84d28837126c20d41ef83de23fa0d3c34306b60d7c47c88ff11b6237a08cc119035a069a2a7c8f906860eec18f43eb809a23fa17fc3eb0a9d046e3948aa905fe23d2021c125008620fc4278065023517462de89950e662aa440c41e791f61ff40f387428b47236c47f42ff92d20bfa2c3c2db11e91616011801f0226205c2e145779552217442f4291865a0a4217fcaa90e520bfa28ec5e10c6113be45c88ee89b30a9c18344c78fae23fa1c8c3d9072112c630788ca86e723e42598372890728a447844118f0e2282204c89711e10576544815c876b0a8440b803313f504061348577020227ea190c90711f90c165688936852f30a413cc9370ede30da0d4c27903510a461538304841b0f0c06141ef893614720aac8ef0a0e179209cc8f506be055446481390efe1e041e687f910ba21440f78ac908220b8416d88f710da23c4481899283df05543bf87810ff204e43cd83cd10ba214447a81ef05aa247c47b886d11e209744d141ef8efe05543c087f902721e6c1af88ed11ea1d9447785e10a6e221445486ef08f2211c1e6885d10a208341d683ab0be626441e483bb07b213042c288f7025207bc279886d11e20c8439288cf0d8908363bf81550f021fe409c879b06be23b447a876511de22142f0884711ae0f3442e88510c4a22a420483c50f261f841da881f07ce0f64148829711ee1acc4858aa110da08342d188f111fa072404f822288131dfc0aa87810ff204e43cd835f11da23d43b288ef110a1784423853711ae0f3442e88510c4a22a42c384b109de299c0f7857f0e4a207c14888748643207c2f5828f09b1088e13d848282731dfc3c08155079a21743fc835f05c604e44428a770bfe04dc09988f711ea0f643ff413985c60d7c4c382e30efe1e041e6835f0bc222a447686ef0a6e11e447a876511de131c204835f11da14dc37788f50eca23bc2f0884711ae234c42e87f911521adc35a86b91042178447688470d6a1adc1af85370dde23d43b288ef05c61dfc3c083cd10ba1fe445483ad0756088c4c883c90ba20eec1f383210b0a1a3c09c82bd0e4a207c14785de9043065415e8725103e20843598949124d131e0e484c706be0b8c1e844c7898e04cc1d58a67025220f4140827b11e223f405284a513e9261e56488f4924f1f84258440985c61dfc3c08155079a21743fc835f0bfe23dc1ec83b3081217461e4877f0f020f343fc85e10a5e299c111813311ea0f0c2c3440985c60d7c3bd815510ba1dfc3c083cd0ff217fc429845b025223dc1ec885d0ff222a447e84a505721744023840912be0cda464c15511b61fe435488f707b22b94171835f07551ffe1d983c30792161a362c27b039220f2304c9031475055630486c511e2055428b827a8d8b178447a895d11da1bbc29b88a90d8a23bc493847911fa))))) (q (q (q (ReplayFast.packedGroup 6 0x150c5828181074605240a2834b04cd0256478854280b3038c043804309c61bd45c088ff00b210e416e840d1501016605b8af313a20c3409181bd0c062c143208059074605240a2809480b3186443688ef00b212f453686a106720d6c34a40f796822d342a88556819f033c27186f501ee26ec5c08af313a20c345a7831508720b7407a8a83150229b4380854103060b3c5c040f796822d340db40b795e6274418688f1062a20240918a8105ba03da021c08715e62744186800b016e1e5c18a8439169a0b745a08a81037a010c0a4814503cd06f616e8a830e0e03d45368a810cca060e1d1861b0292051454888db012a23fa043c087061a1e2c16e8a8107022c14192891f043d021e071800b0306038c0de895d010d06f606784e30dea2e040db8b4f037a072a0c1cb4d0f2e138c37a8b810aa206dc12a88ff040a060c54182dd0f16167c2a141f58e9207d212ac205039609540db818315060b743c584530b3d095654082dd0f16167c3014247890623c210fc3c309a9081653680f50f16167c301844111fe071447d420385ba1e2a0e5c8ff0392097c0e582dd15021c5c0a48145012906f60de81c511f505de16e80f515061eb45364123969e0812043c1c91682048c2718b810cca1b9c12f80e30c1e021c09184e31702038c101840d11fd021e47786fd0786021c0e288fa810f05dc478848311fa1a4c3fd88fb11f217844598037010e1a120bbc25f11fe29140bb8153095e20444d0420596961aba101c8fb038b236c3fc86a882472d0407180b7040607240e2866511b608140de812314da03d40e4878b1026167a102c64f05ba03d45418a6d0dfa12c20e2c8ff038a072a101c92f0392097c54082dd0f16167c13d813d04ad07d6281839a83cf20441ee834b078626841d941c5838a0b720e5c78b1026167a0e2c40d1501025625784ad0129048e46d86e70cca0a4c30781230ada130434841bd8882167c3c581cb05b906de5ab853b071906064778a8113820b7453682fb0c822d2c0db805882ef054452240e391ee0b541e184d4819f2d5c005853b0f3102de0058b4f0f2d010e13e87508073000c0bd4011802223bc20688f480230a34445888d110e1e043bf835f0022079c17a8043136a15c402a83f10a0602dc14086e3049600e414083f10ae20bd434881c5037a23b201cc8f1050600e414081c5037a23b201cc5ff0f06116c01c857911ea11bc1f64039955209b447e849b11da00e40bb809d0362060447d895911ea07d415040b783ce010c008877f0f0215c417a888b111a221c05b82470d22052c136825903c102de02189b5057e00443bf87810ae20bd447e888711e202dc23b80e3019d02de478813d0086079c008877f0f0201542b882f5110e075407180b70eee116c3c141f5878602c605880af05f90716281857911ea0b7c206875907d906f64ae88f481c704f44cc826d04b1033e23b88d91035010e008877f0f02079c446888704aa010c23b80cf008623f41af88fb00221dfc3c082f51116221c0f383f711ea219c12a888d05021b8c3b7869507ce038c283886d03ea21cc28585f9153e17c447683c90afe15d4392821f0bd5038e478827a819f23f41ff80cf0e02091c283886d04da096409e8a03148e036442440cf91e204f414c404380221dfc3c082f503ce222c4438043155224fc2ff404384aa00443bf878105ea079c47e849b008623c4380850710da120c06c812903c2038c443888d11160a34008877f0f020bd41618255008623c4380824703ce2b6443680d9090604a40de81e111fa165c136835f019e126c13f824b04e207140f088fd093602640ef8205045107160e280110efe1e0417a825511e2079c43680d90e02120c09481e10bbe141c161835f0bf21e0c34e8ada838b23b4245848711ea1a54346808d07ce185c101875e837b078447e859704da126c20983210596092c179826d061607140de886f05410c2e0bb803111e90bce14e809903be081411442cb83c2122441740e3844a1cb41f3835f0d2a23d2021c13d00221dfc3c082f5110e23f416583db07a60954446804308960bcc14086fd0b2e07843648ad301c61572021c8fd0936049413d82f308261bf438081e100850bce13d86e3027a09b40f0825885970d7c34a88f484ab00442b588ed05860d7c47a84e50a61079e1af88f7019f0f644ab83aa8023004409e8408802329444788255051a220c44588870ef6269c3c0877f06be113447e88f105ca2bcc4e8830d00160b8c4558a8105ba10e45a787971a1223c45c088f518162b24271830b16961abc16c86570d7213243a2886d0bfe03645ab81e1157214d4609862b0d9a0044478886d01b207845ab8507159223b44c48a6b11562a0424d8b051702326c639809900261a5426a856f1182033c62e83db0782307c14082710a4e1af461481ed18fe1f0c2228c6718f623ec20a8ceb10b61174649880508ca1f446478521083233c4680866305960fbc385862d19fa33bc66d8cde8023079c008831083cf23c443681e105c6126c161881b053a0ad415b82a90756135446083d307b60f041408271151e04a40f3841f05e51326171856f11ed11364b388f70e6615ba222c937085226cc39b847088130974264425586be102447e81e1093e12141fb814b11ea0b7c21e8793088a0952204c88b110e1e043bf840900aa) (q (ReplayFast.packedGroup 6 0x23e447f849b08410d361a688fb11f223dc478868711b6167c47a82e3077613522d4c56b0e0216a223dc34308f51a1e47c88f508d70d0c235462b91c6201423287670ed631ec4e684768b5314fc2d585a88b8b26241f9451799d61f6c6778d030b8a0cac34385c088ef338430b8ceb0d3a1e7223ac8bd0e89087e66d862c83431f140d0821e8893338430b8418862f273466d8cdf0c2e1a7418b862a86a30fcc48084768403307c614820111ed006e00d801f02f509d613a8368869b23d447c834d123e0b6c03d434d91f20eec26a407b80f60c42187c09f0671004e1dd8013075a0d34188423b889211d40d0823a81bb2174303885281af037448f82db11820c4437f835101ae1a5206ec3bb075e004c1d6834d0622240c50181d1061e037428b404b91de23c447b886d00960ce2358cc0b07e51aa647888f715ba23ba34ecceb0fb5106667584188d2f0d0c2cb431d84ba0c7231bc9cd12de245431b87668c9f0e7433243f183fa0fc212cc2591375186e677832b1a06186a18dc60106351906639839d0c9d0f7e1548930873f0f7c1cf46118c26109a305c6110c1626d2265c7b3126e1f2c320419f91ee132c3d8819e8c831f4463385cf0ee61902349c42d05f9002645d80088c9f1ebc32746418656201432046858b820caa2ddc7b3139a1f2c66f87db19de340c2dd44198fb61e42198c87b1a02198c3d989cd0f96337c20c8cef066110ee48a87ea83df07bc21d846f9a12198a1a2c825083e0d1448586f7020d10ee237843a8cf30aec3f2465d94220a4a213ca1108050c5e67588fd1a02340c67c8cfb123233bc21383168c9f1f2c32e43f58f661dcc1fa864e8ccb1ecc3b9862c8b7716ec332443b88760fba338cc7b02be189a0a6c9170299199633283ee8c57173c315464190f61902332c66308751976471864e8caf302c13346518bd631ec3e585e70c9f1f4440285cf10f60cac320cd010c3518e6471862d8f9620143e8887b0b9e3404315c3ef0c37198c2e0441988321f4a30bc41919e518064fc87d28bf7320464a45eb98fe1ef22f3cc7f1929177e3ca87988017002c3cb45cf9a661f9a2e2cd330f11170669986d08b7734d43f3446f9a6a1e2221dcd350da102de05b88f0854b165445382a487d3129c56f430f801a0fa2135c46f11dd08ee102823a824710ec1354105820a048a07dc74901f5081607a8204829b053418744258a461eca0d4c425105a257c0d4440585aa101226cc8f5077613622abc74904690bb61768726874b15d447c4345904a107c1a2855685170a2c1d243bd98e60ef222ec3d905aa2a621dec7f3052631fa167cc730f7a1ebc63f839d18ba12ba149c293077a0b3a20dc5c1083611722dbca970b8a2a522dac825083e242a2cfc61910da08d22ccc3c3047d1176328845c8b2f0f741d84579983e11dc47b457586b60d7c406456d86b60d7c3e7431395c60c4a079cc15185203ca011c0230042102a0afc10f022e057a097c12d025e057a2aec0190036102a290cc0b095d132647f867109910b9e17385208ab7236c2f3455799f233ec412897f105616d22a5c54b0d8d14e622883f70a6b0504209452b87d2206a03fcac100fd11d623a844889c72b0403f8c6689bf10a463344c991b6131a225cb570895130616a856e896324dc16741a9936606a2257cc1305b912261d184ae889720ec22544838cde10a216ec28305b90d9e1a1836688f70b7c1dd881488ef087c5608c0b11ea0d044c183f288df1c0428543b5960a23c4178866d076911362dd8011113506a60d486da833b2d5c29d819c862f0c5c66f444b96be112629d89d2811303cc47a40538d8631cc63d405180a60142032c1e111de022413e83dd00c9111e1e483bb0ab50a4614888f4839b073426f44458cba23b2117c86311fd023e047822e816f23bc28380b70a151106477856b0b0110e60a0843d10bd107e67c882b19f5104e21e879285cf31cc173415f82be23d419a88f68817173c47a44038ec20ef416543f181ea167c57940b3846e02ca178cb0505e10b763fa82dd077b2b44614424d85021c0412643b59076068410243a581361c144a8898481eb03d41878679129e1ada1d1c81113410e6e3e28512871b23bc05c80c30ad616cc083438188f623ec20185fa862f148418b8c8e864b23bc54089890cd90c861ec82d508150c3609e8652855b23dc16a82ac80a30144286430b84aa26ea17dc6b70f890bce5ab853b16be1a92178c203161e19e42cf8af3100d01663ca8058810f002c12a87971376021a0a6c20302990b7662286bc859f311436542cb988a1b32149cc430d950a3643886b8850721c461742678cae1ae212cc381169d095e1868b4c84ab0c345a7400b861a002a11dc2f10d7d087e178875a840b0bc45a540f581ea1ac20fec0f50f15020604088f883cf04f41da41cb92ee23da0dec56f11fd060e17085b68207040c4a640db874a036a0c0c23b11dd05de22388f0809b013447f415d889223d2091c1090e3102961ee80a481f7040c07d4095812a23fa083c53911dd03de44e88fe81c71e041de40cf9002041a05bc1a502b9025646d863880b31e5c02c408785b21c3202cc1fd0e19010e071808715e6274418680cf010e2bcc4e8830d00861bd407b80870086138c37a8b8100b202541e188db0cca2bcc4e8830d0c3205dc21c8b4f0d5e) (ReplayFast.packedGroup 6 0x1fe422684a711fa2c1460f8b571512079429d8b4114d60fc45a48b5f13122a0401d851303fa095c2a882f30c26002c2078657084e302c3468ceb08c2039408f823519b61b94376855b10b2024c4778cfb12fe056c0d240939a1207246098c29193631cc16781a10f9600443e885cf065617043318d0110f6201447183bd0a4224dc62e8091012506865798c1f182630a447688ef0ad623dc2d281a10496089c3ac872c834329244d9893703422a7c62e41a198e6079447688ef13122a0429d8b57183e23dc5a08a6b0a42238c4028c6718f60bbc198847f0955061645a8948823f229c46d87f9089a129c579826d11da07246098c2911de2624540853b029629244d989370cba1ecc64d8b4114d615d42358c5d18ce1dcc402846501d2336c08e86f118e5047663d89cd05ee337c67785171a061dac18d876708fe12ac1a040e987ee04342428437090e0f32072c1c9082d033e03c88db11e2186447b834d11f61fe408f80790d9e23c403c8701050223dc47d88ed069a236c3fc88a7089a129c47e8a6301ca03a445388db0ff2113430c855b10b2216c37984c50fc2004443682350e8e23d434687bf023a14a434880cf06ce0c9a074c1cf07ba15d404d80e8823f047c341868114c61a4208fc8f111b618643fc88a710da113425381c901ad04764e480ef019e0c9a074c6610421039622684a70e020a0437885a506be0f7404d844f0b220474330896b01d1035e47883dd013615ec09480e50a1901e647a88f104ba01e430f825080f323c447680d711ee128c2a48c7314d607f45a0825707e22e0402c855105b2195c0098c5d0a462d2454088ef13122c14336823b0a4217ac21d8707069a01e446988d711f6342456c841b11c623dc4778ceb11e2141c4368707048e036464d88d311ae1a8c27486a1067213743f4811f00221dfc2f98345043d047e45388e506b61a5206bc8f5002631744788b41160a29ac47680d70b6e01e421d834d09462a043368b810a762d5c1f88b4916be274c486819d182a08046338117183e07f412b855105b2184c64d88d311ae342408f861f0c0e210c30a83e315e60a042bc82750ed20ef42a3411f802631744788b41160a29ac47680d70b6e01e421d88f7069a128c540866d170214ec5ab83f116922d7c4e9890d033a30541008c6702be07f412b855105b2148464d88d311ae342402c86570a46307c60583410ed217ec402811f11e20724436864b0a4e230208fcaf30c5e061408f896f19c21b0c30b87b308ca106206bc8f511e2097406b861f04a1035e0098c5d11e22d045828a6b11da01e421d88f7069a128c4778989150219b45c0853b16ae0fc45a48b5f13a606845608c150402319c28381fd04ae154416c85210392326c46988d711f621b468488a700b2195c2918c1f181623f406b88f70ff223c46058c5d18ce128c47785070a42072464d886d1a12229c60f873503ea0b8c3a382c70d861dec2ec87ed0f661dcc402846506a21dec47788a7111211242d6829f0be61042224c265064d0d4618b8769068230dc011855d08ed0b1e6338c1511e2128c47785070c26072463983bd18f60bbc32385271181035e57983510ed217ec402811f0d861dec2ec87ed0f662734232852d058e24040f686f901ae061422445478a762d5c5a08c0b06a2047a296c8ef057a14fc50b84dc823f2d041f88b4916ae2d7c29d89d303fa095c02c855105b2195c2918b0511e231cc08f4477831e0a042e444118a5a1042177c4a5039207944e68477068230dc011855d13661d342a985c9023a08a41408592823f047c3b38b1b12de106c23b411f900a2d043588c730ece25bc23b82ef190e32243ef811e88ef20146398abf05dd10ee0a5825d04a10bbe6708617059e119420c411f98e6307c47b876b087618a203cc8fb069a23dc478847705de1fe403c89790cfe19f44de811e80f323b447888f7069a0bbc47d886d0ff211dc2a388fb11e20bbc47b834d114e1fe423b88ed10da037412e88f5081a1f3c34388fd0efe1e04172869108c20b0c2f4867d0206251c03c454791de1a1c07180d9137a1022177c8fb0ff20d3447d847714c6229c2b688ed02960c74528811f03a6074408282ef00960eaa02bc7f900aa217402b4477869a23ec453801311ee23c447686b910da1fe435d828104fa23bc28384770ef6176432487ed09ba15141728a47031e1a4439e81e90f72151a23bc6b9069a23b447b86bb04fa23bc64d801318ba29ac0fe8b4104ae0fc42a88b8105b214ec5a48b5716be274c29088f1160a23ec43687f901ba2bcc35b8c0b18260804633898915020d4447a8d0900b2195c2918c1f18e60b3c3b4876712de17ec40284650c5611dc6438c89122a0e843ef87eb13b2061235dc1c911811ae60e4831c8d5b1fe406e4573800615ca166c6ad139901e6477827d039212941ee8a05059a026c1a580790b22154c118811d0d8105be1f3816e860b1a3c2e442cd91de09f4330419799be185c34e85cf07de26042e0409391e2141c011855d1366102c2a981ed012626c206bc8a7186a30dc12089b3032e1dd4262830503ee1f1c16640138026035c47a43519816307c47b8b0506a223c2343c7f911e221b406c80e311be01543bf8966802723dc47888ed04ba23d40e48251002623040a48145050211b44d0869507961bfa1a6c8fd069a))) (q (ReplayFast.packedGroup 6 0x15dc150816e85cf23dc283870111da15ac47a82e708d623d2173c5410c3221b41dd88fb044608d439682e3068613b2111c0030392088a164c8ed11de19ec4e0423d91f20c8447a41f396ae2d7c22589d303e6228c486823c8477072418e41f3968223b44778989150229ac11d401383e623e4009832111e907ce47c88f5027a07cc16d82e1149507ce1a188f507760eb2091c64b09e61472062c8f10a85020647a843d087211442c288f902460b7c1dd8343018a153c1db8953054202041ed83a914ba163c2e1803103e601d451942c798e60ef463380fb048a31ec48c893883431d2c252812504f606843624225983e18420a9c8f906860dca024c049065d05464998151065e054c499421184f623f409284a50a6e22a437785e103ea0724108822508f2026453b80010d8908be47f87f9027208ba158c9490fd20b2213ac8f1160e09d20cbc80508ca336c0cb428991de1c1c29e8511075503ee63980fa84ef31cc1ce88e284eb245c17d424f8bd214ba118c8ff04621c72122c80508ca336c66f86170d3a173c675861a846326b42d3412f87b22a12011c7f5095e008c09782c5089508065ab8a6b1502081410042298fea132a113c9cd12ea07ea10fc30d1609084613d8ad2825b043c096852c84032d7c35941fb8ed225ea0f7c39d0ee507361ce87b2834b0064010886f1282096a0d0c1df013207ec118419591da15ac3758194831b1d244b3418b894a21ba0c2c46d080905f612e813d02f905be25281c904f6049411b893c82bb0d04173415b98f61574313412782ba0724217411f84ae002a02cc52100b21fd208ec61f0c3203aa07dc2930c821e3432840e983aa1fea072c3d5075d035e067876880f329ac03c88ec819f29ac47688ef15021712047c27d0392007c0108239128a023a044ca6b064a23b2032c61f109501665a080230aba04bc12282c5073500e61c386388007307c53581fd1682095c1f8855100722e0416c8b4911e223b403288f7019e15245ab8b5f0a76274c30980590cae109c1a686c3150223bc4c4803b1582000c64d88f7183e184c60a8c29011219743d9854911fe075447e849d0ff6317466d8c670f961dcc4028ceb10f60fac1ad83550d3a13c40f7848b1a0223d434a8cf90bda0f4c1c284070d1e089a067c039000623fc0ea825d049e05140a4836110ce23d2032c00311fe0d6c47888f710da019401c81d511da033c20688f4819f23bc283870701b223f400b87311406187c160805511ea05bc34a4065800600e447888f711fe127c1ad80650a0e0754436835511fa005c398861f1406230404c81cd05021a6a01cc8f5000623f447688f700720d3447f849d039e23ec3f188f10c3221b447f849d04ee0d6c067889111de141c38087ed1512120426d87b50bb1033e47f835b10cd024e011812f058900e601c800301aa23f203cc8ef1502262401d4039800623fc47b88f110da18641ad8c9b1a1223b447e886711de1c041238a89025200e4478861911de23fc380824706b61a8419c8694807329ac54088ed11de262400188ff19b6126c0fe8b4104ae0fc42a8800b18161bd4639834d183e2d245ab82f30a76073c27a84f716be00ec32b8ab709e221bc2458c5d0a26148c6098521059e1f2c01c8c1f1816304c6148937067a0cfc011855d060900e663383bd18f62014675887b0d3a16ec0f781e50072340202bc6c3139a0a2201ecc73077a17ac316400380f20d3447b88f111da21b430c88db00ae045c09384ff01f6000c37d867b0a1a18f42f4865b136a00f403c8003012623ea01ec8ef088215ac23a8999007a1fa419983630d3e033a001c0030ff223ea001c8ed11ee01e402b80fb11e213fc001810f0c3221b41a688fb114e035c0eb86830d02138402a89b50c921c8c39588fd05760394477856b0e020ccc074837e81af0d3447d88a700ae000c093811700f2236c478861911ee21b4476844d094e04741a688fb114e01e446d844d094e23c447b861910da035c03c86c911ee23c403c88fb00ae0d3445388db089a129c30c84ff10da113c094863f031a062c369849481af072406b411d91de10d42b58701097a13f419981290aea0f9c04f81c9107208a2074c2ff06f90396252809b07ba24941c4897105622342067c89f0899015e03c88db11e2186447b886d069a23b402b867b11f6229c3fc844d116e22f404988ef0a0e15ac25e80e301b226dc34f80550dca060436388568127069c3b288f480af23ec03c88db11e218643fc88f710da024c3418681019e23bc38088ed0ad623d402b8691087a2bcc29d8b4114d60fc45a48b5716be2624540803b0a26302c60f81fd04ae154417986130016103c32b84270e420b3c63981d7182630a41a6868d19362a240f284bd0252141c2e98b05029611ac12e8a4918ba26cc290893711c6319c402846511fa12940728cdb19d604741ad80e8812723c447d87f911da23dc1a6807911b6186447a868d1816229c60f8b4114d60fc45a481fd04ae1544179853b16ae2d7c06788ef13122a0401d85130c26002c2078657084e21b454481e5097a04a428385d30ad62c144db8897089a1bb42538ceb08c223f4072811f0ab6216404988ef0e0215ac28380cb030a13ba049c8ed11ee0d3403c88f110da186406788ef0a0e1c042e984bd025223ec47a88db112e15ac4db826d114e) (q (ReplayFast.packedGroup 6 0x31462e85d9045224642bf80ea805323dc02a802914c6025438288f0805319d447b8649053e015445a88bb0ff223b447785f30a0603cc0eb802881e723c41b48aa50bde1be436387b9030103ae3db87bf0f52145446887230be5039e3fc88ed0aaa1bbc2f0885d01ba1e3c4328137026605d2053ccdb11ea0cd45c08a6b03fa004c47f801b0ef6011c54088ed11de262401e80870ff222b4406809b18160c2c16c82670976075c33a8877117622d40518c21156e1d8464d85370d8633ac0538af3015e0804684859b182630a40628c5d045233ec40587a90e81031619088f4815f004c47f801b0ef620340eb831c814f178442e88690f1d028e47787f911da1fb43248055012a2a942f9814b10b2216c4a4824d0a15026e16a88ff11fa2c040eb88f104f6049422c813d09520e7c08c851b072e078c05180a708d206cc0b6816b015e0abc0738a3d061102563fb8966812708e417c4039905a15ca00dc8fb003609f401c88f911ea12d41868149028a000c1f08184807323fc0098039098e19cc33a87f90036024c04a801b11f223d416a80ee812b23dc08e8690812723fc00984c70cd6006c0eb88fd0e0a23c2023c8ff117e19ac1184039803623d423d88f8803723d400d88f7064223e2018c8f705aa0ae41ec8393008e072a014c13d0535006e47a88f900360c341908002803723fc47788ed0026119c47c88f5005223ec190801a805323c409e8652803721b447f84c70ff219cc02a819f0bde1eec07b401391f623f447a801b018a004c0188093012a23dc15c80290072069c1f2409591fe1fe44c5874911b61d1c27085750eca23d2049c01b07ba23d434a835d06b2280c075403987ba026c13e81dd12c9006e53581fd150223b44778989007a095406288ff006200e42a08b410aa2002c5a4809505e6103c049838316ae2d7c29d88f71842236c47a8d09002631cc675845d0a86317403c85230a26184c29085eb1936336c00d40958072024c47b83d911ea069c34a409391da23bc06288ff006200e42a087f911ea236c30c801313161d243a384e10d1a04ac2a1800281131c1c3fc886d0a0e04bc348867d0bd203640818645036a170a040cb81043e30a4049829680ff33e467d8919035100f60a683f08037302c2668c13058e006c07d403980fe051c01888ef11da004c03f88f7018a23f404a84a5170226245408ceb14d607f40798c5d061a2c141f883b50112096404381f305e60a34290822518e617ac53583f111da23bc4c48a81076a2e04582808903e609641798c9b16ae342466d853b007a2bcc040855d02be00e20a3c30d000504e60e4825d06222304128809906ba1ce4140861f040e17d2079c39d18e60314535830d07e20254582825911da23bc4c48a81076a0224179807f170207cc0fe8087051a08943d78c1f0c262d5c0188ceb160a0d0c47a83bb11fe23dc64d8c1f1702342466d80f310da1fe42f8873481e72bcc6058c13185203cc1de809304f103ce47688ef13122a0447a8a6b032e18b467c8cfb08fe24644af8471136603cc0ae4093926e024c28c407f91ea0974024403d99b6317464d8c0b18e6304c16784af050604e46438c89122a0e843ef87d9058a1d7428c807f007904e647181970c5a273467c8cfb08fe31ec416851909c5020662e88ff1936141c4368b810ff23424389860703ea03742fe89051816234c46b874718260b3c2578283010224dc337819d16821bbc2f08a7702720dbc293863f025208b204ac095028e23d412e8048828f0c34001404985aa0122097c86d0c0e133c02a85fc82570f642ba83aa812b004c01888ed018a025447f88ef01c619ac47b85cd00aa04bc46b886d0a0e1c1c12e830d028e1dfc43e89b50be60b9452382eb02561ad427381ed0d420af43f485af0a95051e47788ff0e0e229c47286a3048e187c128412f91fe1fe40828966810331cc63383bd010200f204ac8f505aa0974024c04904a1020663d8197104a0b32024c149028a04ba01cc0d3007100c60a3816f0026031447e819511f600c404d84a511ea0b7c47f8357044609f404a8080806323dc47a82df11fe0d5c0d588f505be23b413288ff06ae14dc456837b04de1cfc47d83dd11ea0b7c47f83570d2a05641ae82ed115a19ac47288bd108221b446f8095106e234c0a783fb085628cc01888ff0ff205dc4764031809200c40c181790c62195432f86590e21053e4768025029e23d20d5c8fb0006237c46d893482ef24d40bb4195828e23f447a82df05d20d7421e8029146625520bbc66b115a1bbc2f081770a6607e44234147845605bc00980c511fa23ec12e822f028e129412e814b11ea10f416f88ff0ff2229c47788ed057225541ec83f90692150c11d892104ca26e444988db0ad6186415f80310baa06ac39189e3037621740ca821a8377251c0bc8aaf0b7a20c40f8828f037508be558800283772b9c15e41398c9a23fc09c85e1115a14dc117884711ca234c46b81bb052a1412115c8ef018a23b447f8541047507fe16b876c82df2b2c47a401391ea23e400983bb0d2d02060e4822b03fe094a009c8ff0026236c11e88ef002623e406288fd11fe0b9c47688ff00260314477856b145608f447e88f911ee0b24001813d11f623d42c2816f11fa23b447f8013018a23bc2b58a2b047a0b24040800282df18641dd855b0942) (ReplayFast.packedGroup 6 0x23f447a83f708a214d203fc0e501d60fba03cc8f500f20b542b7801280f323e402888ed008a23bc071809b00f223dc02888ed008a23bc07185cd00aa150438388f500260d6c34a80a50a7a0f9c43685070a86102430f860c80f3014447b809b008a23bc00988f5000601e409e840880f3236c30c808880b7004c47a82d50add014602888f505aa06f2028c8fd01aa016c02288ef11da014400981d511fa23dc04d849b0e0e23d41ad8355002e08541888739013e144434a405b808a23bc476801311ee026c43688f50c3215ac1ad85430d2a0f9c02587470d69014647e801309361084476804511ee026c009835b11f223ec00188ef0a0e21b438388fd00b618642b5805103aa21ac04084d305c61d1c03c807f0c3a1d64020405191da011447b809b00260d6c00188fd093623bc38388f5027a07541aa879f05321a540c4819b0a22014446a80a280b704f412e805a81b7036c2928c15072901d61ae81d300e903de22a827f073d03ce681846e81e3340423740ef982a0a0a075cd090ea9039e68485ce81cb34243be40d7859617aa068c5230bd5032e3b087b2818b0b2c3d940af885231a2053c93718d1020604088fe8147100429540098fde002204dc8f10a85024e207865681230bf42168306811f23e445981868103126c1ad80d5070101fe068858d049e0a7a03cc6d901a219da028c20f04162822024c14b08250116009840d11e9006e3ae810f0931004e47f801b11b6004a018cb19163607042eb4013809223b447f801311f600c402288f90ef621dc00d880d0d021a0c45388f90f6e1ea43df88d109a227ba022c8ff002600c447c877b11f6203400d87f90d061a0430c804514c61a42022c8fd11fe004c00d88fb006223e4453877b114a186447a87f90d1a20340eb804511ee0f8458089250d9e01e413e809308d2116c1918051025213aa024c8f10a8500c647a804911ee00c4009801b11f601fc30c88ff0ff21a3404083e1013623f447b8045011e024423484d90541026e47f83d70bb9012600d804900fe186447a88ff006223ec3fc868d0026167c43687470e92118427086f10b2a23d41dd81270a86000a040c07f11f6012400d801311ea23b4040832111ed020647787010ad6186447f87f90b3e032c2ad85070fda1d1c3a4885907da13841bb86f080ff23c42a14049809200c400181411525012633488f48063006c00984c911f5006e47a80490062006c0a88002803700c4476801311fe006c4d788f511f622a455d81b903ae01fc3bd85370f4e0f743d4831880ff00c447a8abb037203bc47c4031809200c4001825d03921d2a018cb8114d607f454088ed11de262401e825501362bcc10286af05b2012460f88ff0036004c03f8a2301460804309800b081e195c11288f710da2d5c4568467193626bc46b88d30d8633ac47a88fb19b619241728c0b1826020414987b30f960c34018830d003623fc477801300fe23b402480a3135e23dc47d864908ce0b944368507115a1fb441b88450296098c39d818f05020f8a018cd09014e02bc6348773100a0c5c3b48c5d077623fc64d86c311ee19244d788d711a623bc3f68665006215a422f83430f76295c3f240af95e6307c47b88ff03922c1447785070fda23b44c48a81170229ac02b8471068230d461b815f04821dd40c7852d0df207c40fb8689098a1a9a053c8f710da141c3f682630e5e20cc3f240a3861a23c203fc04900fe000c186407f91f60c345828cdb170229ac0fe8a8111da23bc4c4803d04aa026c57982050d5e0b640248c5f002623dc0518549040214845ab88f51936002c20786570a4623e460f8ceb1816304c0408c6700fe072418e407f9a1201fc327847f0a31028e478830c80ff07bc0e68ceb00fe23f204dc09b11f501fe327819700fe07ea04dc04911fe006c009830d11da217447880030c0e025445488ef11ee141c43689af03921fb4143833703e214b204ac6ef0245012647a825d009101e600c808e80af2404096874e80730b541dc80e4806323bc28387ed19f233ec48c803911de141c3f68cf919f6107c412891901a620b42c086f90d1216d43f08771056100a647f866b0985006e014801b00060c3200dc4a3170200a45a0801b11f6004c47f877b11be14ec5ab81c9061a2c1403c8ac1063a00c45798057064223d202bc0130d8629ac0fe8b4104ae23ec47f877b11be06dc16c853b16ae2a0447688ef131200f45a48b5f13a63054141811f081e0a342018c5d05ba34246758cdb1816120c6338c9b0ee61ecc29d8b5711f62d041fa824508fe035c4e6403191ea00a4009801b11fe23ec3bd81c9063a34245c08a6b03fa2d0412b88df036e0b6429d8b57150223b44778989007a2d245af89d3061a01e45608c150506047c207828d080623c43fc86c310ba181c02b88ff005223ec3fc830d11e2181c47e885d0ac623d4048823b0bfe00c202bcc5d05ba1ecc2ff80f118ce1dcc0cc876908c6119464d8056805300a447d40478cce1d02014c01311fe006c3bd804711fa12ec40687f910ee075c33a802911fe004c00d877b101a075c55d88f5066a2e0453581fd002623fc00d877b008e2a0447688ef131200f404387f9115a203404d8c0b06160b6413384bb03ae19d443b88bb116a028c6108ab70ec2326c3618ceb19b6029c0578d0901ce2bcc1008c131852)))) (q (q (ReplayFast.packedGroup 6 0x17e4478861910da0f0c00887650d2a122447783e7058601443f28571042e1b7a027c02903c2209c4c684ad11ea0f0c1d183ac805323dc014804d11ea23fc46d854311e21864436895d046a23ea01dc21300820b92014c02911ea0f0c26a859705c20b6c1ae834b03a213e2014c8f50a8623c41e184d505c20b6c014861f0c1100a647d854311e223dc436804f11de1c1c28381ed048e23d41e188ff0076135417087f911f2013413088eb0d461a840a2802906961dfc34a83e711e6012c3f284bf0176090c2df403b868623dc02688f5006e0f0c027854311e221b41308ac90d2e1a5400882db11de0f9c47987e5048600ec30f8608807723dc47888ef0a0e1c1c43688c50c1a172c0d1803b0181014647888ef0e021aa2027c8f50786013c0dc84d4809f23dc02688ff11f61fe4130854311e2013c47b854311e2141c47a854311fa129447888f7009a23fc47d87f910da0f0c4ae898b09aa0b6c09c404f91de25f438a814b13150136171858b09a9005e2e0801701e500d64ed8708805700ac08b80348093013c1684045851e021201ec2a9037d00ee47888f70a0e21b438388c50c1a233c29e815507f900e60948246806b31cc62e88f911c6179c0ad838680573174257891b18ba23e447185e70ce20792012cc73073a1532011c77300a617ea00dca490965005e66d89128027238c3e588050011004617083ac8017031454680d6801321ec30080e701e21a12002c81b0f3d000e00188fd002600141fb849d0731000e47e8013000a0fdc0f0804d0026001447e83f711ea14e400481ff0005002647688f90026004447e800511ea0fdc0248025055222b429b844705be1352002c0130102001430c861f0e61001600288f5001601144778081002623f400288ed00a20784015800910da141c1ad847d093a23d434a8511013e08242fa400b91ee0b540de400591f6004c04088f511da0114477800b000a0b6c004886d0a0e150402888fd093a04e2002c009010223b402288ef0016005c00d8035183e004c0088537181622a42a08b8100a207844c4803915e6080448d8cdb0a3e31740028c7300a229ac476804511de2624540803d03fa2e04043825513760b641338081156e0b4c01180d119361f2c1e983db07ce004c1ad850716ae33ac47e88f5005613541e888c111d20f04137827b04e21d3c582841508e21f4403c4039802214dc3fc88a910da141c2a0885d0bc2037410880951112211c0fb826514b100d600988f505aa15ba00dc013002e0204002804511de0d6c47e849d11ea28e400d82e305c200e440d809903be1a541b58034807323f424e8398806b0f9c33c838a803723d42848012802f23b402288ef010200242a0801303c223d447c850905b601ea005c05b11ed00262a1805b0005001647d8081008a23bc00988ed0012141c3f6800b11f2192400282e50a8a078401a84dc800b23b4009804511de0204002800900b601440f0800b11f222cc29b886d0fda141c47e849d006a137404f853f0a8a17d400d860d048e0b8c02a85db03d211e413686e906ca0f443d58016806b00ac47740178f6a157a005c0090102014402288ef002623f4476800b11ea004c16a85088017005c30c86150016159c0f0815700560da200bc8ef03c221b43f68507153e17bc457872f005613740c7809f002d00ae14087011181006e0f0801784f6213a005c6150aca0b92004c8f511ee004c16a856e800b23d400988ed11fa011447780510102002c2b58701039e127400487ed09b609ac08686190a0e21b404f85f5046e16cc0f585a904ba150c00184bd15b202dc16a846901ee00e42fb850f000a08cc1258553087e00ac01a806d02fe12b4098400991ea23dc16a80090379002e00981cf001223f4005800911ea0b540de400b8006005c0d04009808a23bc040800911f61fe400988f511da002c380856b0c32236c346801b0a0e1fb4436826b0ab6142421885b110b2150c47c85e3016e00442ec401b91ea23dc2608012801723ec53581fd11da01144778989150200f412a80511376002c5ab8b41118e14ec352840f0026073c0408ceb11ea2e044e9828d00fe141c3f68c9b011223e462e86c30022229c2ec830d021a015c582800300760cd456080ef0fea109466d87cb011e21fc0468af301b6189c3b9880510f61f6c00d8c0b019d023e4768013008a23bc028808111f601fc64d8a6b03fa2624540803d04aa26ec0058b571682231c29d86a5081e2e044e9828d0ff221b404488f90d86317447a88a7002217641868003066a00ec56080ef0fea109466d87cb160a1fb40e7850700ae043467580dd15e6302c06d83f309be1da43b9846310f61f6c00d408d90da23bc3fc86070e6a1d5c35589230a4e2302044c01311ea142416a8543000501fe02d88f6803723d447e801300a20b5428488f90d86317464d80f711f633ac4768769139a244c079807f19fa33e467d85ed06b60f6421183b3011a0f2413888cd003502062a188f080a3004c02888ed008a23bc47e88f501361c1c04084010a121a644d080a5013e1bfa040c01300a20d1c47e405180a223ea03cc4df18f6179c402887b01e203941f780eb19fa18dc489405180b623b447c80790102000c02888f7008a23bc478870700260d6c47a82df01c600442e6828900aa23e429b83d10eb2023c4a140818026) (q (ReplayFast.packedGroup 6 0x197c39b88a302361ccc02782a9017e1c2401a8877058a01f43f084a7018613141c88045006100ee15480bf0e1225cc16280c3016a00c41b6828f08ad00ce47b886d113208d2018c07100d208842ca85bc8037257447a401791f61c942198742800f001c001801711fa23d401b88a311f21cdc259808304ba0d0c0a980c305a2124c248806301fa0e3c1ed8030802f23e41df8002800f23e41a18006802323d414882a7065a1a4a003c8fd11f200cc00288f90006020c014825d16362c640e381c90ac2005c47d801111f2000c041800713b21fe447a87cf079e0a9c1b84017802e02cc11b88b10926059c00d83bf0185005e001801711f500ce07488fe8037000c47e80fd00c61a3c239401791f2245c47887f9077e276447c8737163223d401b82a706f2017c048400791f6004400381c9000600a412e88f9046e1fe410e401191f6000c48b88f1000a23fc3fc87870f0a0b9447a88f906a6245c478868d1591001647d800311ea0a8c002810d06b600ec01981d5003621ac00888f70082013401b8899131621b401f84f10dbe014434a8aa9027a0f4c1ed81af00d900464788602800b00cc01d860f06b6006c00181d511ea0f0c15188f7009a23ec43581c5109a005c26a801111fa0b6c002803700b500ee01d800303aa258c47884b70502097c00d88ef131a0d9447a83c3054623dc283804109ba027c1d681db134101061f38694807f21b4026885080770d6c47a800307861c6c01f82db007500fe00183c3075900ee01b881d1405009e00180290e36097c10c83bf0106009c0b180b8804f000c1df834f03aa258c47884b705021c6c00d8a650ab20ec447b8511013e1bfc24f8027140100ce47a800306b6263a00dc40d11e9005e14086d5096d005647f80070bc9004e47a8c0b066a010c3d240078006001c47b88dd11e9003e3fa8012801b0bdc3ed80e7002e0fba003c07f0006001c47d81c5001a23e41a18910801b001c47d885d0ff201fc029899f001a006c001825f134600bc47a400d8bfe182c406400791f6267c00d803b010e0034003803f0006003c09d88f5078602fc4d08085002a264a007c003006e23d2006c0070006267c029807f003600ec554800d11f61fe447a85ff07860c7c08288df0f020bd4186400d810e23ea003c003000e003c006899f003600ec47d80870a6223d2003c03f0006267c029807f003600ec09e88fb0ff2021c00382c100ea021440b8101155217fc02082a10066012447d810514e9012647c83bf1326005647780150dfa016a003c01b11f6000c003804b0092044414e80ad0006006c4cf803b11ea021c564404b933e22fc00d803b094e23ec043800304be23f4030811302220a8414e807d056e162402540618036000c01f80610b0a23d2030c02904be0a8403e822100e2012e47a80370419012601981b102f901062c288f4800f267c00d803b094e00fc47d80870ff204f4001825f11fa048414e841d000e161447a4007800e00640d88101155223d415283df0569001e47e88bf056e267c00d803b11f6021c01f80030052097c25382a1019a0f4c1ed8041094e23f445f82b7133e006c01d88fb010e16240018007078e161c26a404180de01841c5400781c204f4001825f14ba0104139800680830384001890901be243c47a401d8042007466d817b001100fe001802f11e900ee001825f134623d4017c3c30565006e47d88f100fe21b403b86ad11e201fc00188f5078621b412f8053133e021c41a801b00020b6c1d9823f009623bc3ee80d90111006e4cf808700921fe447888f50006280c00d8599085a1c0c4d0401b8092280c478807f117e000c47a899f010e20d401b83c310da097c02988fd094e23bc283870701b2022422280c30076240c48f82bf005e0ecc276807b007e012c19c88f902121d1c04f869f142602041c5863b1552006a01dc8f110da23bc06c87070a0e012450188f5000600dc3fc83c300fe097c029899f00760444407808b13ce10b42d2859b09da010402a403b91e201fc00188f5106a1114477802904be0f0c01b80c30b6621b406c87070a0e012450187f900a6267c4d0829d0c0a0ecc27682bf007e012c19c850b00f604243a3869f097223e42508691142618ec01d848f00d60a845548a4880ef000c47a83c311e2236c26a82db123e0c4403b835d0e721394042830f076102263fc808315c223e42d2810500f61e040c6408786860e92024c8f5000600dc3fc88f100fe0f0c436825f00a6267c160807503a601dc1ae873909ca0214061809f11de16cc19c870701b2041c1d989bd0be610b404e89fb020a0122042c1d300ee0d7404b408185760ae43f2407f8006257447a407b936a203203cc26915521ca440c406591b6203202bc0bb13b61c3a029c053009a000a029c05311ee21fc440800300ae01e4439886d00ca1c6a03cc057000623d41e1887f10f222042b6805311ee23f4478896304be23ec0e28453006e076409e88ef146e01e41ff805b0a6101e609e8299050a09cc08681d5092e01b41e983b080b7097c006868b00ee016a036c90914ba10fc0bc405b813e0e3202bc8f512ba000a029c87f10f222042b68957125900ae13b802a804b089c012401390c2004a015c91b18e600aa027c35f13f900a601488dd11e900a6014835b0052150c027805312ba23d2029c8f511ee) (ReplayFast.packedGroup 6 0x23ec01c8044801729b4005806d01e9002e0358063001601bc036804704e9002e0328061004223c40058015051623f2005ca81122e2c1c639807311ea302c002806919b6020c258800b001a010c015400d80b60164006804b007e33ac00e400d801a004c07f80028027004c036806f0051004e00d8c9b0086004a010c02100ba009c01782bf001201ec22d8051007623d44788aa9010a013401280330276000a012c0c7008202ac0548024808300cc194403d807e012c01e80448013012c01f804511f60024024401180960064024804100890016019804b0092000c0228005002100ee025804511f600ec024400d809633ac006407380e6024c03780470a76177a035c06f00d5018e03980628113006402780170ba1021e019800703ce000a042c729000500be00c803f005d009e01f88fb004e006a041c00708150206003881680ff162c001407d8e92011203dc623009101e630c804880ef23f409240758c420122039c07300ea01b44e84075808e095a039c015036d01c625288fc80df00545ab406d80662bca01fc03f009100560258049002a23ea019c04b11f601240198044800f012c003804880d7011c46340698086246a033c5990005019629d851280c714ec35240618086184a02fc043156d00a60148624805f005c017804880bb23ec00d86490089016e64d87ca80b3326c40240559022000a011c0230091014e3808048806f00dc00140218042006a00cc01911f501464368044809f09a4001404d8786000a01ac049003623ec01f80230069012e02588f4802f23ec00b801b91fa000c47c8343003624ec470404b92ba000a024c0030392204447a898d07860cea023c0291681010e0218c1e808b23dc021c00311ea0f0c16a84d4807b042c084803d0d21002e258800a802b001400a400f800a003a020c005008d00fe00285a2807b0014021403b800a013201cc00500b90036002800c806b0014027401d800a0072019c005009500c60028048805f00142ea4027800a21da012c0050089008e002802e8043001450f401f800a00f200cc0050075005e0028a2c80270d0400980a718ba1de2005c00b004d004e05780248013188c2ab400791f62454010801f0032006c00188f51816014c01b8b41134a01f413483c301da2a04101825711de017c00285a3007628b400a88fd19d62d5c0db8c9b094a001c00a801b0b4623f425280090b4623f4252801503ae00d401f81a500aa00c2004c051020a010417a81c90065001e47b8c21066a0e4c0098c5d0072075c2e381a5031625b466d88f1160a0bc409480610c32231c57986a5100e2adc02c80070196246c3e586270046201400b8009139a034c63d864309f613bc63940398076016a019c021003206940c580330071017e2b588e680b70ae41ec80870de2019a00ac01b0b4600ec5168014801f27ac205800e804b31ec012402798be23e41ce8424803723e41a180030392009c1d380030392009c00288fb00be23dc02d8003003617e42cf405b80b623c202fc8f9064223d202ec6190099009e47c8063004e23d402f813d11e2017417188fb0b3e0b5447b405d8006014c47c806311ea12341348083079e00dc1a7837501860754050885500ba05944b04063828a052402f813d11e2050c00188f911ea11b447d803b0d1a2b2202fc13d11e2000c47c808311ea0f3c01b80050b46111402f8149028a24ac26b846d05b6268448f88f7118601cc4e2809f01920a04288406190ba2b940b88aaf05c61402003c513000e1f12008c269022606b45048143002100ce37e803280bf097c061405b8392204a014c0290005014e01480028023004447f401b803623fa028c06511fd013e03d88fe809b156c47f404b838a23fa024c24911fd011e4c588fe808b1d4c47f4043900623fa020c78111fd00fe34188fe807b1dfc47f403b8ff223fa01ac68111fd00ce140870104b623c2018c59f11e100be27088fe802f33ac006401191f601e42ad400791ea00440018007002e006c00288fe8037236c51d4017805e000a008c003005e0524008800511fd0046001825f000e236c4c983c311e2237412984d511ee0a0416d8311006e263440e835d065e1a541e5868a800f000c47d80350036001400883c500660b8c47f87f90e6e2c6447a8037000e245c47881c91131001e00b891711e223d401b8007000a00441e2803305c623fc0e488a70052097439b88a31632008403e82ab11620b1405a80c30b0605a4392803106060a3c1b68046802f276438484430b3a17fc15640118066006c00288ff0ff2001c4538029122e23c458d8b19002223dc43687470e9223d401a880d0baa005c221816102d2118407c89c7116218d4319813503260644477850f0b42070c2dc85ab017a157a00bc03511ea00dc019858b05c602fc00b40358066162c171835f0759004601982e30dc2001c002803305c623fc3fc88a7122e23c447a80370786005c47a8b1b1632008419680110a1e00f41834017800e001401982e311fe1fe40e488a70052245c478825d0e6e228c58c89d9058a02d4458811502d2005c1b6830280670014003801b11fe1fe40e488a70052245c478825d0e6e228c58c859b11ea110c39483c30066046c399804f0076001447f891711e2006c47a83c30ff2166c42d87290886001c0e488a70052097458d8b190cb2))) (q (ReplayFast.packedGroup 3 0x641538c5c8033012c019802d0035003e01f800719d6012c64d800e802f001c1f44015809e00cc00c80170625004e00c871e8013004c004807b08b600ec554808700e202c2009c00b11ea001401b804d006a0b0c03a803b155201544d080bf010d0046039800380c6000c035400d80ee002a001c00300660c52005c8f10007002c0088079007a23d4171807f00fa00bc011835f00ce000c48e8048800723bc006805309da004c2be80028027142c022400d80620122005c00b0022003403c803d11ea0b8c03f807d1552021418080bf005e0d7c03388ef00a6004c089804f006605cc0224013809e015a006c04b0092) (q (ReplayFast.packedGroup 1 0xdc0008007003e006a003c00711f61c8c00d400780ba001c3a38044800f004c013808918e60aec02a813f002a06c4040800f000e05ea007c017001e) (ReplayFast.packedGroup 0 0x2c00688f5009a00dc00280090006002c006801111ea336c605805f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840040010000000000000000000040000100880000008a0200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840040010000000000000000000040000100880000008a0200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040010000000000000000000040000100880000008a0200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 55, 59, 87, 91, 100, 122, 204, 218, 230, 235] 0x840040010000000000000000000040000100880000008a0200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
