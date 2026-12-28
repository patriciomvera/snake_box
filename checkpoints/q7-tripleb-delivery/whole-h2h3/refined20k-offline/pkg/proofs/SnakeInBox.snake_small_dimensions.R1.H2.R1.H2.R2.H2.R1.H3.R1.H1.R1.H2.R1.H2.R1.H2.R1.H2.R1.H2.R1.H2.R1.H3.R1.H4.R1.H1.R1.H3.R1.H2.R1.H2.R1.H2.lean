import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1616bb296)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d432835) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x10f18d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1706d929e)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b616c2984b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1171bd)) (.fork (leaf 0xda1a432863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16626c49883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1da2b44682d) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14d86a)) (leaf 0x16e2d459893)) (.fork (leaf 0xf617c2e85b) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10e1ed)) (.fork (leaf 0x14227c4d81f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x153876)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xc21742d84d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ce394718a3)) (.fork (leaf 0x15226444809) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3346584d)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1161bf)) (.fork (leaf 0xd219422825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d439835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x101153) (leaf 0x5b036)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1646c1298)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642a849) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2b7)) (leaf 0x1101b9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ca31452865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1141df)) (.fork (leaf 0x14622c41803) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10f1cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(start h 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14e8ec)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b61742d81b) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4781f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a22c448889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15587a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0x19626c45883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c6586b)) (.fork (leaf 0x110197) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1626bd296)) (leaf 0x1622bc48831)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39867) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19a31461845)) (.fork (leaf 0x1ce1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x18c7112ae)) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1181f5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1736df2a0)) (leaf 0x17a2e45a835)) (.fork (leaf 0xf616c2581b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c871) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1b432863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x168eca592)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf61742d84b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224446889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b635c69893)) (.fork (leaf 0xf61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2c45688d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x154878)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023045f8a1)) (.fork (leaf 0xda19422825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1656c3298)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21642a819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x10e1c5)) (.fork (leaf 0x1ce19c23827) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2bf)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11018f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae35469853)) (.fork (leaf 0x10a16f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x152874)) (leaf 0x1ea2d452835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xda1a432825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2644b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x4e01c)) (.fork (leaf 0x1622bc4782f) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f86e)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf617c2d81b) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe619c31843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x16625449883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1cc31853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x17a2b45282d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x185703604)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56891) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x161ebc296)) (leaf 0x1822c457891)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39837) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1578fe)) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d2394628a5)) (.fork (leaf 0x15e2444788b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1508f0)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc35863) (leaf 0x124818))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda19431845) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec39833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc778bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1686c9590)) (leaf 0x1762d4598a3)) (.fork (leaf 0xba16c2981b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e2844f897) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c428831) (leaf 0x129822))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17def42a6)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023045f8bd)) (.fork (leaf 0xea1b432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x6604c)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x164ec2298)) (leaf 0x1822c456831)) (.fork (leaf 0xf21642a819) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2bb)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10aa13) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c718c7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a453889) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1776e72a2)) (leaf 0x17a2d44a835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x14624c41803) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xea1b434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x10f195) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16c6d129c)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe16c2981b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434865) (leaf 0x123816))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x102139) (leaf 0x1de39c63867)) (.fork (leaf 0x12e25449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e636c69893)) (.fork (leaf 0xf61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110a1f)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x184f022aa)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c868)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2b3)) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x151872)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1b616c2581b) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x20220430841) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea19431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa25449815) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1696cb594)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf61742d81b) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a232462889)) (.fork (leaf 0xe21a432829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4b81f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce38c63867)) (.fork (leaf 0x16228448889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2c45682d) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2681d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13623c45883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2102202402803004)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x165ec4298)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x105159) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e434859) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11518f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a6ed2a4)) (leaf 0x1722dc59897)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x15224444809) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5602c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b617c2d81b) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10f1bd)) (.fork (leaf 0xe61ac31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2b44682d) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1568fc)) (leaf 0x1822e45b839)) (.fork (leaf 0xfa1742681d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644a889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xea1942a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1616bb574)) (leaf 0x1622bc54831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39867) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22844c889) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15787e)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2444788b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x150870)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xf616c2981b) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61b43582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219431845) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a626c49883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235462855)) (.fork (leaf 0x1e61ec39853) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1686c929a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce35c63847)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x16224447889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1538f6)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc21742d81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19226444809) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x118a2f)) (.fork (leaf 0x1ca1a432845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16e27c4b893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x5d03a)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1646c1580)) (leaf 0x1822c456891)) (.fork (leaf 0x1b21642a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6589b)) (.fork (leaf 0x106a0b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2b9)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x10915f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee65ca)) (leaf 0x17a2d452835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x18622c41803) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12581a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 51 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(start h 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16bed029c)) (leaf 0x1762dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b234464889)) (.fork (leaf 0xf21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de39c638a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10ea1b)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1558fa)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d639c71863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x18e31461883)) (.fork (leaf 0x1ca19422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea15429815) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1626bd578)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39837) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x18ff1862e)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da39462865)) (.fork (leaf 0x13e23c4580f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x173ee02a0)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438841) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea19431845) (leaf 0xb956b236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf15db256))) (.fork (.fork (leaf 0x107151) (leaf 0x2023e460881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1696cb29a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b61742d84b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1548f8)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ca1b432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1656c3584)) (leaf 0x1e22c456831)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10f1c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x101147) (leaf 0x1da394668ad)) (.fork (leaf 0x10f19b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x63e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x11318f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1528f4)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f821) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4f01e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(finish h)⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10e1bd)) (.fork (leaf 0xe619c31823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13625c49883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2b45282d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x15687c)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c631c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x161ebc576)) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x18bf102ae)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x172ede2a0)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda19431825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3646a855)) (.fork (leaf 0xe618c29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x168eca29a)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61742d853) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a232463889)) (.fork (leaf 0xe21a433849) (leaf 0x122894))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2844f88f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14224446889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e6f52a6)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742d855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d436865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x6704e)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15ceb2294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x164ec2582)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b21e42c855) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ce1dc33827) (leaf 0x121812))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2bd)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842f859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d18f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x108a0f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e75cc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846e8d9)) (.fork (leaf 0x18624c41803) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da334658c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x115195) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x17e2c45782f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16ced229c)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b617c2d853) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43d86d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de39c53867)) (.fork (leaf 0x13625449883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1857032aa)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644b889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578ad) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c8e8)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21842c855) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc39837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433847) (leaf 0xca58d240))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2b5)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39452865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233448851)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1518f2)) (leaf 0x17a2d452895)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x12622c41803) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10d1cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xca18c22825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238460881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(start h 2 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14e86c)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a228448889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2c45688d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x181efc2a8)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d639c718c3)) (.fork (leaf 0x19623c45883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x165ec4586)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe1742d853) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x107147) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1be2844f89b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3a473867)) (.fork (leaf 0x12223c46889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17aeee2a4)) (leaf 0x1722dc59837)) (.fork (leaf 0xc21742d855) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ce394718c3)) (.fork (leaf 0x19224444809) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346584d)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xea1a432825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x5702e)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16fed829e)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xb614c2581b) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1161bd)) (.fork (leaf 0xe61ac31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61cc31833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2f45682d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1887092ac)) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d84f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea39471865)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644a889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ac64889e8885328fc5228bf6883b27c420e442588da114c210c3d907b609fa20fc40d13a610764fa828488371e1c53b8762882f2f7c3f88c810fd5105608d811d0505103e4c98997050110365f489cf046e274a1fdc3d1079a09fa1fcc08701e50fde1eb83d504fd0fd61d383ad05050fb6845909a86470c8c76343e986463b121f3c3231d850f8e1918ec087c30c8c75f410b821637721efc10b1bb50f1e0858dd8878b042c6eb43c38216375215fc2bf1b9d0f0615f8dcc872f0afc6e54395857e37221c9c2bf1b8d0b1e1638db0871f0b1c6d7438d858e36b21c5c2c71b550e1e1638da887070bd46a7437f85ea35321bdc2f51a950de617a8d4886b70b8c69642eb85d63472199c2eb1a350bb61768d0e86430bb468642df99fe0c8416f8cf086630c84676432f97a61b4a196cbd70d250c665ea831881472f54051432b97be162c194c7810fdd0c9e3fa87710f910c9676c89231db50c8e75d80011d790bbe439887510ee21e4142898713162fda174c1e917bd0b965958bdf00ae2f9a170c08700fd0b7653c8a7b0501016e5f2836f00b60dda163cda5052e369a15fcdc31b8a1e3a15dcdb3185636d2085cdd10536374a080c1011af5002e0058d8b1af60aec00582f305ea362c0858d3f1a9e35840058d8d1ad235ca15dcd5318463552085cd7b1a6a306c69b400b8646042c17a8d5105e6350c1778d3305d6348c16382bf05ba0b8417282bb0016426484b8cb28017002c66042bb8576333a172c2e519b10b861708ce685bb0b7467b42bf857e341a163c2e91a29042e17a82f305c60bac1768d651ace354c6aa8d4f1a7e350469a8d2f1a3a343c08582df058e33bc6788ceb19be061c66e410b99fe33e408543239ad235da190c32119b60a1c66e4321858e337a17acd450532351a179c2e305de34c2171c2f305ea0b8c16f82c71a02340c67d8cef19e233ac66f818519b90bd61768d1085e70bac68f42ef85de0bb41748d1285df0bac69042ed9a12000c68542eb9a2e0a4c68c42e9857e0b8c68242bf85ba0afc67a42dd85c20b7467242e185ca0b8466b42e585ca0ba484b909519610ba60058cbe85cb0aec66642e3857e0b7c67942bf85ba0afc67142dd85c20b7466a42e185c20b8c84a9093195d0b8e0058cbc85c30aec66542df857e0b1c67042bf85ba0afc66942dd85ba0b7c849909119590b7e0058cba85bb0aec66442c7857e334416382dd211e423465442dd801632da163c2bb19890afe15f82c72122423c65542c7801632e215fccc705772f54661400b97a232d2004c00918da002a15ac00918d6002a159c00918d2002a150c00918ce002a14fc00918ba002a003c0091886002a002c005180e001a14dc005180a001a14cc0051806001a001c0051802001a000c00117fe000a14bc00117fa000a149c00117f6000a143c00117f2000a142cbd717a62fca141cbd517a22fc2140cbd317ae2fba13fcbd117aa2fb213dc00b179e002213ac00b17960022139cbb9001509c65d6800a84d32eac00542659752002a12ccb3f0015094e59e800a84a32cdc0054241966a002a11fca55001508f649a8006847724cc00342399262001a11bc92f000d08d64968006845324ac00342259252001a10dc927000d08664928006842f23fc001421391fa000a108c8fb0005083e47c8002841723bc005420791da002a101c8eb001508063d1800683fb1e8400341f98f3e001a0fac79d000d079e3cd800683cb1e6400341e18f2e001a0efc795000d07763c9800683b71c1400341d98dfe001a0ebc6fd000d074637c8006839f1bdc00341cb8de6001a0e4c6c50005071e3618002838b1b0400141b58d7a000a0d9c6bb000506c635b8002835f1ad400141ad8d62001a0d5c6ab000d06a63548006834f1a9400341a18d46001a0c7c69f000d06363388002831719bc00141898cda000a0c3c6690005061633380028307001c33280048303001c331800482ff001c330800482fb001c32f800482ef001c32e800482eb001c32d800482db000c32c800082d7000c32b800082a3000c32a80008293000c3298000828f000c3288000828b000c327800082870024324800a828318fc004413f8c76002209ec637001104ee30f80088273186c00441378c32002209ac615001104ce2ce80088257166c004412989360022084c3330009041e198800481c30cbc00240df865a001206ec32b0009036e194800481b30c9c00240d7864a001206ac323000902f6190800481770bbc00040b985da000205bc2eb000102d617480008167063c00240b1831a0012057c18b000902b60c480048157061c00240a5830a0012050c1830009027e0c08004813305fc002409582fa0012047c1450001020609e800080fb04ec000407b817a001203cc0bb000901de05c800480eb02dc0024073816a0012037c0b3000901b6058800480d702bc0024069815a0012033c0ab0009019603b800080c701cc000406180de001202fc06d00090176035800480b701a4002404780ce0012022c065000900b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x35b41768d53018e3552377cf7f0b523e02375c89d17c506e60dc8bdc8dbb0d241a8827e8db32fac5cc88310c851b5606880cf04fd1b4e2398a2f08a91b4640c841c8d8b2f7c0ce816f05d11b0e70987fd1c2912b6256827e86532f7c3fa83288d832f7c20b81dd0ff20a1235fca0514162fda35ec05f05051aee59586b995f6324c57946638cc633f226dc4db20bd1ade26d905c86f70dec6c246598cb234a224dc49b1a711ad65918afa807b2f9401e806106e11ace19c8be68d632fa44898a3d139d1abe3f48bde8d5b25dc5f246ab849230b412646a997d211b42398be51226275a353d039165a40ea352c15d0166092a351cf2d075e3cba350ce6510f6399a34fcf7f13ee3e0234ecbe506de036c1b8469b87f611a422c469597be234434387f08d27202410e8285000a0a0a348cea105b63a7a347ce731cca399c620445b88a2307c22d437386e62f92078cbd901e63074078468d91a2226a345c71111351a06456889c8b17162c5f3467f97ca19ce1bb8c0b06e519c6040807d05d119be18283fe8cdb10842ed41f183e22f7a335c17111962f7a334cb6d16ce2fda333cbe70672121c320466593e627bc5fb441397b203ec60580f6873f16240cb855686ff250c33c897485b72f8c16d88d517bd08e611c8bea86b72f7c3c585de85eb2f7c595844485e7058412342e3882627dc5f442c7873e2f9a15fc4a90ac213da15dc2870ce5042e3c1887510d104064cf899b050103fe79683bf1e5d002e15d866502160afc1758dc1058e0dfc1ad800b05c60bcc17a8da11b1e368c6a98d6901fe354c6c78d2501a62f6207fcd2d1a8204046a98d8f1a6a03fa080cd4f1a7a35346b18d730202361a1adc35b1aba35a46b8437f9ad20dfc6b98d890016368a332cddf1bd10aee6fe8dfb0cca37ac15d8dec8ccb0bac6de83c107be0e3e6ef8de685d70e3c332837b1b120bac1bf8d748ccb367c1bd8d831af636746c88c251b1d0dee1758d691ae10bb616f8d5885d70b7c1ad8d5e85bf0dec332866705d60bb433182de8ccf19646954665893634ea331ccf900b233ea330cead000e3aba32fcee7000a3ba232ecbe71dea0d3c77b448b9f72122c7dd45eda05e15d481844db89b6416c2f6905889b7136c5f5465ba0f60ad483e4383a1060024842437f86b6358c1c1849b05e634fa1adc37f0cb619641ad465b893634f232ccd2517b2024c69346578f16232c43646559cca0ac4733449b9a6a1bb469b41ed8f16232c24d41e997be07a404c81ec8ca70a6414146518f021fb2327ca3b14722fda326c5ed168e1762325c001067e0bec178452fa01a14bc8074649888a0a02322cbe90c8a32644ea4645939a2fa20eecbdf0bbe07743f5464397d62d5c64c8b5e8bab17545f5464197ce0fd4141804d093118fe5f58b9714da2d5a31eca6514ce0a0231dc7c517b918de2368be48c47014c1cc4621843e088413f461f97ca0ddc02d84ff09ee041c0568282858322d41608bdc8c3b0354141461b807e2f7230cc563095613da290c5210a460a0a25ec4bf097a09fa30bcbe7073e0e8c6084615930a263c142461397d2244c517899d16de181a308cbe913a6323c4ea460f87ea0dc2303c9cf17d117fe14682828bf7024407945f7a01a2b4c80745f59412283414245f197d20a14364841d13a9091e1238c15049515d62ba8b1317c9179e0ad84c08bbf1f9c5ef45cf8a46171e0ad84fc80b301645f345b99eaa26f47ab45b7902e204c5fb45b397be2f9c284858909ce0e640f480d501320a0a018c03117b116c6417882d0b5b24ec14044dba0b2416c26d8b7517d116a650189fd0509169e49e8a7915e916962638b568b4729c45378280873b0e745f345a19c3238ba2cfce650522399a2cec90d0509166e5cb89ad124216664f68c7513cd16564528be28b1b275c5f44585895212722c0c9ed18ee27aa2bec76d0ec515e63c38abc865716241954577972e10c45604565a0860a84822455da01a403c56e8adf0509156e142890d13ad151e523843c8a533064088452788aa315c22845259ea23d9a28dcfc7053e3f22279d06509e514362f585d28a1712a42e8431f8b2e0c7a284cbe70b120e72282c9a713621142269c4d320dd13ce269906c880b10145f444f18f0e117a277cb9317162fda275c4a309d508e62ec8c3d0b9d086e5f28239047a25ca10ccbe50432086c4b941e597ba1f140f287c289d72fac306849c899b2e7c26644058806312420244e797be162421a44e58fee1fec5fb44e3a01a149480744df97ba1f4c3e244dba0b217fc82d44d3a0d20acc83544d1907620e414044cd8f162192263c9af098d132e0ed8284899320dc41a8280814f29b457e40198032029a0e3c1c70501131e4d6828083e707cc5ef431992460c62260c4fb189213f224ecbeb04461272253c8a317c5107e20f8be8893b17ac2eb449b90622e64432449997ce0e84625839c87430e845f3449790622faa24ac2b30c45124e2438be688c320c423044918ba62faa051c6ed0145122619e833704fd11f627b84ff015a1484141446b97ba19ec3fc87ca844b278c11289e888c32e6c432445f852e20ac3b58762889f2dcc5ac44498f120a02222cbdf0f0e1f9a221c2970ed61d8a21fc92113c510f64f58c9113d110e65cb899513c510d60f68bde88672dcc5bb83fe886329d453b8280885b) (ReplayFast.packedGroup 6 0x28bc5f28bd90ad200fc1b8420f841e085c55e4307860e24545f2480197d228bc30347ff97c622b437b47f397c61c5417647bf8f7e1bda1d7c985075e2f923f8cbd901f6305c07a47ef811a1d223f6cfe920051fae7f48ffc87cf3f6c7d783e68fd33e147cc47e7872e3dd23f2cf5b1ee91f8e7ad8f6e8fbf3ccc7a44325864a3c723c8cf091e3919867848f228cbb198432e478d9cd639fa3b3ce6b1d091d8e34c8e548ec338fc72a475f9c7e396a331c6631c5d0e1e1c38e0a8ebb37c4705475b870e38123accdf11c091a4632f87911f35197e1f0878d1f0d0f861cb87671ee10e5e1cb87631eb90e5e1bc87611e950de61bc86911e690de6192865f1e3d0c961928379072e0f847684325864a3c2a1bcc6d706f21d7c74b46d78d9a1d7474046cd8d8e1d6c73646c78d321d6472b46998d321b3472046998cc61b1c71846638786198c70d43c3870e0f0c70342e18526004c1fb82e0870f0e4c1c38df28d032f8c0cb868117b900be007800d050e014c244802e8d27200c10a86928cb72f8c468870d113518d647188c08c67294c36b45ed976a22422cbcbb50d3115965d988ba87972ecc59043318b2e0f2a18ec635063905ee31a817a861b18cc18642df85be35fc198865b1b2d0e4e16f83930bda360226dc56509b51e5e2b287968f271e4c3cb47dba016407a3ecd009203d1f5e805901c8fab402480e47d19fc63fda3e7cfe31fe91f2e7d2849a8f933df47c947c79ef63e4a3e2cf7d1f211f0e7bd8f908f833d447b447bb9ea63d9a3dccf291e7d1ece7958f408f5f0f8c78a43239d160c8a3d6ce8d06451e967318e768f47398473b47a19cc639e23cfce371c951e7671c8e4c8017002c713479b8016389216fc79b05be356a3cdcd571add0e0e839838287bf41c41c143c1a0e641da1c7d07120ed031e0638e0e8667031c706400b818e002c70842eb866637d2063c79b071e0f7c1e080c705d636fa3cdc3331bf11e661998df6870741d41c144d3a0ce134a26dd05709b51e5e82a84da8d6f414c35b4795a0a21ada2b2d02d0ac91e4e81585648cb340a432c461da04e196228dd0230c39126e7db849a87d33ed41f4448b9f66146c2458fc08a37146c7e747919f061e367b687679eb21d8e7a387619e621a4678d865f864a3c1a1f1ced707c50f1e76a83c6878b3b4c1e2465d9d9e0e5a192c3e10cba197c76683251db9197e32f8eea8cbb197477c43239d3a0c8a1cace9b07290e2e74c838a8cc33a541bc43e18ebe0f843308e930d223a8a330c6611d611d7e73e875d9cd21d6e72987599c7a1b3671686c79c2e198e70183c3870e37ba1c9cd9506610e1e32d866307860e4c6db8d93070d198e6ef8de08cb735f42f6cd571ad50c86675832087db33a4190438387da0e0c32d908087070e0c84443ed87da17b432d907e8bdb0e0c84345658aca41042f690368acb159482546598cb240fc2f690348cb31594824461d8c3a40f42f690328c3b1594823449b8936122c7e2449b8a363f4a1f4c3e909163f0a1f4c51b1fa10f9e1f3848b1f7d0f9e28d8fcc87c70f8c1f383251dc90f9e32f8ef287c7197478043c7878e0f8c1928ee287c7197c77843c78cba3bfa1e2c3c5078e0c9477043c78cbe3bba1e2c65d1df90e5e1cb83c5064a3b7a1e2c65f1dd90e5e32e8efa86470c8c1cb86911d550e5e3308eb8872b0fa41ca86911d510e563308eb687170f9c1c586911d4d0e2e3308eb486f30f8c1bc86911d490de63308eb286670ccc1e380c71b760e5a199cddf1bc90cc619883c5072a0e2c6dc43319bbe378a190c3790936196419983210662198a247c04117b10dde7d5846f1f510bc62478be680b700045f2837700b618741784493927e2514249845082970a5c0ce816f02951aa623486a88ca30a4c36486c68c8f0a4c36686c68c5f2f7c3fa865080ff0a4c042807e8bcf2f8c468868a8baf0a4c060809d00fd15f614b857c890b148c2f34327864e2f7220dc297083500262c38009090a18bc32345d397d6175c62d85d28a5314a408a44f194ee13c205fc299017d1d5e3f58bde8eab1fc45ef47538bae2faa2ecc5d917d51d463f78bde8e9f1f2c5ee43ff87fe2fa23a6c00112011d2e1598bb08c73001449c42b5856a18e23a4c0f717b11d1e4508be28e8b22745f1470785321c1a3a1c9d517d11d064e88be882f31e3c5ea81788e7f0004178473593a62fa214fc29f14b11cc64be8be48e5325ec5f24727852e052a1fec3fd17d110062008be88807100c5f44407880e2fa224fc29f093d1c96149807e81f703ec5ec40f381e62f6207ac0f517b103e607c8bd886df0dbc5f24723850e00ba0f7c1ef17bd0db61b68be4866b001419a4191853606420f5c1eb17bd07060e08bdc837706ec5ee4071800601c20dbc1b717b906f60de8bdc837f06fc5ee42e7852e1d8a003c00705cd0e6e1cd8be68e430ddc5f2437586ea2f921b8c37117c91c7e3e38bdc8e3b1f245ee470f92e62f92382c7c317b91c0e4ba8be48e030ad45df46ff92f22f921d1c3a317cd0e661cc8be68dfb2d7c5f546fb80122f1a37ccb5717d51bde4518be28deb2d845f546f396ba2faa378cb5917d517462e88bea8cfb0a4c363438d914a2f8a1bdc89f17c50bb644d8be2808700243234041808601045f2867d17b9031e1c680c71b3236446c78bd90245031e1bd8bd91ad2))) (q (q (ReplayFast.packedGroup 6 0xe5c7b743258a3e255423d83248ec7255428f87628d8f255428f86c687c3147c23d895507c10de628f895508f60de47a44a6b8a3e25543ad46d792aa147c36b4a658a3e25543668e7e94b3255428f86628787255428f83c28727255428f839285bf255428f82de8d33255428f86991cb51e7e005879e8f3b002c3ce47e792aa11ec28f87e68f271a9c3c944db8d4e136a3cbc6a70f2d196635386588c3b1a9c30e47d1922a1f423e7c9150f9d0fa61bb83e889370ddc7d3849a94af24547ef4a55922a3f82346cbd9018a118c3a44309860e0c245f440fb97b2047401c80fa82e705cc393465b97c6196c46882810e120bb2023c1b9008e06fa107c68d17c5062e416882f17be232c3c5820f0502062c1ad4a5381f230243a44a518e82323439a49a19342268c1404a4f818a044a526cbdd0e9e31f431d4a4983d630d40f9481797ba00fc15e881694832f9401a8862947339941578e66946f20c42534343867e0d0c13f4a3597d202442fe83fc94672fac4188b9b0df128c637089e694432fa423484049433147c4aa83c30b42198c3618e00942b0ea41d58bf494270244049860694232f6407a8c1501f119d6341867505750a36045828d0499282e0af8a0a941b2f6401f84750bf5259e2fe8966941700fc2b981c294133c645f38f3b1e7a281e3518f211e063c32502c91506ee3f9478c8be71e1e3c8479e8f4f1ec63ddc7c68fa107d23f847f889fd1fda3f7c2458f9d1f123dcc7af8f4d13ff3cdc79c86a31e061e424fec6a7200e25ac3ed87970c3a277e269879509e6277a4fdc867190a21921f6c8cd105e0fb24ecc82d17c51e6e0488bd8801725543cd89fb1bfe27ac4ec800a93f70ccc00549eb83fe37aa48acfd514e63f5a28fc32117b111ee28f891517d10dde5ec837708f62f924efd0790705276617580c6918323045f4470b8e161b8c33e49d780d2019c3a4423597ca19e41bf82350d5927562c185568933185424c49d38d8637b24e8cbdd0066158c4e7c15f037101265ef877f10061d42018c04900621c8a4e6cb9914da2d8a4e4cd910246363a114c2291589270e234845c937b061c14048f591ea2f7a4dcc2810b461e24221491d97ca28bc48e49b780a6266a4daca6316c526be5cd8ba50bb1266e0198722931f2fac5cd86f292972c244a5498796222bfa12ccb2304b22b1a4bfc2fd12f525f635682350e0525ee18a873e92f3042420c8282845308a455e497781620a0a449c8930e6125d63748870876b0ed414149738c1a176a4b8cbdd0fea1dc41938c6f0e9d25be2ac8bf492db1fd4142496ba032406c2718ff92001259e0488930841b384c1068e1492cb399443f8e6692c31b0c700875887db1b8c43242df9ad20b7a190c3ed00820c824afcf0d1e41204670988111c2901163a4804501e507fe70981ff1c2907065ee8283102600e40e0495b883a166421e891f0dbe0a124aacdb502c236ca4a9cbdf0f022b140fe875092a32f743b888110e39253e4fa86df13d125367f6900086172fa41838bd10615252e588857512562f724a2c08b054a1aaa484c90917bd24e61c783de83432f7c1ad878b034124de71d8e42926b2f7c3bf875103f221ba499cbdf0efe21b40fc87509263057c122492594f22492497ce651106399a2facf7f0bea3e02496c1db03ae1cd2495c15f09f9077e43581df10c924a65888af4924f16340ec8606924b24143a6491d860e06aa48dc34d068e09fa48cc09b017d245e02581ea922b3b241848eca92230bf413f447b9f5211ec7d5451f9d920c1c765451d8a3e1472487c9ed03a2278a3b2c76505cd24263c58b2b06b606860d08750920721cc481489398de1ca2098c875112504b66c88d8f025a04c4141490785ce0a02481c87917ed24067bb8f8c91ff06b40d3875491fb015441e4317862e1cfa099c13317e923ee234845291f31c140d4871c91ef31ec31d48f596560d6a479cff111e3401480c48ef890e116a476c2e3050523ae3c9861d09a61e541c784f307bd147628e8bf491d321dc14248e796222cac57b48e588ae314422948e39c86396246fcbe50cf6237a470cb110d59237e58886ff8d5a323437f48dd8d9619f246cc6790501235633d86ad035a18ea464cb1115ed19de33b82ba84031dfc43a886c83c308040f0886c918f2f94584891303571c0c0d587308ab72fa420f841d0d9e156a460c41d050a24343a148bb8bde174245bc563073d22d6372867c914b15ec2ab48a38f161ba45cf886491432fa45c186b0913f0324065827e913b2f942b4803f06dd226e15d828091271e0c436489196062bf20e0cbdd037630a40e0488d833209fa445c6790575222601985fa910f054c442c1710e4d218e1b88c4706e921865f489131001217e52f8a6105012166483874c90ab22b4453485390de320c435462184fe18840a54841959e2b44142480796162bfa256c3410196201a255c4ab095917ee5ec82bd0bf50b560358282859b0b3416a8bf4907b00cc06581950e4520de117822d04fd20d65f585eb044e1742415c2fd0e7d0b2e1658746903705bc393481797ba15cc0af8815836e30cc0dc481383ee07ec141480f81220ffa406cbe5060a15cc1b7480b97ba0af40a981b8900f00d40cf8722900b1c2433e447b88f628f45f4435386a60d5413f4477900a28cc23b8be8900b28dc5f242179466) (ReplayFast.packedGroup 6 0x1cd4528846f88de2f92607c90502021d324d6c9ad087d302e34f8f888ee72f743fa87730e39301e52382f108a930161258073015e0fd2601c48f0e4530063c58b2b15792ffe17282e897fb02441224bfb883a0a145fcc91f13d92fce5ef88db06b52fc673282ab1ccd1e9646682ec8f431e943d08e651cce39746208e4e97df252457a4bed8c022dbc59e4bcb8e121c3416e47d1819a1d123e7cf2d1e5e1a8c4c68be48937126c3e843c589361f3a1c5c38b07890cce1998e2094ab031c71147d194aa1f42348ca551fe50f9e2458f851f3d0f8e1f3847b0a3e255434843c7878e11ec1f18f1694af0f1c78945b3878e3c42245c48b14ad0fa67d183e88b272cac2c98bde858b0b145ec44e789ce16ca5e0c63d17952d760b58b5c91bb054446e4919804624625d3cb2b14da261a4bfc347079a25fa5c3c16b1781203e5f485fd101d0c1e4858306946f28dc5f14a0b857a282a4dbc0c3136d249649e8924900b209c3658804910f064c443437f86fe2f92170c00d05c12b663008b86896b0d2425a49b982da26e2339c051174d12e63398be485f312e417c41f1936607c2442c53915b112de25b888494a329445f44a4994922f7a37fc6ff17c9218e4318be4865f024c197475d8f321d723f7c7ef17b1044e04d8112976f20845db4be19292251c14046f5972e1bd25edc91316121c0a5ebcb9b0de52f565f584bd0ba12f4e25e873e92f7244c5f244b5896a25ea5e8cfa107d12f3e5398a6d0ba12f3602a872297970a043c2881f0edd03e65ec803501f12f2616e86f8931f263c5f5482b905609fa4c7c99516e6208c4c74bc7932a2faa3b7c76f05cd2f165368bea978708a41424bc18292264c4908b5c977f014c08a4bbd97021c025ddc91f12120a123bcc7790ec92ee625784b104fd2ede3658336976b121c22e49b982a2051c40f89b89767123c3824bb1891e1c0a066c0cd17b12ebe0898c0f02292eb631e8af486ef0ddc3e74bab97c6232c4a48b76975324fc5f24ba7818606544cd4b9587720ef45fa4b93878629642d081ff1bfd106620c869f17d12e360898c11022d2e2e033806b0491104e5ec808b08252e167c48b7f94ae3e742454b7796ea0bb203bc07500f60922037c06f00ee09224b6c7f912d9082610480068da3384c70a88110da12dd6417882d05012da60fe828488333dfc20c8f80825b008c010812d17b12d865be870085832f8c1608b5f86f6322c3a243bd9e5a0ef47974b5d8c7a242c3a643b99e5e3cb41dc8be6877b0ef45f347e98fd20f9a5adcbe316b3232c37b49639e0a258c78145ad928216b25abc5f720023f947f64b558e2a1c4c2d14b5394e22bca5a7c86b18fe21a25a4cb2b14e22bea529ca5317b1237620788dc869f0d3c5f340e181c20a0a039c24500e6092a5a3ce4f0d4239647374b458bfa0244127439397b235a41c948f394aa23ca5a1c03903f6070a5a0c2dd128e1d3248cc415123117fe14585fe91132f642348bd90196222259fcbdf0fea1dfc3a84b3d97d6183411185d2935326944d48280866f26a4373867c85f30f5417c833712f50d165f2856106020d144bec03506dd25be2af896e8d1f39d43478e4f1cb123fe356897d11fe0a124b2c965125e0a1259dcbe506e631141b844cb83be21ac26589e6954b10c45524b3993ee125259bcbe50ac2183a060c0c1018609fa56cc53705062b7456c403d8d3a00f41414b359f1a40647d0900507d22cce52a8ff08c2702443094b2f988a100a596c7150e260a02590cbe906062c1a58cc09101262002087c10d183a043a442c19d11092bc65f1871515e12c563238aae96271ff420b4b0797d2101c60b84009603037c1414af195e22f8a57ec8cd10c92b1e02b850895832b1c6408ac089cf2f9c5ef804f0b120e7403084e695f30134294409381262f623f9c7f317c52bc6456874495df20a45b98b6295db20c45cc8b628c1f2f9419d860e860f241418382bf17c92ba620a8ae7809a0452570c03b1421141e393850709f92b6600182848ce7037407086728c3f2f94182861e94d324843a641f194d221620f7cbdf03de303c0f84ad782a62b4e15e8244959f2f9423a889c959b055c27b485992762162565c3bb17e91bae5f18829115a1baa55ccb2b156324fc4c34aaf858a0912556c47507fd2aae5f182db10620bb2458c03b05051ffe23b8a2f07fd1c5e3ff8be284271c5c4588212954f247c4f347f391961fca52eca5d154b2e5c5b148b1823a2f623ffc8cb0ffd084e5ec88ad11622f7401c80f480d30444034810c838f063410981c6954711a41e988e484771cc40d5823b05092a865cc86f8953703cc03780f49533156445242159c26385410a821d050510ce1828432952b2f94182856106dd02ae12280ab04912a3e5f282ff0e4125ce08f812117e9059e0a781670e4d245608482828a172fac2f4850a91d701dc037824287270e4c4e447cb8bd625ca1fdc3fb11f51d6e2f783fe8cc70a6c142432192aa37fc5ec83211ad21d6c5ef85a113a6198a175c9551c022f7c5ee8ded03fe0bac7048e1c8d4f1a9c475437786ee1f2a1f3c91506ee0f9a28dc6a70a35122e1bb848a8f3325543cc465d88f619721e2c47b07891b364aa851f0d9a3a121e3c47b078d1ebe23d87ae866725541994a8392aa0baa1c3c51f12aa0e1a063c955018d0e5e28f847b12aa)) (q (ReplayFast.packedGroup 6 0x347e5358d1e80f301e41414d21844e345a3aac9950ea9347e2d089d314a927fe78c8be71e1e3c844ff416594961bea0a6c16502993476489860690130c5c2cc4803900620241424d1b9cca0abc7334d19948e28a268bc1530e4d22ee5f583cf117534360248b3f037d2b6e14c8284925b10344968284924b2654490892495ab2b5456d8bf69273343414047958cb21e5c3ca84d309e624e2674c6e9173e02fa637cff9200231ba671c79509e517765f585dd0c0a1d4a662c5dd0bc62fd25c9c601170613da3ddc92118010e4e662839287a70f4c67487ba94ab338c6628b9287c70f4c6718cc507c50e561e98cc519c60e52191c3d319d20c8a4fecce913f9281667483d314090c866628ce3064128666718cc514311a9e67486a68fbf0f4c3ef46cd998a338c36647c187a61f02292c3d30a490e1e6628386872f0f4c6628ce314aa0e5a192ccc519c60c923b1ccc519c61d8a363ccc519c61b1a1f0c3d319c6331452a83e094d7331453546d7998a338c36b4a65998a338c5324a59998a338c52c43c3998a0f0a16fccc505bd168667185a08d33338c66286988f3f338c3cf400b99c6002c71b8e4c8fcf0f4c6718cc514aa1f9a269cce909a513ce67484f29a2b0f4c7a64d1399c638d2688cce31c65343e1e98f4e9a1b168c3c48abc987f151429e854b0a9a15242c9839f13aa2f7c3c58a5b158517665f585d9187e1742685c3890a512b463c08ad1158523a643a88e89a1305543934d0782be17ac27b4125859e04940894d0582ca1c9a681c6d508a1340621085d0826713ec099813989ee04e427d489d97ca11b444e413597d617742ec813509fd0de667183d3198a3c641bc49df99d21e5c4ef4cff99c6331471d86c70ece1b3467ec59f1c9d32c65ef8687101232c267dce711c761d8267ccb0b15e933de1538bf48d071a0c33b4cf58ece0e2a679ca6d0db106e62b981b899e32c245318af499df0424059828290ab2334070c81d10a9017e03c805f01c133b64898c90829b05343934ceb97ca15cc1b64ce9a0c22e8483143d39e860f4c7a189991e890f4e5f483d31e891e766718e350f391a3e72f868e958f2b1c5f34ce797d629b437e4ce596222bea157c2af05560a0a40dc1551035338e7148e2b10672f8c4194ce197d618c41e7850a99bf3cb41d78f2e985b13fc61684fa80bb01741414cdd88da333266dcb33200925f623a897c911b066c4464cd98f1a197259bcbe5050600ec59b4cd7860a17a427f4cd5860a1c82669c5eb04950a360af828c99a312a42f5892a851b0af41464ccf890e031422a4ccd890e031422c4c9b998a35ec4e483c293cb279c64d89e493530a044d4874c99970f74228414b82ae052a664cbe70b120d2c1cc49a193422fa2663c393198b354c0668d549933391472c8c98998716cc7924cc18bd212a42858c3f0bb132fe4b985289257158c49541c988d2031422b41b5839206d44f34cbd927a250c1404cbb904a209c1404cb987ea0a9450a4c9197d228bc2c64ac3958632445624cb783ae18424aac19d033e1082479c47f08c6115246dc19b03321082451c8db1145197e5ec811d11e5147e1c58e6f1d05122e367828488f7055427b407587fe01d420343e394aa122c4aa847b0a3e197c7cf438b94aa0e2a1caca5507c50c8e52a87a11cbe0c8c73987af1d0e1ee41ca85250b661f0c79283771e761f547a78c1d0d4d197652a865c996b29541ca47ad94aa1eb2659ca5506450c9652a832486f329541bc4cb191a21d5a4a0c4ab0ac2155a028c0d100a21c8a2f2c5e5056923ce5ec80390fe116c64a085b08f773c347938caf0f663d3c3dd8f630f863ddc1bb8f8d0faa2f4447986a6995f3c9c504444f97d626742274cad97d6269c37c4cab82ba148c27e49379ce61a3c350893683b307644e089bb047532a62fe824494fb15d453e8a7309ed24d649a8c771265327e70988191c2932662cf8e6e96d323e45b4871c992f2af464f8abe992b207438b4c8f93ea072c4f44c6fa02a405c2fb8fe50fd53126806900f15be312207fcf2d1e5e03fc1da475596de29722c5c7550ea201642c583988e9f1d3c637871c991b058427b4c8582fa06044604c83915622cc5fb4c818fee1fec2144c7f800a0a12037c06f082503f604580fc853f199414f4bfb883a2fec370843c98fb0afc2b08c7b815a13fa5f9c68917e531d6376886898db0a3c1448bf498d7005c008842098d3026c5c64c1197ce0e8c60882c698cf22a446286f6964b2c0c5928afe98c73cb430a8f2e98c32f9c2c780570731317e4658be298bb2f6408d841298b301cc352828298af1e241734ba98aea15cc5d48af49047208c4e64c558b2614f457d4c5197d626c437c4c4f8c0217a437e4b8f971e21e44344a559d220b1474740c794aa031c61c8e08818f031c7104c399c2638547008c391bfd312e14385a298934034442900e8b27164c5f34c458c6223ee1e788fa9887024415e8245187730ec1214c418b16160c5624c3597c6232c17643f997b209fc44f83f8986324fc52d8b2b16122bfa617cbeb07ee22ea615c19b136d309e5ec8475007e03c22c2c58517d53096384870d0501308e5f38057090e0e6205fc9e3192a279203bc06f00ee2e2c05f4c219c3a1b0c60d4c1d9ec640647bb90051f1a2f445994c1b9bda1d745ee8e1d1c3e07fc6ff87589833) (ReplayFast.packedGroup 6 0x2ee43254d7f9e0a2f945f38f190d46350256fc33917cd04ce0ad8132910b2b7c4424d7d97be38040ff86c69af337b45ee8bdf1c0207fc6b04d77819a0bb2346c68d17e935d60af85710bf213da6b9cc210b3e39ba6b8c5c50b5609120dccbdd007e06e2616c575185935be15581909adb3a1c65a4cd382be334a6b5cbe5007e34ca6b3c947144e2eaa6b2ce1d1a21328657b8ca115e52a3e1d38a8e8d271a4c70a470b8d961c2a6b1cf371a2913265f58b990992190a328c6db0ca135863ac85a09abf089c115827e9abb29f435d4821808200fc381470b90421c2a19ac3a70669208e411900e91e31f247c6837717a223c2191ce7b0645356e2d08e4495171ae453eca7d15ed2a265458a890c0d35662d087608f9f3cb479787cf13122fda6abc57515ed33ce6798bea9aab1adc2794d53947203fa6a8cf0f1e4134f65bf8f0d1f123c8469ccf731a6f3cdc68a8f5e9a6327fc68a4d1d96de3472277c4ef16c526de0d089b69a03346c002896499f705641fa4cdf9c26385410a8299100530867228c2096f72ccc8278b7a98970e2c7228e831843393c5a38e5919f530367b98b8497873a0c1c547258b42391472c408381061c925c0c5ff049d2dee8028b13a03218744ef4acd8aea2bea561cac317c914365398a6d0a192b0e3908c0d06e9284e2f5815f0ae62ee427b46d78dae19724dbc9531785261e2b98d0691e31f5459988f10d4d22962ba8d06904714dc29c82829037244c5b78926800f001c2c48be68edf1e243b7477592262c243ba47bb85a204423c1c22d10351cde3c18adf157d0826104871e8d931b7c21e46a996e6208a017c035005d001e0038bdf1a62151429e86a91862341c00386a9127e2f8c5ef859317ba261c5aa86c90f2a232a364cbe317be232c00386a9127e2f7c5f18bdd174e30c42c9898716aa14f42a2854914de34c43c58751173e1e2c61687371a4e0a1c625896d16ea1b2419b479590660bb226fc67909be222a354cbe317be1aa446547378bd613ec68046a98a962f6444e853d1a662f940038d310a8a15245f3803517ba11b40628593176a108469b8a1d100e13ee2f58acc859f28bc49f8a28800f34c41678223000d0fb65c08b7b17ed0e7e210845087270e4439f42cf87261e64063879d1a262f7c6ff8e091842344472487a11cf632cc7ca8be31a6235a45ec854b0a92164c72788cb11ea39741f689371af63a1c4e480c51a7a0c8465a8c4508e611b472283c71e0639642d982cf17ce2f645f18bdf119623d4062854b0a9a01644cd8d310a8a14f42a4848708a2108414b8d0717ca2e7c5ef88cb11ea164c1cf8a5b12262c24417818b158613ec38142cf9e062f947aa8bdf119623d41f680c5139235ec3dd904f173e0684727869f1ed637fc5ee8deb0d861d8c7388e8307163c346578f271a1e1ecc3e08f630f863ddc7c68bd109362f9c1678e3b103a34e44268656859f299432e8ff91e3227fc3c88d151ebe3dcc7c48b7f0d2240143ed87950fd20b3c3f144fb830a0a02167c3250fbe337c4b2400797be13ec00382cf17ce152c5ec889d1a6231142a2853d0a9a15242c98ccf090e26dc2288421052e341c52d8ad1091711b45848b8311421aa43658cbd03b10b3e2a58bd9113a34c42a2853d0a9a152415e8d0712262f9c452858711e6333c24389b708e611c4228842118da054c123824d0c02284a003cbdf17c6232c5ec848b1a6213ec5f182cf1a8a2f742a585450a7a15342a48d43000e2f9a167c59317b2122c698854b09f6151429e854d0a922f9c39b805906b5001e5ef88a50b0e23cc667848708e231b44b98bf50a520b3c15c80591626001a39bc8a50b0e23cc667848708e214a463680eb12e603942f0824889172f64698854b09f62f8c5ef85450a7a15342a4859311a235445f388a50b0e23cc667848708e211442458bdf11a2164c194873706b5122e5ee89b708420a5c6a9848b14de353a6a9cbdd057a31b40a9880b01da09326a8cbd90a9615245f2846d199e2f9a6a7cc25041d1cde34387370e763492561c93d1a7d1e0614086e58dca201227dcbd90189122e1e7848b0841083e468820f190e0dea245cbdf1aa20a5c34386891a9e05545c9872709f61e3c3c08ac3083a2b742458a509aa3177c3c781550e4d353e5688b83083a29443658cbd170e0a026a6c95b129e05f43604325864a0de43ef8d4b8d463c0a6a4c8c118e6156a69ec54b0a92333c5f347bb973e29b44a98d3c87db2e7c3c588a307da1a2441687ba9a7b2f7c4658a6d106234f26a3c471056935165368b9715dd350e30285e10ea51dd63ba8a929a831e443ef4d3f920a29a269ecbdf099a1b845ddcb9f17be2eec6004d3b8d0e256a2a3c175083a1b7c2a34d3983420ca469b855b05e21b4a69bcb9f065206845fd4d3593ea2942699cbe508da0dba698cbeb14da2f8c5194d2f882a14a2660cbeb079e3302221c7870885349e48f8d268df7234c37d4d0597c620c45ad414f829e3412696cbe310521d123cacff91fde31bc80087949a57055c3934d298f0a0b9a360c32917be0a1434386c08f2b406c3ca4d2795ba2afa3ddc2810b461eea692c41d0879348e48f8598946327d451847818f022b7c561480794b6201a68fc7c306ed30fe6ff8d1f17bd0e7e2a585450a7a15241cf8bdf0b2630fc3c58b9f1196068443286e11081)))) (q (q (q (ReplayFast.packedGroup 6 0xb7c60d8d11126e1eb43d784871e322724066869f17ba0a4c6e18d6917be38046bc81ff182616442bf8c211d1233fc65a838b0b663c347928caf0f66343c3e0813514b61ae209acfe502be17ac6c384f71aea15d409a8bdd03fe35a45f38cdd1e063c644e48d7b1c76393c7ca8ded0b26408462d8e7b14ca19744ff87911a2a354c7b28f610f8a3de41bb8f8d17a22ccc35c8af714da0d3c8278ccd13fa11a41e98fec826b2bdc1a78493107a04d2206c5a30d710f4e7aa8b7f0fca3e22144c709051220b41c843818b262f8c35980d303c607245ec8be7103a0a2466e8f031c9e37b454180c70f3a1a843d18d131af60b7c60d8d111c92397473987ad0f5e121c4e48d45209e2e7c7ca80cd1ff21a7c5ee9021070236e47aa840d1fca1ae45388a6f0b4636440d98dc31ad207fc6098e011af21d8c61087671d120e2c7b58cb514ae0f4c806900f152e14e429b8865082a36ea206ca5b0d710e062c98be30d66034c0f181c917b22f9c40e828919ba3c0c6a2904f17ba316c73d838114b61ae21c0c40d1c9e37b454180c70f3a1a843d18d131af60b7c60d8d111c92397473987ad0f5e3a1c65a85b31e323c943d98fe517ce27247ca869f17ba164c810834f127a33342348f550a4a1ae453885a31b22370c6b481ff1c0235e43b18c210ece1e341c5865d1412343c7b18380881b2d4c1c8829302d636446098d8715ee15d468343918b46365a1c0c7c51ed60ddc5024289973e1c2457e85a31b35078e49f8b550e2a1c4c5a98d9683b3232c47a41c997d629b435c41b5879e072209cc0d9082904d621081931a42078c0b18111023e04844b98dbd082904ce4b987bb17e9034e5f382890afe1644609868d14da2fac52d8a7114e61acc5ec8bdd0b2604cc3c180d30d1a29b45398bdd14b62fac5f186b3026a164c53885710aea341a069c2bd1aea341c0af85eb044615d42e9824b048a15c45d2860504aa097c6368093010a118c23f891b149e20f46b588b51b4609fc22c873f062e034c1c081b513ee127a09ac8271ab904ce5f3828918261a345368beb14b629c45398be30d662f645ee8593173e07645f382890afe1644609868d14da2fac52d8a6f14e229cc5f186b317b22f742c9881d02660ad420680c5090e23746ae85a31b5a2bdc1438575026a10840c98155037e04e40e9880483b30af4683898702be17ac2ba85e30ae20a4c41786e70cfa191c1228227123620f413f864f08421cfc18b839113ce1cdc22d893f03b1193e5368beb14b6057c2f582bd0dce20bc3238245044e0a4c609891b107a09fc53985e3048602cc5cf859318b61cfc18b83910622279c39b841d00060a0c3278a6f14e220bc3d2464f85da031416d80688ae332f457b4135890e04d42b8440d903a2e7c5368beb14e235ac37286e9119a168c65e886b1aee229c0b28af70d0621cc43c88e9108a211c6dc8b030c9e1032099cbe3103a2f9c144857f0b22304c3468a6d17d6296c5378a7114e61acc5ec8bdd0b26189c6c280c5090e23741768af705b615d4088811f024225cc0998dbd998a14c42f14d5d828a36f246ec9431b7a32f2144c8dd17ba1a345398a5b14da2fac2f58d070256057c6ba8bd9057a2f7c5388be717c61acc2c98d5d069e24fc65e8dc30446334c2e9828f051205045fa8463199e2f9c62d8ccc949f25cc5274dc3905e1b9c46584cc95f3047457c48dd8d1a29b45f58a5b14e229cc3598bdd0b26237465e8af70aea341a46ecbe3028a209c46e86e69b831e2457e46858456021412246778d0a19da1c9cc131b0e1e0c48d883d1b4609fc1c9845a9b7f02142eb4bbb97be232c5cf8bba8d1b164c35c86b285630ac415389730d1936f646e86e69b770b6c0884db9879e11a44724db7810a2aba191cb9506452b5656a900e95fb1ba457e4975973e1e244ba4db597d6088c6d18d989b6717ac2e84db186221cfa6d7c415022136b616287448107025c0414dab832a36a60c9827e9b4f299432e4cdd867211b466e8da598b6333a411c823201930265cf88cb1811368e1ed8da28df72e7437d4da388422ee43c146b397ba1acc5ec4d9197be2e7c465878b1b2227ea6d0c8cb103a0bb26cfce6f19e936767b58f72983b13443aa46a78faa3cec3538d0f18391b36366838a8e531ca4649870e9b371e246cb4d53864a1f7c5f88d529b3317ac5dc85d09ad7291c16746b397ca1acc2b98d6a9777254c5dd4aa7973e23a420e8aa6926317ac4984d97997a34fc1404d959772341a6c9c5a10ebd151e0bf85469b231b9c6c044f38c3a13ca600cb9f124229bc6004c098f1627ea0dec1bf181206f2175c2eb1a21363e60d8d109b1b1bdc63c87449b173ce468a4d8985b61bda614c71317c11ade3508e6e88cb119422c41279b22049c6c744f389b6146c26986b7078213cc1c14bc19292251c5e045e389fe30a427c4571818a16442bf8c1312e6044416d82d105da2fd4596846311c90ad62b885e308e20b2415a4d8789622ee448d883c9b0b20743d24133823e04840998414900b25cc08847a5984a1e92371c6e31009360e2d186b89b030a040c485de8ca70a6c07f455da01a403c2ae85390a6e194a3c1c1930f050dce169810c806f00dc1b94b13a00a27f43ed8fed1fca17dc589484f97a22ccc4fe4735909e214439a468b919a1a2a40fc69120091dbe40f876e8c97) (ReplayFast.packedGroup 6 0x12a41ec855709d2044c46685e1173e1ba446683dd07b220cc113822310d63444210889f050e0154018839101b61c243718647055e1d1c16282428bc32e7c37483dd079e27ec25485eb0ba61624318834b12aa155c2af8a9907b2340c28a85e10c12108444f805511e633245fa82f11b362aec4f149fb9b4e0bc46ae830b061e0c7418c8cc9009e01542108d2b0f1e219c4fd82af048d369e5cf86e913c6248c6114d9b90ce27ec15382469b230d941a5863108b6121a163cb750edd036e05e80db058d01de04580769b0b248c1cc436589521c440898991119a17ac6c28631069616241b2891d0f2a0f6c2e84d85992a2f922d8c2ed0b6228a26bbc12f00e135d6111858504c617ac2748246997722b465d87449ae720cc46682ec9abb02f406d861692c31d746b289610f05353e2188a689a8707a46d74d3582ba091c05984fc9a07067411381711a550e9605e80db074931a608d8c68895b0bcc62b428b851612b23bec77d0ec9261605e80db1821044e0898bd89283121c681491d85f6250425bc19d04fd044e0898be506ca0d2c3188589096e0f6c4aa8940896f044c5f2846d069618c45da44ad82ba091a1b2c0550959077e31884a9188e155c0cf819d05f634d2089c4b7145e0d2c318899506121624254811312aa10dc2ab8b1106ca24fc4c287308227044c41884b7018a24fc5888a2f069618c44ca83090b1232545cd8487176a015c1b0891d03be1cc22edc5db048e04dc601c13305b2044407580e50489261649f8c0283bf308c5638923017a26145188285053610545d781110dda0b6c0ef4c03962229b45768aff16d62d945638251165226245fb8c83118628da089c4b7145e18c41a583090b1212a408983db07b22554223855716220d94274893f0c42300c38141138bd6088c25b8631069626542c48b11179e24fc64a8ba715fe0b941698487018a36fc61186c50226350a601c0551805350e05a827f033e139a25bc5891a861724318834b12aa155c27483650b5e17341ec83cf132a35146678c23017a0c2c186831b063212dc210805101de03b41224d479a221dba6a1c6310696116c2434d35913e1092653c6f3194e1bc2089c11b022534863a28c790ded04d66bc81349a3b39bc3c64d159286360a43fc87f18fe0aba689ca7315e534465cf8dc09a1f01cc1414d0b807e11b407a4cff92e62fd4168811883a7074c0884b9997d620c45cc8ce699372f646b48c9a99ef3cec3dd4cef99b21a8446e4007800e034a65cc8dd0ec61a8466c48a599422bcc57b8a73114929f653e8af297e72fcc5ef4cb78aea15a44bdc97b0e0532d651282ec83c32f7c3c581a110ca21b40e781e097832f046504cb3925e28e434949cf997a124c14b86d4867b03fc14c8c62806f2f9419e8036928b1ba44f445f981fe25145ca4229857a273a0f0cac50452078414243c18bf2351a1c1c3c1070532be49f8af699331e145964c958e2235aa642c43115d90806465881d040131565c18c218d9e34d260dcf8907d12ed60628bb490eb295c792477f80b2105a329c65318c508be11785d68bcb0b1407d42c985921792100c77f10ea0802437ccb710cd217e63b886e90b3217c42c8280981f210442f8ac49757297c69f4b5d8e2a1c4c596885f1217242c534489d97ca0d0444e4b47819a317242dc81d11d2216a5a0c60116de17421efc78b04510e3e1c783de871b2f8c40e88cb071908064378c7704012cf65a38bc2954f0ce45da4a8b85be1d62533cf3b0f3929967b587e294c300fc23680f2949f299c41687690ef60b9a1c2c3851a152856781897e940b013403849ff9c76390c3af8d7293ef3de47c6497f8cc2362c78c879092fb0a5c596493b8c0217a45284919894617ac59e48dd9c761b1c66c8cfd1b4d22e65178c91116b31cc3a148a19ace2f7a2f0c6030bc2174a43cccb905462852413ce651cce195467b46938d26384a401ce131006385240dc6650b01201649d816d181d1eb60a4816b16810f1e3d683c68f8332cc1e347af8f5a1eba269ccb30f5d0f0626983c0871f134c1c747bb9a1e1f023d2cd0f1ec91e766878f6286670ccc68940c7818e344a3c6ce8919691e0e70f8d1085630ac45ec476f8f4a2f8a3b3cd8517c51cde6a78be281ef0b1407b470b9a3a2fa2345c68b17c5083e1078be28d67206c5f4468d9a862faa341c97d17c919760c18c848c9f2f9c1788057073915c64a38baa894b05245ae447f80422462206c2c511710f4e4cf870a872712c43c142b58c4e0ad21c0ca610edd00be061802e865b15d462a41e3992a2f8a0e4c4a512fd07164168a610f1215f20a0c059065901ee03d8cee826b3264610404b807204740fd804b00e1034e0698bdd0b261acc4a181c902be17ac54540d397ce04d42c98be30d66034c0e48bd917ba1034384814117ce04d42c98be30d66034c0f180cd03922f645ee82930e12121c1c086b914e607142bf8c130b220e4c2948627023e04844b98cc50716178a0e2c59317c6034c0d981c517be2e7c465878b034221c443a8aa68283121c15e82230d7229cc52d8a6d1a0e35d409585eb19a6174c147814104be0954527438b8a6214cc20a43818b26296c35c428988d2228209ac6b30b2610342c98be30d66034c0f181c917b22f9c1448cdd1e0637b454180c70f3a344c1c08e3b1c8e1e847278e5d1af6)) (q (ReplayFast.packedGroup 6 0x52c456831d02361bdc5ad82db09cd052e062848700ae162425486310aae2a645d9814b0bd6118c1ec83db018a157c2548249173e17ac23183d907ba03142af85bb1abe014407780ed01d204445d782db05a20b64376896f10a6279c158824309b22ce2124c365018a03bc07680e9049204445d782db05b21bb4158885286cb030c13f815709f2091c09d8c02863b015c6c48110829714a4111814b01d2030c2104209841222b46904209847a03343868631063a17ac38485890952155c2b08be50aea13b41c882971a221084111828b00aa00c469082c5041201dc274872d06c913b6318831a89d30bc4245c39d087303541cc4365976610e218ec5eb095218c41ee8995081e1764688423d8c6213a20fec25f049104de3188bd9026e1ddc2c484a9161622b445b870517060c7411e831d026e1a0457887130c7a122c09b88ad0eee12a458588b70e3a2e0c4898a9303fa0c745178681033a067c47c89910eaa0e941b28c2e89172f946d3423d8aae15845f28913145e19e449f8731091623e411e8b690d9e216a245ca930c7a1c4c3a2431d826e22b43bb858909522c2c45b871d0e0a2e0c3e88c4509d2155c2b08be50cf20c6c66783dd0eda1ac424586cb03fa18f43ba413794b62c2c3188136861b248c1cc42cd85b60c32128c6ed157504de3aa82cd026e094418e44e992aa0c6c5ec43659abe00040e28b2c863b1d1451385e084a30b3412881368187030c391425197b20b1402b85eb0952162424380c506ca155c2b084ed17ca244c517893f07320c744bd8aff04a2123c0288ac701aa26241df86e312262f64113842113862ca44c888b31156320c33284e88dc7174403984210506058c695436597b2031424388ab1166015c25480190b12067c4aa8da71a0608e45da89c317ca11cc4898ba30dc633241b28a1d0c9e10a44c6831c826f2e1c24380570bd612a42c482c517b22eac18d8ccf018a255423184711532155c2768b150ea62abc125813701ca2f5a5c3cbd9090e015c2f584a90b120c6c66780c50dee255416d8a990aae044427680eb01ca2eac1228b1597b211c41ec8955018a121c02b85eb1abe014407680e9176e04445d782db05b21bb41588852859b18c4690875517b217ac2548589059a155c276856117ca1ba45c38709132e35cc58a4b87859a2e1a5d5c5eb09522eaa166c5eb0952255464585d10bb200041668d72975708242ec4b878b1212a42ab84ed17b217ac0e28bab197a1d4c5c382631a8d322e254819f12aa322a6e2c4211281215638888549b832f6415e8a609b7b14943e14dbb8a2a3fe26dbc46d08422ed26d3c46d12aa2ed205cc3a7075a02e26c8c8cd1b212b2e2ff83b718d91956615827e854f399473386551a360a9c1db8aca9b3701a427348939166224a6c8c82f05d9114e44f8452975720cc3b78993127a2eaa6bac811193e0a1243ccdb717b102e605c88789a731b3c42d48d591aa2f92691c8c30cc9340e5f58317191533264c88b7913e633b2362c2d30d89297e305848d0085242e52f890a994f25b431d40f186d20dac07848b5858a22d2648c7f90e3d16de4f985b69917357c6d94bd782220b6409948df973e28c224ccbe509321cc446f859c9767248c611483d883a348c142449d96ea2bf2166cd11184908262c4834b12aa155c2af8a9907b217ac45b8bd704461274346860b0842227c02a872311e6123c63682cd12de20d417980e304111db61ec8297113e0a5c3b6842100aa20f45d98722889f2fac414844e976f03bc5db480797c2201a61dcbeb10522dcc65340778bfe01dc141426b84b609ac1254bf9972e190a5ebc21f02952ede076824284df2fac4188bd6825f17fc0978c6c84c709bc13182469577248c05f4a3b840a0a0a449ca3b112516de4f7841d0cf616da48ecb7f1a723e2245acc3b155d224e5b58700906b2fd463682b904911f760568242803300645f58831132a18fa3c0cd89021912de07580aa8927138c80a43f18e262eda1d2c55b083a22d21b0cb9717f10d76207878086b3067c25b40198696006218ec89317c900663188018861b1e3c3ee82e8855b0b9c2be816109f9059e45686f682270d641ae8a1081b70d841b38a1081730ab41548282803317ac25481130b1200646238557033e247411589550ba100665f28019145e036c1f880b917ca015c1848589090e0e94588830b02ce0c341cc40db97b212a45f28019145e17ac08985d1106a08ac02b83090b12121c06280db016a0e6206dcbe504fe124c588819f1762014200cc0db02262f642c48057090e0e94254831b036a333c05c895506162a642ab830f09ae006418e8abb08c611c44aa83db018a17ac25489191a06108402880e902222ebc16c80a300d601b4099860309292aee18c839882cf12cc5ec8be512aa111c213893f0e06123c0288a11084210541138166910f089c443496192c227ac6b249fb9906216646186f68dc7071438985ad0bc116de2db863a8c8f219c4348c8a8c4308ac03f45e1932207145ae45b18e2a1c4c42c44e996f232421b2c99117ca031405f86ed021a0b6c2d8431b869623ba06dc0db17b10c3618c830d0635077e5f08a2881b7162425483650c620d2c6c889550aae13a41ed83d907ba077c5f2811301b618846ba82870dc626e41c840db8b120d941a586310bd6077c5f28d9112aa) (ReplayFast.packedGroup 6 0x92e1118c6d04952a861bd8c8705d929765ee82bd02be08a461981b687930f2457b42cd859a293661981ea949311a46664a3d96162c245ee8a3b807e2f92519cbe9060a1e6c5564a0d819a283239fc73f1b1d09be5f589a704de328c5194a0197a609fa117c087045d27fe491839893f32f942b08cd493bf36747c749d78c0217bc37e49d196122bd24e1cdff17be2f746f586c31ac1045e08b81110dda0bc45cd89a713c526264c48243015e027c524457994e22cac2bc49c193f228045fb476d94b61db23f6cbe517ce26141d3867e8e3b2cac5368ab0883720e420d447d85060c0423e46b78d6e27fa279c71d1785124e6aa84f30fda124c28d498d85f60afa0f3c2e305e6079c4c682ae862330441ce804d00a60a0c188827e935f0b4c634498d800616a24c4c095014a29224c1c01917cd260613f897b85fa13da4b0c28307ea0c4c60843b1876231b24aac2bd17f925460468a528cab1b7432a49458ac611ea23fc08714a50b2e16d82ca853b2dc44a2429588fe0a5414e8bf4928b269c52e4939986a2f7a07dc0cd17b20af405580fb0505234e46288d30cc90ade15b824a926f164c2c18589157a1e1c5ef485b8f0e241a413c2bd0bfe01dc0ac82468fa3057c30c44f39ff23fbc8008c6f203613ca362cbdf0b12015c3624775858a22b46138bdc87372f9c2c982e5073231341cd43c9994a2bd2177c3c913020bba3b6cb2b15f51d565f48b2f08011cfe3cc8bdf1c0238244b047399c86397c49b4451819a1142398c305081111be51e846e8e4715d458881be83772f7469082c517b200fc0dd471d998e1e647048d651c8a1a6435b84d88dff18744ef46e38c62190a36cc46917691b365858af48d8f072c0e88a50826b04d43c6437395aa40320eac09d06e506f60de8bdc83a707540e946b1810a0c5a340c303102519b66bd89c914d5128625085211255199e5f3839b18a60e82239c47317b118a640e82ec842b291c4a2420d9c26385410a8bdd0d862f7c1068a3a8be71bb439c810c8bc32fac4188aa08bb720c437c458197d6269c31f455f863a20c2295cbeb172e32b2114c22917b9148e5ee82bd13a113b61e78c5089d335a45ec8d7b13922372273c83316b5136666387991c1235943ac85a113fe38ec36386cd19fa33d224cc01b003a007c333448f90660bb221cc67b149910d644685690aad00661a580188793240c4c182ee8783057429184f8876b17cc24a439182c222d21b2c28b00ed0cc62af862905860f0218bc15f15a5006600c8beb14da1b62150c82707620a9a061cbeb08622fe200ccbd90032030c40e42498c620c6a11ac111029610520f2c157048d030e0f286310542162425485570ac22f9449f8a2f0aea121c2f58057003220cc41885d101860a1c38a867908420b0437f814b073a34ac0ab83bf02c6343a0f2c2a1095233745f28b11090e18c406286d3062e17ac02b8019106627644178cbd049200644178be50c62276465e858909522c4424380c50da622dc1ee889711aa0e445d98187046a237c0f242498582030c143867908421bfc695815702c601cc28483bf0769030e4178be513b232f41ee824916ea030c21041e583ca0a12193c40f07210c5e2f58019106612a431885d110610a864aa8019095217ac15042b193223462150c8330c621744418401980322f6212cc52b0a6225ca04bc4150506025c5c6423d98f613da061c9051762030a0fec15d09ee13e4299896e80a3014413f414b88722b1a09dc43118ad04de26c813b048d01fe162831c80a3357c06080828033052c09b8019115a01442548631029604dc00c8681115a162424380570dee0b6c08786ed143e25542f589af1b0a02fa028c4a90c6222dc2c485570ac215d45f28a2f127e235424380570e8a1bdc5128a1f05b6043c3768d25064e254421a4019803204dc03f814b018a121c02b81fd084e0f3c1ee86310b1212a42ab856117ca15d445b80c50e261c54124842100620144247823d1845092614b8390847b248c5f2893f145e1c0c48286ad143e16044fa89ef13e627044df82a112462f9449f8a2f018a121c02b82c5047a1264189829b05061054124423d8e262e7c5aa893904b208f2150c8d503ca107a124c9d7175d08f65948c82803318c40a58bb508c61624254807f0aae15845f2855f153217ac062848700ae04dc4c88249026e18c40a58bb50b1201fc25485eb018a121c02b8019135e07f41118991018a121c50f823d1abe01440748baf04a2308a124c5d10bb6058412489910e261c5416e8c570721092617682cf1556232c1248d4283fb0bb416d88cb1b3501fe0a585eb018a121c3188057026e12a400c8589033e06744aa8da7176a2f94231899103fa0a8450f84a9033e26443188955176a17ac062848700ae16244d7823d06b2357c03f86ed1b0a02fa150c9af16be0b0417688b311560b6c467810f022201a408e80e505621bb44c88be50456357c051873f062e02a41888a3113c6279419882830c9e199414d861505420f22158c0ab082a0b3c124c64f01aa308a0fec0c505a614a4111810f01ca03ac0fe866c847b287c2f580c5090e015c000873f062e2cb418889e30f121bb40868baf05b60394075841510da05741558242841329dc173414b8d1604de5ec8631047a04dc00c814b04122334176414b80ae0c6c6678487018a))) (q (q (ReplayFast.packedGroup 6 0x3c64792439f92363272190ce051af60b7c6c7839f17b235ec62589c906410e7e6f68e051af60b7c6c78c4b17ba07fc64d85a084db121c062839e84cf099c136810c9c0f015c2c483989c0b331c6c78c4b1af220cc11188a29c07121c6fb83d90ca91d66663875897272e4c3a14dfd879e37ba6fdc8db04912e4e1848b929bf3189c3168bf4873f246c441839e89c3015c243810e89af135c27081bc959b2cac56648ef869e24fc4778be69bef0d4c22d4df59c1235926f9ce7b1ad937c65398b2b15fd312e1118e7b1895130e261900c9a172f842d18dca8b1b2fa42c6846f1a1537be48d8a48895b117c2564de98046009400f85e9194d1af607a869d0d79184e04986129bcf0d2c19c8be51bcb29b435d43b5972e26545b14143828631b41da4de397c623442ca4de197d226442c6474797c623343a34ddf9cba39ca6eec63d0d99274649f89d09bb7230c4534adb997a33c20f9cc9f15b5058e0b181f29ba338045ef8bdd1bda37421e9c3d307022f826eccb0b15f5375e2c9858915f51b2620e86c905091bd637a8bea9bab15d42b48afa862b2f9c18a8c60844b1ba4523822491d30a1447486e110e1201e595880695a32f7c0b8858f05d116465688bde808716440214d99874e36625cecbe71e3203fc3dc48d7927e2c241e44165973a235c594816496e32dc45f54bff8b262ffa6e9c9c11f0137460ff84d89b9f2cac56840998132070a5d8cbe706722ec26e6cbdd02be06e26e5cb2b15e537265b28c8281632c440584d279a4e0a124fcc2e5073922e65f283050e4227e445c4dc78aea158457d4dbf97ca11d401f880c9b6f15842c485569b6710c437a4da78b46315a6d0c2f71b61366e0c0817d03062e7c41e4999932a26640ed4443904a29c42214d4f8966353a54ac9b10c620c6c5ec461b97b20b14456861b01e512ae54a8be50ac200d404684aa9b330bfc1ba4d9782ae005c6af85eb00e52dde4658b769017202c5ee4d91804600945f3833b07ea0c4c2c18c10839f21b40e788649b1314647fc463782fa05d45ee896d0c762f6433d86368d0f2f7c34387f9082d2a8e4ca8aa317d136165378c2a816324fc1e4405d816201726b9c94712922fe26b5cbe3119a059a6b0c223048d059e40e816695b7204456d820c9343024c04889a10cf9028605081ea953729b45958afa8d7b2a6c35e886287170e2c4b94b7194c62dc2377c6ef000623b26a7c5691a9d24d65ef84cd0dc22e7c3c5893503420a14420891f1591353e19d89d49a8f2e7c0f04d4588f609fa5b8cb710de134fe2348530962b121458a4d2b868210d2694c4bf084134963c48c57109621b2690c1f702b6070a68cc2fd0c311bf630085ab0df92a7e54f8ff89a171d0404980f29a072f7c595832899fb03145084ced86722f9a255c4ab0c3d32264198cec8deb2e5c37a8c890df133d62f9886894cb29947c54ced8b961be266ac63119930d2c64e4cbb85b62a82655c8331052259a653c4a3162b0a0c2908b1499470b7449446c780322f722cecbe90b1a1b1c2ce4c9d879e1b624a8c0dd021213d2298cbd9082a25441414495851e14c424a4967857a259a64acbdd02b607dc0de4a5597d6131c31f49c3998e270a50cca1914aa2f721e0ccab188e0f0260cc5930b062bca0edcdb317d507460ed81d110cd0dbe60c830906dd30de140868911352a060a38a8086670ccc70980c7150637b46f58c371c292c7e2ba8b1e8e33033438c41bb83762f8a2dbc5b717b90c461888be692af255c4868959194d18a6466862890b7051c42d4c8b867236da1d2c3a517d12d764c88b5c94b3103c6cb47cb84461f2a09dc147027513ce52c84f291ab23545ee4c879b322faa63dc16b1a9d13564c88d6a841320e4104413789aa04da62acd9117c511e66858bd8859311e41644a6194c22f62610cc2117d12cc662a8be88df72cc437d4c6f9b422f8a615c9931a7d2d7e4ca8d44963b33b45f44173897608b40b946f197d61bf464e86f095432a845f1422f87ae08ba4ffc34f13fd217e42f886c8be70b6c2f94893963a224a186c2f1061923f65af8be291070d3447e487f910621fa4d9cd2117c508861108dbe86a30d44615491992322faa372c9970dc920160a488048f5b26cc3d648ed91da3dfa37ac6f517d516960a4816d17d62e5c2d24c67803e006c1064c45804a0084106480b807e202a61fc03f102922e62ba83c891232c8c4484669902606f20dfc8b917d1011e27e8047037d13be33484ee985f319c5f146638cc610525d2c4d11549205640a8bdc969b20cc3008b4d0ba119365d2864c87d30fa47c48f8b0d3e3d5c3f14c1392da105a601cb270cc9176e2ed8bea97fb32ec5f14bf999762f8a5ebcc0b07d12f4e14d86ee938730fc4e14bb187ea0e8a5d5c0c517b10e8e5f383a118260e8a5d1cb9713d922ee5f58d5f11752e1e5ec804506c92da62fe82fd0fa12a063c3885b15022b1259dc34b14912ce63188b2f895222da40cc8190c752c5618185e291db3e0420c88ec92ef065c5ee4047808e25da03ecbe700fa02541fa831095ab2fa4182880e95a72f9c1a58ad2958f28840228ac68f4f2f7c3c28d290f4e1d42569c589184501a6243805700d12b1e03d82428ef72fa4234808707fd1d963bd8764957715a459d4ab1a042269c5f3834b132a2fa44d88bd908d23332556c9911929) (ReplayFast.packedGroup 6 0xf3c2d58a3317c9016e17d805a81432ee44044083819a00340098015052602840da83db01060d3c2128be5139d020e0da80a10026003406682e101062fa410480a1036a0f6c18d8be6841300540068a6d12522f742f58d5f04110b865f28ced084908d61a08424836b00540068d5f010a06d41ed85d683cf015c0ea41b5943e03345f381b50dda0f6c31041b585261c54218808317d226545768601172e2bbc3408bdd16d620c400a800d1abe26b40f6843d165a2f7c3c484ad00321184434887d020603ee46786648107079c2168087001a004c1fb80a105260054066822f0d3610cc17881b5148a28fc50780830866028417881b517ce2e5c4d3822f106217a45368aed0e2a1a6c0f3842d0526033414e84a901f60bc40da8b5f0bd2021c006801307ee131c18483ff08ea2f9453689a715da2db45b3883109ad03ee596878902760b844258c74810718846af80830dda38745ef8be7172e269c2f48a6d15da1c5406680fb17ce015c2c4883114da1e2409d846110d2058417982db12aa0aac11a811117ba15042a88415038a38d207dcb2d1242131c4f38309139609a411b83ff080211d450182e317ca03ec70f8bdd1622320c46a86630abd135e70f84291152230c37b4433801a004c1fb80cd08661bb4310443381420334219822f03da2f7c5cb81e7085a269c4f1892315a510ce6dc8be685c320c4536813b137234940b08bdd05b6232c2b18b8d17be13dc27e811b032e0c0c02e84d683cf29b4043800d00260fdc0508293172e03341a788fb17ce269c49f8a1b17c2116c5f2883905c208bc23a85e916c61bb4219843d0f1204ec4e3886903ce1d52216ca6d001a004c1fb8b97019a20c42e38b5f132a0ed430089c70c421a04376842d17ba279c178892915e6248c1cd8be48b8f08bc4188a6d010e003400983f705262e5c06685c70e2a269c57685e90a362f74337800d00260fdc2f483090ef519be263828115e604ec5f382e50d02121c337469b819a1c446dc8be68d0300540068d5f0d6119be3c48d25109633d22e3c0a1019a36e45f345b7869e29245f3447b8e522f92104cb5f0d6102863188a6d0b56170c009800d019a02845ee820916be2fa4043851b069e16dc5f2893f0d362f9c24342098c6229b40508bdd0b862e5c06686210dda11ec05085c3069e289c1048be908d233345f3447b9b9624a45798bdf17ca164c5f3846d06722a9c23d82f1143e11622dbcbe908ea0c141ff451b97d224a45f284750cdd11ee05f8bb284132f742e180cd0c421bb45cb8209144e2f9c66e420997ca224c4ca834f0c6229b45ee81030b56171414986bb19ca2c4465e8bdf0b262ca441c877d08f6265445588790cca05844f38ab3041111ee2db8bb313cd040e58286b4814316ac2e286b116be18c42d585c10b8617140668be90ef611a4170830517ca02841a7893f08b22f9c24340a197d2021c234840300da1dec1818a6d060a2f9435d8bdf1026004c00a847f0526040c0a38adb15e62bd42c98575082a02842e3410394da2fa43bd830517ca1aec4b3882906120a4c26382811b062bd467885930aea040c27e81610275040e5f4808708d2100c036877b06062f7c4098013002a11fc050c1050206028420a446797ba05540c9847b0d0206f20cacbdd0bd232540ca8bb91301115e313846708ad136e0598246824f3f947f6900712d61f6c30e84db0706355428d84930fd21f8c3ef87911972049c4118283202a25bc80044939fca3fb44b5861d09b6124c1c1496f9ff2128c2e742d185a20b644b7487f855605f40028ae910fd38de4b6858a808f38cc0234c0b8fca302a540c16d10722a045b14c2b869e0cec36e8be5052e30ac1404e35855a38ce06f84f698f714b41c54c3f858a05843db8c3e922f2f7c1698916913b0c24489889c898f05b42638c7a9c632f744b688ad12e20a1433d846b0c7605842ba84f69bb7010401f87049b531ba452389e294cb3d5c3f28a6488ff2f6444f847e811317ac5ee8d0702be0bf46af8073048a011c0448da88e0f20744548dda8d9f1b3c43b89f50e0d33f667e8bd89c5f07fc5ef48e197ca32f44704aaf812232a222fc45f01222abc5ad4e2d93622faa6c5cd8b1e321e425dac46d1769340666c8ad598ce327c6804aa797d211d456a445b954e17142e6834f17b2116c2434e2b9066088c6884bab8b26308a553c5cd0b8a24fc5f28bab17b211b45534e2982d605140a88be3165a2dda509c0151425389e1158d5f14270bec5094e258b52000c4bc4e2382c213e268bcbe316ea1a2a25fc4bf1a2d30fe61f8bdc9c4303341764e1f96462c0c57f4e1d8dda02740f6445f8f0a117a511c34f14461162504cf191411293652682e89c373c645f385a10f72352c2d94a0994ae282270cc301050528267928a0893f30cb44fc473d8e761cf42ef4e17823a013408c4e1587660ec25edcbdb17c9384e61180d5073938462368339199d383e5f38487062903f608d80fc9c1b2f9c569834b090e015c06a85088d3b2f9401f856908da0d0434e4e0b97be37fc3618df49c0b1ce46b645d58baa31942484b998c0217bc5cc49c393861d826e9c059073935be5958afe8cd71e3c33585de98971fd44c18416935324844d44bd397a623b2443cdd31efd12ee25d88868f6707dc0ac8d6e88a711a422947538bd6128c3a945a18f66)) (q (ReplayFast.packedGroup 6 0x58457c84f909ee158c5ee84f11ac217fc29b8107085909065468be7052e1b7418b82f1134e0c24254863113ce24dc37684330dda2a345f382970dba0c5c1788309095218c41a98c6b096a0ff45f38937062e0bc40da8b6516d62f7c3e8885b0f0e2b045ee8161157a090464084f9085214e4462877f02710ff6583857917be015c2848baf021e017c094811f07f90d4e1ac835317bd10ce2ab85751ade2bfc5ef82e5175e052c0878121023e0ff420a442d9882185a202ce0717cd0ff616c81fc8713251432a4353911a2ae45ee4139822a04e41cc413b94360b8438987150862016c2548be70c62020c4b4813b00020d0c6b78bde8277016c38987150862269c1848b97165a13445528317151a0afc0b0813a86870cec1ac8db685c31c4c38a8431134e0c2402d84a917ce18c40418b97019a2f942b0833b0cfe0eb41d3834305e220c4552831705c22a3415f8c7d02c210541a980011242279c376811500a60e2413f80810aad0d4e596813a86872f9c5f2830900b60cec2b0867f075a269c38a871301062e5c1a182e110610d0e5cb89a717ca1c4c38a843106122e8c4908b2d09a22a9418b8a8d057e058409d42e197ca1584218830909522a9418b89bf151a2fa423a82e0868309fc6358a0085c32fa45f28c7d19ae12ac4bc83fc839b22cc455866513822fa423483cf0f3610120e3c2f1143e11b41a08454837b066446d8df6836b22dc363416586a612a41cf88b70d8e2fa208bc0910bde022202dc05b17cd010e16c848d008502261138ad680b706d453680cd00b6022402d8a6d036a0d0c08b8bdd15c62c245f28cdd16ba28345f4408995ea0d3c0e38c2919ba121c5f280a1197a11cc23481b10e15016e53681b50686045c0b28083011229b402d81b506862c8c594859302ca015c5cb80cd069e116c0e38c2919ba121c5d98be51c26028465e8469107606cc5f4831716c6279c5af8b6b0cca0b8c18e8529112a080c429408995ea17ac0448b2d000224843d6805717ba15d42f583091106361c6a2408980b633747818be502ca015c08b8bdd0106361c7ca8575165640847b580cd037a2fa45af8d69011106f602b8bdd1b0e37f46dc819302aa119c2e28d09037a073403440899af60b7c3cc80c71b1e39246bc8e450d1e002c3d087af139238045ee81ff1bda1a6435b878d1c36220c24385751fca3c6402b8e3b1ba20af44a58a5d1a0e35f47868a091cf6037c01c8cef0f7602244bf879117d23d543d28f5f0d3e3ddc3e28f731f1a0ddc7c48bd116fe2ccc7f690070fb6124c3f487e31aa6393c1338364822f045c0da8a6d0d9a30a466e8be50bd610b208bc1b514da2e5c08b857515ea30a466e8be5197a10b441d8316822f20c453681b506862e5c18b8a6d0106045c2e085c9096212bc170894101622ed45f24117836a29b40418117069e24a45f28cdd09122cb449087ad061213ea08bcb290b2629b408181b500b6059402b8b97019a10cc2c98057019a1c4c38a8be1165a02c4263892117ca1fb4184867f047a0fd420a811705b61bdc1628b46886733742438bb317ca384c050892908d2116c65e81c717d206cc5b18b5f16ca278c4f382e3047e320c18e442d836a071c22d834f14da016c1a18b290b26040c0b28057172e03340588cbd107606cc2438bb316c6278c4f38e13014208fc134846919062fa42af8b5f05c5109665e8928876b12c427d43438d722bcc5f28c2919b90c5e3008c4f076a2fa2170c34f09120a764948be4836b05945368083028e054414b883906862bd42ba81b514da0d0c57a857505c2164c14b816d02a2051c0b28083183a0a742e285cd12360c5c6518bb517c90c5e5ee842518450a765368839076a18040b68147183a2d7c1a18af50aea0a5c0a881650106033418b829d09122f940588bdd14ba00cc13f80b71b290a76066808300b605940a38151052e0d0c5368af50aea2d7c0b68c1d10720ed4300831716ca26541708b231652164c02b8b97143e121c5d989e31746384c37689ef175e1e04641841517ba361c69a41b597d237f42f481b5053a10b414b891a885b10b414b8673086510b65ee8ca3085a082460b808d1772187a0dacbe9052e17a448d8a6d15ea15d414b8151028e118467881b488c32fa4048842d17ba259c33984250b961734415443384fe2ee44bd816118ad10b65f48ca30a3608241fb44258ce609fc05a8d94862f3374243891b17ca02846518bdd14ba03b418b434385c2164c41c829700b6059402b8a6d01062e5c066834f08b60d0c5138cdc86872f9449f8dfd090e2fa470980a116be0ed430082e30abe14a45d788950dda0c6e3c4886485c7105407284b685c305440a38a6d1b062bcc5f28a2719b908265f283050d0506d65f2816d028e30745858a3d17d22f7423a880c82cb29b45ef8dcb0d762f945138cdc80b72f9c388805b17ca3372050c4590b86115202dc70d0e12016c1408327197a2fa426383cf08d20c24407405b8e2229b40418b97052e016c35c86bb0b262f7c5f387330e5a37f448d8be9176602fa02dc2970e22020c5cb80cd17ca0d0c0da8be508da0a5c1a188391a2229b44ca8b5f1c560ed43008b6b051626cc162806f00b62f942368297068605942b98dc7188e2f9c5ee8b2307ea22ac52086650842028413f405b8d7a00d4210827f1772016a0dacbe911f6) (ReplayFast.packedGroup 6 0x160c3c58831095203340b6885b038a0ab41a081610a1e105415f81131821052e6dc8ccf17d211cc0da8a6d02e606c43228909029505ce5f38631095233745f28b111b722fa40da8ccf08e6232c4188b2b06fe29643d384a681df2cac077416597ba158c45b8b2b06b606843a8818902821a5c2b281650e26269c55286f70862081c13989b7081a2754428888d0002241a0b2c4a90c6222dc7018dfb02aa05cc53689b68297340c20e4143965a2f8453440ef91961e2c418813917ce016c3188b97019a052c465878b00b612a45f3863101062e5c06681b517d223ec3898715134e32142188ac507be09940a180ee829726dc1ad8b4b16a229d453b8189154a2cb40d88db9199e11cc303413b8272016c2548be70c62020c5cb8dc303da20c43c588cb0dc2195c09d8715134e321413881650296050c0be419d875e18e20a1c9a7095218c438e8b2b17ca0c1417d8be906862dac0a189f10ea232041b0417d91961e2c5f38bdd116e2cac1ad81a10ea2050410586970dee159442382730819052e041805b17ce04e409d8165134e1c546e18c850c0210c40f686e111961e2c41884a90c622e5c0a5805b027204ec5cb89a70e2a370c6428601086207b437080ef123e05f448f878b106212a40b6885b038a058427c8add16562b220bec7ad1659052e5ee88b7165624d44db838918d612d2077c08300b62f9c4d38715190a180421888cb0f1620c425480cd02862fa40a5817d02da0a5c42d84f10efa07140b0828509f20afc27b845f012203bc5f2857508b61ffc0d5417d8e2a2cb44d4871317c1059638a834f0dba131c4be414b8f1625b44658b2b0ea1050e4b68431095218c461581b516561d4209dcb971062195c0f686ed0dc2232c3c5813900b612a45f38631019a36e41248a9506962fa42d78c6b0b9a06d409d8cdd17ca121c6dc8be90da6333c0c1817d000a0e94171811510fe014c12381571b8904ee09d834b03da1b8425486310ac637ec59589d514da2eea09dc4a906962fa40da8bdd12da2cac3a8413980b612a45f3863101060334184813b1b72092454a8cdd0696121c5f485af18d62f94489890d036a0e245ef8bdd0272248c0b2805f03da1e2c46586e11c6d04e65f3813b00b618c40668db917d22a545cb81430366020c02d8be709520c2409d824918d633745f28631019a36e45f489130b5e0e245ee834b036a2f7c4868905152a2c440a5805b0c622f9c09d80cd1b722fa454a88df00b62f9c09d82490b5e0c2466e8be50c6203346dc8be9122612a40b084f709f20d2c0da8bdf165606cc376808318d60e245ee890d120a17342438e3105e614f45d380b3027206344ab8059112a19220a5c14b12da237a0a1c9e7137e29b4576405f97ce18c41a58ccf08e223cc12485bd0952002402f814309f61564636416597d22dcc6108e3082872f9c12485af00be055c6b0400985ae002202fcbe7049217342d7828b0c620d2c667847111e631ac2de84871b8a0acc02985870af614a4333838b12e6017c0a1414b883626f438f413b80b62e5c06687130e2a10c4170813b0296059449089ad03e220143768be90bd22f9c5ef8057061212a42438115021e048408f811d02360b640fe8e0d050505965f3805b02962f7c3188083165a0a5c0b240ef97d2024436e8c6b0b9a0fdc1ac8247195200c45e6807b01de28d20a5cb97134e04ec17087130e2a10c4184805b095207d40a587130e2a10c402d8083172e08dc0b6883910b60c5c0b0863117ce269c0ce839f17d108de02d863101062f9c0a587130e2a10c45968921100a0e7c5f441f59746248459684d110b60c5c0b08a9109ee158c55c8bdc833b0c1c4df8ba482971c4c38a843100b62f9c3188297165a24844028cc917d104ee17087130e2a10c44d3830900b612a45f38083027609044ed8237029630ac36e8c5306922fa414b85e90b620e240ce8ab917b906765ee89a713b60a5c2d889dd1436283c17887130e2a10c402d84a917ce2e5c0668bdf0d8a06744188aed04d207d451f8a4505b61bdc2658c830cf62c5c4c586ac83eb2f7c02b82e91a862b44338878f09f214dc2bb414b848204ec50d8a0f147e291417882e10e261c5421889a70612016c2548be70c62020c066814b0482276c0fa8be705c21c4c38a8431134e0c2402d84a901060d4c14b8b2d0b6220145f485e907122ae45ee43538e261c54218805b17ce020c32a8ab917b9052e5ef8b3900ae16240da850902962f745f48b110bd20ff40008c6b165a1344583877d06a50ff65ef858900ae0d6470f8d4305b62bb451b826919050d4e50185a90c2a19ec35643418e261c542188b97165a1344278831705a3088c14541f58e261c5421889a70612016c2548be7172e000463584b5165a1344560885b154a0c5c54281f502c226fc27c8be9160e14e471242b397ce0e6402983408483286c17882e10e261c5421889a70612016c2548be701062e5c0668241143628fc52282f105c21c4c38a8431134e0c2402d8083172e0334000892103e220144f382b300b6020c5f386dd0952150427d42b397ce12a41848be90bd20e245ee86ed0c620acc5f384a906122fa42f4838915722f72159cbdf00ae16241ac8baf0be6043c2ab8e1f02420b441598c83146d090659684d1052e2a9418b86dd151a090449189e1080a2f7c42d878703da))))) (q (q (q (ReplayFast.packedGroup 6 0x38ec2e146bf9322156a1a2cbd914220d1420a443997ba2c6c3b9896d08720a1235bcbe30b022fac41846839fca1a0c3f28b7f1f1e3fb4427452b94e614aa35ac6871079083e5f18711041d1ace048875a80ef008c010801b058a22b403b8bd88b5708dc71d873889973c34265427d80b216aa13bc27704fa04320cbc2bd02be158c0cb8b428d63315c14045e58bca1bda2dbc5b717d11ab65ee88ad12e11aa623984548d373c3c33046998ac6341a341cc0b14c919ce6cc8be48ce302cc3ee40ef90d62d3c07788688cdf318c5f286a317cd03fe07f8be68c47188c28743fb81920fea335cbe505060fd427846638926382c6f644f188da13c2324c6c315163562322cbe517b20af401f85730d7915066ff854083e707cc6ac46398a6e188e78c8f208c33121c57c4615857a24a45ee420b97ca0e9c10540d181a22efa303c9491b4e2f822fdcbd908d217ea00bcbe7002e005448d8e0e853b0d3c19c829c8bc320cc16d82ec8927124c6b2878318721d622ebc8131aee0a0a2eac5cf08f917265268bde8b8f207438b454f97d20c142f4877a8a7f18c46ec44f18076218a20dc67b10310ab65f18831039a2f8c5f382ad17be00645f48b9714da18c4628852b17b22cea156cb97039a2f8c29f854f14da18c45d3893d1286134452a86e318a21bf4278841b0f0e0ab45f48161119638842538bd9058a1e6c2348ac68b87364c28f84bf0b7b167c2b245b788d2203a2d9cd6513d60b7a2d8c6911625169e5168a28839b2f9c0e684868993204c1418205027507362648b97039a2fa45368b1115ea250c1a785a705322f64234845909da13445f144c997b203120e6cb1114da2bd44a185a717c6134457d8b29069e1ad454d8bdf17ce16c45cb89950c860024176874505b62f640e684c909c22ecc37689e689932f8c26488cd0ab116c62c9858915f516be2fe8c428b57015c2ef43bb8a2a0e621d8c3b1077617fa2d4cd6d1c350ec61d88aca8b431afc4b6459b883a27922bccbe70dba188c13f45778eb235622b2ce4f1ab1157e4658864866b0c0419a44f989fa311c27c455997c6002441882ec847b335c11e89148aa3396468e42df85be35943c18c39151515061328e090f06382c6f68a8a8a7312546ad8ded0d8638bc6f542b38f3e0aca15fc4b1096a1e8411b82be870f09941c345379e7a1e7228dcf3d0f49143e79e87ba8a13295c2d044fb94ae3c9a26bc5b30b41132e2d98f26898f39c43c644bf9ce22f0a199c3331c8d12de1998e4880170ccc00540c7818e391a25ac0c71c9112c6063800a895b28643af44ab94321d8224aca191c89124e663875c8913331c3cc42df85be1d72170cb1b05c109060bf824088ff05144d04461802a11fa22fcdb317d510ce5bb8be28863309461b416d82da216a089cb2b022510b649f85b6880b158c5d44401933a1aa21fec33917690f7e0cc84be82e305c433543af8ea62faa1c4ca8f17c90d865368aec86a7269c55141fd83fa2faa0a1c14317c50d2637086ce868717545f543418022284a18bca7319110bde0078d9685eb24f46c242e99326242a170c7771082244c5c18a92859b2c441e4424192da1dc43e6420785d638041998241198e35e209ace0106660bac72482071c9e08dc6638135078d0ace3d082b2857f35b43e042b39c0a1f0214ccb1104d324fc57a426585be1e62120ce491c8a1a3a0b3ce7b09a6090400582070f42391c71d826517c6233466381671b1d09966bd82df1b1e078c39f4241818e331c3cc42379c9e1a846ef420b860219fa103c00b1c921e820feca6d0bc107d66bd89c9070d07c6416882f1a1507b6243845483cf0ccc71d800b1c8e1e820ddcbe9079e2a9a0d5c339069602c45f2417d97c22bfa0b9c60b18d9059600c8976829703940884143915a34b209dc74f17b904e61a58cce824f121c0f3400980122f62089c2e50b262f7c0f58c3317fd03be5ef82db0f1e0b32041c3931235016e5f48f571ebe3dcc7c48b7f024e0c0c4a88400801320c402d863109522f9c0048711069603346dc8be9036a2f7c55187090e1a10c463c8083172e03bc2c985830226166c4f889f50002164c2c186c112a62f7441e8563111a249465881bb17c9044e4a98c25088a1cbc69d40ef8012016c31884a917ce1c441a580cd1b722fa40da8bdf11462a8c384870d01062e5c089805b0c6212a45f380090e220d2c0668db917d206d45ef8aa30e121c342188c79172e1a1c0778c250efa256c39782f482272f742b18b2b0226017c2ab81bd02860bc44a740ef98f22e5c2cd841d18961cac39789ac80bf158c44685568013016c3188be7069612a40048bdf036a32745f44009972e016c3188be70272020c1a580ef019a04ec00489a7143e285c64e8be913ea323c3a14009853205d40bf8be70c6236e41248a9519ba333c479848717d216f42d785cd17ca11cc2388af913ea002435983a50e860a2c04981cb0506279c491805f130a03742bd84951069050e2b184310952000414084d110b61e1c5408aa5062e05845628d190c3213f45f482f7110a2dcc00d85ff1ac1044e2b184a90c6227544468c6b0f9503be09d805b09522f9c3188083172e20c43c588cb02ca232c09c805b09522f9c31880cd01de052c09d81390e261c544d384310e3a2f940a1805b1b2215844d387150e263214300843117ce) (q (ReplayFast.packedGroup 6 0x1d0c29285511986299c3e283770392316c6668e7b08e62cf44608f0d193e3c841448d631a821a0a0e4cf950d3e3d543298a670f8a0ddc02b848717ba03143698f6b11823ddc353841b11e2163c6308d8903d5012e1db804a81eb220c2c780571e06128c06286391eaa17a40e484bb01ea357c6fe887b092218845d0877085f735a424a42e999ba2f9a12cc36b1421042e5cf810a80b7016c0dd8be480b709645f38be9079e016c6b58bdd07261d52170c303099d096602d881d119a1ba4429881d109226ca07ac2bd02be357c5a24097879e10b412483c880b72f9c5f483cf018a10b4524824900b6020c1668bdc80b701f45f48be7079e10b4243806d04920b340468ff919ba3c0c0628db91cf635ec40e826f17ba07fc4e48d690e2e2cf413284b5046e35b47ab86390d4212c472787a309a6135c2928ded0c5a4084524834d068e115c02b85e908d23e547f283c90f4e15d45868b031e320a2469880f51ebe413c35e8f7913be29b46f385c10ab232ec6d687c917a20f1435c8e0108ce233c2f981110cbe0fe459985931bfa221c1708259012e038c7b5815b00b504360868b2085132e7c40e8e4f1cf632e470086571196212437b40f59e323c0c7868f571f2a34c47af8f790f923dac07a408d879e09240468575079102365ee8de9094617a423485cf08ce1054144406d818a2fa408d808d175e01b4510428988c237f20f6cbe507260bec13f4181870e359209ccb2b15f503d67818f57142a3d7c7b989df17a2126c3b3407d870203d403e86e502720d3c1e98cbd17ca2f9c0f680c482732074466838105d23094176407d81ea0e043ca807d17ce1b34144407d818a03d409c8381103a296c0c08be7090e015c22c87911b9633e446b8ca115ea36b465d8be50b2615d451e8a6109c201a42e48339102a018c03e44598272296c3ca8cdd17ca2c2457a41ed88da0e043ca81ed18b611640a482f106ba248467446cd87e22f82144c34f19ba2f944a18cbd081e1b2c144837d9b4a333207ac79517d20f3c0c080f5069e10b46df40f583022fa45f3877d0272296c5848af480ff01fc07a42e19e5a0df43c1426f9bda124a0c0c13917ba2c2c52d818107922fbc513894717f106061378be714b62f745858795115a1ddc47c8b830eee22b40c082e117ca3372137c13914b62f9c5ee879517d20f3c14e8a48827304e43188794827304e45f380190d9a2f7209ccbe917ce0d2c2348139193a09ba0c0c1811a7119be3c186e10cdd1f2e38888cd05d9018603089168f2330a45ae47678b622dfc53287670f3235023b3ca651f1235043ce8bd28d9b1b543ca4567847a101a232c33908c9154672786a10aa1010e316860b008513fe7f287af09ae330c2928d1f0acd0966181825909fd159e7f280ff10461b32279c4f31e1907ce0f98cd88593159c16446699022327c3c844cf899e13143344149828e05243b347c18046008400d8bd9018a34fa0b1c19302c51eee6e58b5518dd1eb6465865710921bda3d5cb0f07910cfe19f82fb807e15cc17d8d32878317ac1e047a7915221623d2c5970e361c623cfc025004603fa3cec17502ee19ba3cdc181030619ba3ccc01b003a03fa3cacbeb10522dc23c8cc7f041919867818a150cc2146a085c1310be6042a3c6c833019a1d123c1cf2f0f9e0bbc3c1418f834e063c3874783972203ba38bcd5b092a29ac6f687171c011df65f2803f08ea0c146df8c4d19d51dce5178de08ee31bb407746d986961b623b0c101059d1a0e7af86828ebf073c142475d9b261b12353cff90cde3124353475b9b163d7a3aac22f1bdd1d4e70485b282632e7c098474f90522faa3a1c49513d6356a278cbe506720eb4278473f9106368a0eac39303aa09fa36dc8770db6214a36ac34b0c622cba2f1c6d5024e09fa086c1090bc5033e243891b019e0432399cf5714cd1cbe6b1851a821b01940864083824e020a289c51318c11cb6066874487ff2c2431e8af480eb0c142f48074810f2fa423a808707fd1cae43a85368c733c3431c47299c4e076a38ecd5b1b251c2e1a5829c8c7313ec31c41f79cf61b120b1c1f702c51b363ea8a670d99101e5f483050bd2101a37ecdad10290ffe5f483050bd20ffa289c5130a32172235ed04f0012413235bc33917cd1a563e28f5f06ee1a0e7bc86828aab2ee427f452395762f921a2ca730aa62bca0cfcbdd04fe2234291417d8ac215d457a4099932a2d8a016c159013100ae5ef87f90d29009e0cd8bdd033e2f7c5f1802d004e20cc273871317be1e2c4658b2b16aa1d443d387ab02f9009e0cd8bdd033e2f7c013802b0d6e15545ec8be503c612a42b085eb1a6a11b41a2402d97c6066c5ee819f17be232c016802700561adc2aa8bd903c617ac5f2856109520b042478d3508da1af2371c631198115562aa86b70dc600b45ec8c9d17cd1b8e0cd8bdd033e2f7c5f182870e16067c5ef8be30dc623445f4819b17ba0a1c35b8be7005600a40168bd90a9a2ae417a8b5517f2121c294848b0bd6088c37e470b9b86168c55c46fd85161052371cbe317d22ab45f1819b17ba2f645f4819f17be0a1c35b8be7005600a4016854d15720bd45aa8bf9090e1e541bd861909160b1436ec5eb06c914de5338a070a6d1b1e3618d5b0d8d1b3e59387508d9b3ddc59a86fe8d8f1b0c73d86c103c51b162cf851e8d83) (ReplayFast.packedGroup 6 0x10c3be893f00fe01f403a8bdd17d22fac2f483cf021a0ad4062846900862f9c3be893f03260f242ba845705b60b6465d86f7042614c40ad8195098231ec0b6407f83822d541658283082a00e403f42cb992a15d457a41c180fa2fa41e78be7090e01b403a8bdd0bd204340628057103a0704021807517ba2fa45f3877d127e32542ba83c8838310540e082cb0221115e5f583cf018a121c2f4805717ba1384088811f024210540ad819509820194299852d1bf21742086cbe9060604320a1c0430e2218a203ac075008620a45788143134e1c4c004845e880f0c142b3418193d637d2099c323070504a67b9879d1a6d021e16f89eb030101d6021885517d22fac1e780750c621b645f34075808603145f483cf08d201f42f480b117ca0c142038075010e1adc5f3848700ae3274316862708360f2445c857507ea0eac09482090aaa14cc099441b944e35ca1f1c7d907f2138c7fc43df9fda0f7a1f0c3e11f160f8a1f3cf8907cd103e3f5901687f71a443eb43f996661f5a1efcb33200d0f4e7bc8f8e876f3ddc3e343b19eee3e3a1d2c4b10f450e1e25887a08017002c3d04381a09a1e4a1a9d04d0f2d0d368268ce28693413c3c94347a09e1e5a191d04f19c50ba6049867c859b26a414042c98e522faa156c5a30d61090600983fa8307060c120429d82a211fa127c81d0f4d01d603a8be8840f1dcc5f441f5895214aa0eac6b317d1067670a83b082df0f6c2a7416d802611820a4c15102d904d631282c882271b8c5f5410b8b8e2f8a082c05b095903d611383de812f1cac5f3405b89261252021c04317d620a45cb8ce700b6215c4d9405b80b6010c5f58829018a0b4c5af8b9714da18fc5f48c5108d22f9c0938487167633346f78a23053a05bc579811317b9016e021805b17d62e6c41486e9119a21ac5f58829109a21243788bcb0e8d016e021898f17d211a47ab8beb17361a847278829209a3e5403e8d7b139203146738a6d0c7e2db46288ab117ce121c02b846506a6333459d8a2302162f9478182ad1bce22445798bdd1bda380409a82eb040e3c642c98b2903fe2a2c6ad8e590aa2135c2928d690ec6367c31c8f0d03fe3f943d38289110e19bc4bf8d410d29010e5f3804317ca3372021c05b00861b9417a881d119a05243b78d8d0b461ac44218974811b24340ce404b915e2c345de404380862f9466e8be68087012c16980c517ce186402b84870222049c02180830e7e220c6c38ccd03aa03940758da1082a056c10240439af609942588d6903ea16cc25a87a117ce015c062804b05a6121c08884e11ed633747818c690c32016c5af904f13921a7c7ca807d17ba37ac4568b1100321254810868f01ea0d3c78c81050d72025c7aa804318b6333473d80e501d635b411185eb123214347fc825f011a13fa021c05b00962f9c062861905a631a402b848702222f7445680f5020a006458880971eaa1ae45398f19069e40846bd826503ea16cc4e48deb092a12d408f807d10463dac66e8f0300862d7c82784b10d3e3e547f28ccf08e2167c11189190d1a3fe41914205844617ac5c041c9859a355c0db410592860d3c5ee8b1100ae121c16985931656122c04b8415053605a40f5841b099208143b5863b081e25744ac83a481eb2f9c02d8bdd00320b32046c15d049d012e0468ff91c9e35ec13284b10d421e8c1748f03020a37b416f84b5046e1ebc0e48be71cf635b426b89c903fe0bec59e8f0d09f6188c03e86d52042016c5af904f0d3e3e547f28d690512285433087c506ee03d403e8fe51f2a393c6bd826509621a843d182e91e0604146f682df096a08dc3d781c917ce39ec6b684d7139207fc17d8b3d1e1a13ec311805b0d3e35a414486610f8a0ddc0468ff9068e18b436a9021090e0ad45af904f018a1f0402587d50dfe40648028b3317a23e347b58f7681eb3d547af8f791f1a2f442d88b7f1f123dac7b9404b80ae4034807852f104614d40258132811b01f47f28f951c9e35ec13284b10d421e8c1748f03020a37b416f84b5046e1ebc0e48be71cf635b426b89c903fe0bec59e8f0d09f6188c02d869f103a0d1c62d8b5f01ea1f141bb86d52042413c6b48289142a0d2421687c101190d267aa8f5f1ef23e345e88b3313fa3fb45bf8f891ed63dca1a3c07d1fca3e540628be71b723d547278d7b04ca12c435087a305d23c0c0828ded05be12d411b87af039239ec6b684d70a4a016c34f89c903fe0bec59e86390f8a0ddc7868b5f068e35a41444347818a36e47aa86d52042413c7ca8fe5142a3d7c7bc8f8d17a22ccc4fe8fed16fe3e247b58f72851339ec5cf881d1c9e32e43d68e00820b07240ff805b16be413c1748f031c9e35ec13284b10d421e8c40e80c513921a7c7ca807d1fca22b45888be7090e015c04b8019063a1e047aa9021059a046c08e8123020a1bb41a788230692302478c86531c0235a47048a6b0b66356c25a868f0aa21ebc26b8cc30a4a299c3e283771cf62cf47868f211ac63d7c7bc8f8d17a22ccc3eb86ff203240142898ff88393016c5af904f05d23c0c7278d7b04ca12c435087a3103a03144e4869f1f2a01f47f28bdd1bd622b458889b905be12d411b87af17ce121c02b809700320c7408587811eaa4084166811b023a048c08286ed069e250c65e8823069230242078f190d96194c6b48c9b0f72))) (q (q (ReplayFast.packedGroup 6 0xf7c1a484fb06460e0a091c55507be3fe41f184e30245144e289854e8aab207c3ec838107060d3427d8b570105154634d875a8a9f3f94297453997a214ba272c69f09c914de66d83f90245107e5f4841f083a2e4a1c7c95f12022f4429a8cdb170a0f8c7b983491a6e0e3c3cc83230aba13ea297c3df07c60d2429783828a6b3f942984123870213ec091452d87be0f8c1c0838f0a5a0d32299cafb15ee25242d1453187be0f8c1a4838f0a5f0c8c296c4fb0106138c7fc894c8a5718bc63883288a4b405428644f39ed613ca28dc9190b55117e5ba845e82670ddc5e881328a27207c3ec834907060c8c2fb84fa8a2338ec0b6836c8267336c1fc84ff09f604ca00ac011002a192a15bc2b717c50906006824081c3122407081628a1f1504132875286a7406c1a94347a0360d1a041d01b0105143680d865889ff40641a344fba032020a27bcfef20010d268108348870340841c043b799ee0eda279c50f076d13be29283b689d733dc3e144e58a1e1f1202dc05b0d1d13766ad868e899f362c28d44c99b163d82263cd631ec112c61628744864b0c945f3416d896205b2227c81d089d030e0618bea88c312c4230436f94a20dba156cb7505590b2e1658b3687970f2c5f5441b8b06106a261c7cb17c5130669a8bd8849f093c5f1433f867e2f92258c0870a7112be0438e0114d614e45ef8d9313d60412256c9911995117e22f828086df0dbc3a0449599be32e223fc7f70ff61682043c08702c5119e73d8cb888c31b040ff836c88bf1e142be445980b639620f0cbdf1656078222bc6e110ee2d3a227cb9f0f16232c474442b9b3a0f4a20dc5930b12164217dca3905f5096e12d8726882738ec6f58e4f09562f7468088dc85c3057c2f5807305c2261a1f8c2db05d90f2e31884a90bb10f0e2b684f709fa037c29682828187134406143bb85022dd43c2885e871725845f3436d9c7637ac2498e4317ba04141e1851f147238ec2e1851f05f724bc33442b790621a2a151c0ff172a0a8c15b406b890e1192033c8eb022a01ac033824285c30b8470c42ef980a027c0f542e182ba1a9427c42cb97ca158419d8301074e1c8214fca7318ca1aea144c5a30d7508de44084e4843720cc1118afc8433055c21042138432086c55f41f58a220eea0f6c4eb17d504b671d8d410f3e1e6407f8d1b0259070653385370f3e1e6468d851e82df37fc0b78bde832b10ac1b6412d825a0de20c9c5711b9505a671d81631c8637fc5ef8bdd1bda1d640b4419192661d7a080c1010ca1060668e85bd098d05be5ee8deb0d8615da0b6c16902da1d744e9810482db1b140b4ce4f1cb2147c65985c282c71224331415b80862f8a0a1cd7b13920412093cbeb134e29b437a4123869a0e0a08fcd6909e63c82086cb0b0ed903be5088413116103860c084928107408430e406d80862f8a034cab71ff1018e3f183e68087010c036806900c601b45f380190daa2f72034cbeb14da113a031c04300c61c44314406397ce018c08d80c500d2121c4d78baf00ce20740418bdd14a611b40778be4810722b4070407f8bd21cc2031c04300da264461d8063008601b403f8be700ae0e4c1698b5f13221cfc06280830c32049c441848709c2361c0f685e3016224fc6d088130506056c0b4801704ee1eec133826103d6174c0c884dd01a501f634b83cb163d018e03f8be7008620740778be509e215cc01f833904160a0c0ad8063144e106c37e406380fe2f9c0778be500fa13c42b9833904160a0c236803f06e20eac1d48d3306120cfc44180c500ae2e7c03680430f7604342708163023e09fc50f80630c3623f208fc15b090e220c06282b500ae138408881630dda047c645862d0716331405f84f91246048a086c06d00860fc440e810d0b460b3462b8af5187e0382091c39b1a2503be5cf806d0086207449f83c9161a2c0c0778a3f148a287c4818cbb0e0e13841f6866517ee1bb43a58b8f152e2a7457940ef808624fc03683f105ea0f245818b0d173e20744c882cf0e2a2cb46c182ad0f12164c59480ef05b6050c07040ef808601b45178487018a015c40e84e102221bb409180ef10e60bbc14f89028287210c42f410d8e2a32ea07dc5730ba9038616d86f680ff2f74021806d13721b341e48b050f5622b440e872d17ce015c24387810dda01fc50f88fc80ff26e45cf8991087e27a459680e10e0e03ea03ac0c50c3101b6021806d00ea07d4254874e80eb010c03a87110c5101d603a807f17ba1f045f4407f80ea01b4021810d17ba2fa403f822f1772220c5f3407f80da010c0868be90bd201d45ee83cf00fe050c3bd8bb911062f9a0a1c2e117b901fe5f48043021a0f3c234881d00ea37b45418d7b05be12d411b89c900da01f42518ff9095e17a48108a7317ba07fc7ab8fe51b56093c73d82fb02de1dec0b68d6917ce3c6415f8b3d1ada2f9478183030986105414480570a123c3431c893f00fe1ae414d8a150a4a0f2470f859316523d7c58688870cde27dc3e28d41078a1f943ea8c1b16f504365f588290b0101b60a1810d00ea2f740218be700da269c36a81fc821b010c03a8bdd17d22f9c3be806d00ff269c40e89cd16ce2db449f8a6d112207f40048aa10e0e233c27784290b4d01b65f5807517ba2f9c36a807d00ea2f745f48beb0bd20f3c086881d17ce121c062806d08d2) (ReplayFast.packedGroup 6 0x1a603289a7173620c403287130e2a0b7437c406597b220c40328487014203341a585270c622cec4d8863e80cb17f45ec80a1019a20c45cd806514c613b4524806b069e33c45f24065855a35ec1328bd902b638ec063838717e2024423480a1019a121c7ca805710623114010801d17363f94411815d014e2f9478181e9149223942168a6d0e1618545ee8ded015619c41218d710b5e0b7c04f82ab0552190c72787391cf63d5c40788e30f5e35b428f84d7099618e46f28e01011e2a2c48d80cf1ab2019416d82d919b22ebc436869b0aa20484279842b03de0ddc5e884c50a6e01a464a41ef804200741e184fd027a33fa0f4c9b1079e07f2053c48719ba11944d881fc8143121c5ec80c50142337423289b103f9028641881e9055a2f9405080a711960bb2053c4b1069e2f640ad809100ae05742fe80ab0486027c04785e1019d023e5ec815b02ba02ac052808f03de1c8c2c980a681432f6423480c5090e292405089b103f907a602b88310b120d2c5ec8a4907a20f341ac82ed1556232c0f442ad97b220c402188cd05da2e6453680911062002438687090b4a29544d982ad07223442034c0690689029605282fa854f2f9478286a302ce1ee2150c2a107660a9a1f2c2df17be37fc36185c687af0b14253438197c6232c1764083903e1f641c0808307050f56497880287972fa417e85b685f702bc12141819c76347417d818087532f7415e8575147a2052129c49311c61c9471d82530eb10e961d283870d4238ec063438f8116046c3a443858bfa128219dc0c508d21d22129c0431bfd04166f68104845327ec5f1410b8bd61a02056c0ad09b501b6036810b17bd083e66880df0d31010e0218be2840b12a40ed42018bd60f2a093ccdb024d078e5f188cb0ab1060e0628182800f2f8c003881d00fa010c5ef8dc303c62f8c0218bdf000e232c40e878b10be2f9c100807d19aa2fa44c88a2f17be2f8c465881d0dee211442389091259078e35d87f30b45060e32f84850bd2060a003cbe300862f7c6378be300862f7c003807d0e261c5414441bf927e170449441838f82329a0a4c2bd02be024432f8204809729cc35d400783062fa44c8807d145e001c5f1804317be153c49f804b05ea2a845968b55104a2c940a486f7185e199439a4183800e2f8c5508009022505366a881e2800f2f8c5f3814d0c620d2c1078be916be12a448c800711b617ac2ec400797c6010c5ef807d03062fa4517804b127e158c4c88557000e0c240df88d316062084114418397d20bd45f1893f115a110c5888b2d0e8a2ff433b888b0cf21f4c0c187cd107e0e3a0a6c07d17c6010c0a68bde849f3c6404b420f99aa2f9a0f1c72f1a96133a0a6cbe317ba22b449f8b1115722d5453784df17f904d6315858714bd04c66ff854717bd049e27f894d075101f65f18127029a2f9c5f28cdd17c6010c5ef8b2b11961e2c3a888f50342207410781e30fe638a437b88af00fa2f945f3833b17c6010c5ef8b2b026a078c5ee8e29103a1fcc2d18dd5007e232c710824f0dee351c49a84b307ca04c45f4407d978214cc129807d028105365f58829136218fa09acbe517ce337430d8be300862f7c107812707e62f9c09a8be916be0d441ec8837070904d61a883d707aa04d425e8837029a161c1f7438589522f9419d8573007e316c1ed83d9056a236c69585dd1532161c4b9838487e72f8c0218bdf17ba042a1f7c35117ca0cec1eb83d5026a10d441b862b02990f961628be5007e049c5f187750fe20fcc2e143ab89fe0ea629285f6852b20745ac414d86a22f942b4803f06760f5c23a83d5159e0fdc291888d07de0f941d483ab052a0534307436f98363dac7b94131915e2f7c3c588cb103a26442a7885f0262211c42281a118060dba24ace4f1a6e1d6c3cf879b092904c6098899110be10744228538824f2f94093846d17ce0ce4666461d807e031423682bd130e17ac07e8cfd036e0c0402e84fc824f049c30dcbe300862f7c6378be300862f7c5aa8a271b9518667b5869f07d21f8c1f3852e824f2f9409385d517cd00be013802e8bef0c8c1c145e39742256a1c2cbe508da03141c283708bab18c41fe45c197c6170437545cf9aa216862a88d4b1a6d04ce7f285091b7a04ca041c34d09f6168404145b197be234435a454797ba37ac3244195807e15cc1058301032914e6423836e89df26442a342098bd2187c1048bb8820b041428f43d38aea082a1d8cf731fca13bc1e983770a7104164e48104871f16c45f4403b823a00ea099c3771fca025c1c7403b80760eb450241299eaa18e409484ef026504a67aa863912be3d545f48901076204a42fa45b397ba19ec3fc88f70b65171e5458564808f158c0af80471255170e08e811b162916ce2d98bdc8b831c4c38a82dc88b335ec2a08dff17be19b422c89d30e4916f64e189c88b6719ec64845b1945e1afa2d3cbdf165614aa214c42917f515de34f89f683e71e7c3cd857703e516862c0894c8b23147c56a856482032dd408082808b0317dc7f2400b896e002a2bec50f096d159638e86c50ac907de73d81f70acb159425f45778f3e1e6468d457197be2cac5f94567898e10ac7b983e887f32f441fc45559f2a330c533890117a2126c69e851312323fe22a7ca450df50fe624d851287c7122404384b509ba27ac02d43df87f2)) (q (ReplayFast.packedGroup 6 0x2fa400c8bdf165a0a5c5138421011e2ae45f240fd8baa2f945888df103b608043c384e70abe0b9c44a86e10f6a23fa047cbe702b200ba02eca2517c61c4c38a8009005b2f245f5400197c62f640bd8beb00022fa466a8be6800305ec5f5800100ba31dc370839117be232c5ec83d9011e00b430083a90f1603f402c88f481fb0f0c2108d291abe03d459585d30a2e296c4db400182f62fac2548bd902f62fac02e86ed018a1884047802d0c0218c45a085d90c9a2d3407e817b17d62f6411380010caa2f9a07ec39117be232c0cd839117be232c3c382ed07222f7c46581cf10da05440a3817b17d61bdc016808f16fa2de45ec889d000e031407e8a17144e061a0cdcb2d05d9061e31e8203120e117c5438769081a208445e88bf0bf617b4319888f065e08c43088dc10475023e016860117b205ec5f580070c620e445ef810b09521a6418481870336236c44682c90bb219345a68001067e28bc4658c350dee289c59682730f0e21b4138820315b22e2431a840d0f7e023a0c3cbd902f62fac00384a9041e0ea431883910ac6057c668802d0c020af42ab8187084e0f640dc81c318b100b65ec817b17d6001c15e863101fa0ea41c8802d19a2158c25486990612077c0168bd902f62fac00384a90d320c242f582cd0c620e445ef815f02160af406280fd00ba066c46d888d190e17640008b69067e20cc4008b190fe6232c0d782430776179415741df8aae061c21383d90372070c49882e116322f920e1c0070216089c32a8be6830f2fac2f58bdf047217640ed8ba10a0620cc4658e290fe6168c0f0402d97b205ec5f582bd0c6203140168bd9113a05ec5f582bd018a03f402e8a2f16322f9c66a8387127e27745148dc1030d00b65f2869d0ad200fc0e1841517ce0d442ea8c8b11b600b20e1c47917c906e601c811d19f905ee0bd80fd1736176c418839117be232c17687f30e260b720bdc39117be232c2ac40fd934e03f441989ab17d618c44c8850b17d103f61c88bdf119632d2047c7bd0e05017602e8beb10620e445ef88cb011e287c176408f80ba2fac4d380951736278c108839117be20c453d8b2d070101761c88bdf1196156402e8bd9000e042c44680010952236c1c88bdf119618c40ed8201047220cc5d082ed1932157a02ec39117be232c5ec8007057a18c41d483cd00ba0e445ef80fd17ce359c04740fd97b203f466a8be681fb077c5f48991042d017666885630bd6042c0af84a9059a155c0dc817b084e111c1ec81790066070c07e805d19f905ee25485eb0c6217441008833099905e625485eb059a158c683815f19a218c445d830b04fe357c18780f50a0e334c352817b04ba05e20dcc6310ac612a42ab859302be17ac15e8bdf131a282c0dc87fd0eae1d4402c878f078603d413f421787222f7c465818705d9077e5f383d117b233545f48991105a18c41c88bdf03be2cb46008d4f030d077e5ec8cd517d226441a8882f105a031415e86310752077c1678477042e2f941c78569007e322c01683f487a328741c88bdf011e30c45f2408f97b20d44318839117be322c0478a5b02b100b601680f4879b0e445ef88cb0ab10f0e0cd80cb13350ece4d2843e87530d2c5f3439187222fac36a8be6872320c44d38be70daa18fa1c3cb1d14761632166c56302be38cc4954187973e289c50b8bdb030e2f8c3898be51226231c50f863d17f6293c16642ab96de2e6c155435996160ea21a2c27f1236368218bc3c905f7344c4a540dd81ba07520f4c575162207a45f242d9934e2faa156c48b082905a671d8168835b068449981cf1a4d056e0c786af035a056a052c0a517bd0aae41889b48553248c40d4269997a09a214cc3dd13222392134c8d9086107ce4f78a43087907be2368adf180d05a669b81f30b9d041671d81690b3e04120f5c3f508da19ac520830104fe2ee46d841e98672082a0eecb9f089212720e8c4a9069606d45f141a9965607720adc1a90e1d05665858d6e8243074425686e110dd029e6bd8d6909b1029662f88f4814302b40ae84f8813f19d46ee409597d62e6c2ed408f97ba15a4405406597c62f640328bdf1196156403481fd1362379c524406b858a2d6a034c83100ca2f7c0348a7914f62cb41c0406980ca2f7c5cd883111961564656406590622e6c021806917b202442fe80650b2629b40678c510c861ae45538be480cb20c4032804300d2023c03584b10012029a035c05700ca010c034808f014220c42fe8bd90122029403581eb05b6027c04a40cf94da010c00484b10156116c57940a78e261c5416e829917ca2f644188b9b014d025614c8be517b220c45cd8559014d01ae04a806a814f31443218aa6814305744188bd90086232c1eb809117360e043f98d051c520b744eb8243116a0aac43687850fc230a4579409f94f229ec59682ec811f010c0348bd9012201944188b9b17ba0af40ac806b011e232c17687f31c52283416e8be513ae1ae43388c430fc21ecc436408f973620c4032804300d22f640488bdd057a056403580570b920b6c1768c270e261c545f282dd13ae09a44aa86711296269c18b406b8086027c2fe82428087010c5ec406997b2015c04880690bde00240474069812201944188b9b00d201ac30089a70de501ae02b8831155601ac46582ec811f20c4555806b11960bb2035c4b11311) (ReplayFast.packedGroup 6 0x2c240cc419597ca0e9c0ca41d184f609d411441bb97b2010c0dd41a58c6207420d1c52d001214c2057c27104760d4a01ec1a5034602bc01e4299945e1aa2090c12117d1060e0c18bd881d303a45ec41a983522f7a104c20917b1037602180dc84630a645e34101965a0402091c23102450cee1cf8bd88667156c03e40a181422f620c3c18717b10cbe19d8bd8809712a40254323895a14145f542ab8a562f7a0e3c4610555033606681c683c307845ec42d786aa0f0a032c06517d504d616b8134861f33545ec430b8b6601f2041c0830012144a00ac3d900290c1e003840117d50bf6610807c85df2cc403e42e78446002434642dd8b422f9a0a6c14d17cd0b562e78be680db01b45ec42cb8d5a01f215ac2b517b10b261ee8e2c856f1ce415985a8855b2f6406242ab9bfe2f7c53585108553336c11ac7d5046a13ec138c27107050a961138420853b0f7471641e79c022f7c02181e684e738045ef80431c760cca03ec07d17b109c61a68009064501ee004807a806b00245f58bd9006a33745f3409981322faa0dcc0090371049e004812684030024100425d80120eaa128c0090c31091e00483b0826700240994129801204a211fc00907f108ee00483468473002428d423580120d22118c0090a5d088600483de843f002429a4219801215520f6c00903d9044e0048112842f32ac5f5420f80120d0a102c009075d080e0048c8683e700246da41eb801224620f2c0090b09078e0048bd483ab002411c41cd8012174a09bc9a317d5039e41d8bea81c700242e840858012124203dc20517d500d65ec846d17d6174c0c985610ad615bc2ba80070142038c67e835f06d60d5c01a80c5030e01ec5ec846d19fa0dac1ab80350aea03140b081571bb6108416280f718ba02140f58be680f713e412380e7052e01ec1c782c1144e0f2203dc4f900f62f8c14180d907922f845f38487093e0e8c0b98dc317bd039e5f58007048e01ec09b856b08da10842e8843b093e37e415c82a50d0a07ac5f340e3800e11b408d841501620f241a7894917ce121c1fa802f10c629042d180e301ce0a4c1228157084207aa0c9cbd917ba15cc0af861c81831b7c0f94099801233ca017cbe517ce082c1d389f91b8d00260048bdd005e03045f281cc80d30b6c4668487018a015c6d7400997c6002446685588013075401780c117ca2f8c6f28bdf001229b40c9815f0bd62f6415e883117362f9c24380c500ae019c2ac82db0be604440348297044e022408b829d17d2109465e809903320f22034c193005e2f640858be700d203045f28de517be220c5dc85eb123609fc210826d1b4233342e282e283ab00bc0608be517c637945ef800917b220c45f3804f03aa121c062811d07e204420eacbe310622334176416d9c7605b44af8e4f092a05a46f641bb91060af411185eb06ca042c1c98da317720d120c9c02f01822f940218de517bd03060348be717b23372059cf6b0d3e3032034cbe30012064c4198bd90962089c2e680b317d202442f584690376011c06081d500d22f9a0eac4150e91064e0c98007005e2f640598be912ce02c45ee41bb97d22f6463582fd03a9064e5ec80b303762f92087cbdd00722972077cbe7090e0e64128811481d311b407740dd821612ec13f40cf81ba0e2a059c0e917c600240178193128e252426882ed05b61d140038bd9096229b45f3845b069e078c0598be5056e17ac1c08bdf00ae121c08781e50dda2e2c2c98dd7065a1edc105860705060a7406741e597ce2f7c02b810f073a2e2c1fa815d05de091a0c9c02f17b202cc53680e917ce2f945f1810300120adc4ca8af3090e0e6c1728b291556248c08786ed1736064c5158a29047e279a0f1c0b317ce13c45ec419397c60d846e488fc81d302cc5f28be3001200bc5368bd9102e2f7c0c940b3805e29b45ec80b10d762f745ef80b30072101452e40b3800e2f8c01780b117ba057c5ec8a6d0d762f7c4ca8009059e0bc449f82b7018a17ac0f185cb0b9a171415581e50aea252c52e8d0701be00cc6af80b708ba2edc07480b305aa2eba0f2c02f0791078e0038bdd02be00bc5ec8bdf14da24fc30a85eb126201cc30983c903332f7408585eb0aea29740198bb91b2a252c2608b0081bb006c00f864081332dbc5318098808f037420140118bd612a417b8bdd0332011a007c00f00220d54229404797b22f7415e804683c30f6c110402f97b207840178be683c32f7c0f141df91960bb2003c00717b1076e1a8842083870ab429440c997ca11b4165401385d21aaa006cbd9001a004c064823483731a3465f402d805a2f8c4188beb037200bc5f341b98002287c512802d17c620c44198ce10e2a2dd45f586310952076c21b85eb0ba62f7c44c878b08822f7c6008bdd17d22f7c5d08515011e162a0d7c83512e61204294402d805a2e7a0cdc21f03c9061e08e8ae082f71f945eb415992be05a20a3cbdf13e211fc367866481fb2f7c3c5808f0ea2162c59382a8811f1fe43fa8bfa80c70474573405d97d23d5434f8062805f18c466a81d117d100b65f18b5500ba2f9c5f18a250e261c540168cd517d2289c49088050e9a12945f285eb060e1754017821880bb00045ee8be717c628943898715005a33545f4801917be01743188a27142e2cb43bc80fd00022f745f38be3144a1c4c38a802d19aa)))) (q (q (q (ReplayFast.packedGroup 6 0x359c5ba8bdf05da015c2f989ff173e02fa024cb0b079100d63228deb06da12ac4af872f09ca00d45ec80c506722f8c2c9858f17be359c0718c19082a03a4160806b14de068a01ac0cf083228e40458c5d0236336407c82c11afe289c38a871309923dac6ee85771ee63f940c18c1b078a00d4110805d05f2012203fcbd9037e11b4062818706722f8c2f58045094624fc5888929195e164c078893f17b2022c62e811b01ee0b0406d8a11023a376c03f8c8c81e30e2c29083c102ba01fc4898a7f0582264458c80f301e20d9c28041bf81622f920d1c82d1659065e0e08dbd12020f1411a8cdb183605a47b940dd910603720cac67911c1060e5ec8833058a0ae4161823300d61e3427c8bdf063a120c246851c823b0da412c407f8e261c541ff4051808a1a7c7b581c102d22404059836f034501261828475012217bc1da83f700a208f403f403b948e0bc4026803b075a04740018339018a0e841ce811100c6074c4918593173e0b6c37680490b3505564808138829300bc145401797ba220c06e8016827b2f745ec813d17ce220c06e8016827f0bd45ba8943079104f65f18497027a2f1c31f413d97ba010c5ec82bd02be2fa402285fd08d204f41c288eb055a1fba09ec19717b104e6059823e821b13ac1db869f0e6503666f58bdd09261d6411440d380fa001c0df8bea808b01145ee8be917b2034c5538be516220f245ec842c81a72f8c5f4829d079e07f2064c33d0dde247205ecbdf008638ec1398deb09261ce2055c1170216244204ecbd90aea297203cc8cb0775019605585bf0ce2252c1e4404580ca01145f483cf013a2f645f3807917be0f2c036407994b62c2409c406d8086220c6af896680cb011473d8be9079e2f8c5ec8469013a3d5c7f2806500f2010c0038bdf1bfe3e5414f80d31c9e20743508c6f00da232c13780bd018a37b46b484b70b560b145418d6d057e272421687c10cbe208c064804517d22f8c032807900862f7c05e82c517b202741e7842d053e060c2ba83c881933fe435d8b2b14de29c41e4878b0e6e15d46c08d7b08b2032436d851f1e061a4c28484cb0c72119c7ab85510d3610ac2798bd10109034e0228be9079e027403c804317be2f9c00385e917b210b4062822f1bfa05545958a7d06060522064cbe90bd2101a05ec043052a2f7a03cc04517d20f3c5ec811702160f2c444827e80cb01145f48bd917ce01945f3804517d20f3c5ec8469000e23940624065822e042c19d404597d202f45ec85b70606024451082bd17b211a45f380c514a601140328078817b2f8c7168be917b2085c31f409d97b22fa43be8be680ef02542f5802f012a001c04e8095000e088c017882717ba01dc47e409d85a20a0a042c3c50551011e5f480910bde0f3c2348046805f2f9c2438095010a027406980c9027a06545f38be91292251c49f81d9027e2f941d383a3124602f406c80071c7637ac54180c717ce24fc5f283a70cfe15d4806860d1ff22e845f4869f1eaa3c641538f6b1b7a2644782879f000a28742368e7b13da243c1ba86d1008204347008df50e7235b46618a671202082c4af8d371ee6306c24d823519b63f9452d802e84172a0c6fa8e7b128e25242b28a8b1a2e35ea086c10d159a25b4539871f0bd6388a0ecc00517be2cac105857516922f7c4658b3f03420404142419597ce034c49f819517b904fe069893f17ce2f941d3809d074602f42368ac2827b034c49f809d012a088c2f5802f14e60732095c1d917bd042673d851e81932f9c069893f0046009406440d397ce008c01280d30192034c04e808517d226445f38095000e0b3c00082f117ba2c4400c8bdf1be213540848135018a078431882230a9a15ec2f5807b03ca0cc41ec81b900a6035413f41098916016405240d582ae096c0cd40d3813a02145f48095132203542c981eb021202c406985eb01be0c5a084c59301c62f9a06ac08517d202744c88be701aa038c04a8d5d114a23245ee40e387a62bda06ac0e301aa02f40958b2b0cfe2f7c32782ce81c72f9c07182f108460b3c5f283a7021212e439080df066a2f92084c5750791038e24582e4813b02545f3810901c60272084cbe706722f9204ec441089a246c04e862081c70d2c1a78095044602c45ee85eb07262f7c6e5844108962f3a042c0950bde024423480850212037c1e78408810b2f9c04280e317ca0e9c19c8617012a11a42f7809105fe035c1e78408825715d41e440e397ce0254187893f012a001c2f7822301c629cc4a583c881c724a44b38bdc810b02545f38469012217bc111859301c60d2404a8be708d2001c04885ef069e24fc339838917ca0d8c095832d14e602141e7840881c7038c04a85ef0212037c1e7840881c7038c1e7809481c704f417d85450a92038a09ec59317ca0d1417f8346810b02442f78223081610441f580e3010a04fc09e88348693025423480910bde0f3c023434795ee32846898c2c868b14f42a5838885f70bec57b428b97ce025400382230bd60b6414582c505060dec16d80c518d10d0e3f187e9015d0b6611186dc84f70b145c34095978a0b6404a42759af6272426c427197ca205c49c425d89e22f9a120c71106f508ee1628de283c72dd426140af89ee09740578581081e1432007c63117b209043188bd9079e17bc00781e28453238c2c841998086) (ReplayFast.packedGroup 6 0x2f9c5ec82970842220c6f58a831bea1ce46b682b31f2a35ec66e8a8b1e061c742b281c5017d038e2c98f95008638ec1398e0101c62f640098bdf197a011404c8d1515d617ac4a181dd044602b2071cd7b19ba121c2878a8b1e06122c39c82b31a3635b406e8e4f038a238c28f80be81bb17ac16881c281932f64477407180262f7c0218e3b04e60bac73d82b7127e2f9c5ec801317be2f744418cbd052e3e5468a8943008a1a7c061801708423dac7fc8ca517b201c47aa88ef00262f7c0218bd9079224a40648575161202745ee822b006602ac6ca407197b203744778e7b00262f7c021822b1e32329471d827317b20f244948575161202745ee82eb102e0c847f280330e720acc7818d951ada04cc055807102ee05d40108c49025103765ec8ca5019223ba06dcbd90aea2c4408740cf85022dd418d40c980262f7c0218bd9079224a404e8bdd0066042c10140b99cf6004c1398bdf008638ec700850f0e7235b45ec8cdd1e063c6466180c51b723d54022869f0566135c7b58dbd07b627247ca829704da37ac54580c90446393c0e288e31fca16441bb80b8819339ec009827317be010c71d8e010a1e1ce46b682b31f2a08147fc8d69095e071c0e280bf808a1a7c7b5801317be010c78c8cc30382240426b8dbd17a2126c4af85eb17b23f94038805105a2393a05cc95f00a102b602189d9119a315c4ba829105e50286210820280ff010c085888303e501c67f280450d3e386c6de83771e322f9c4af824f026624040bb8bd10192087a025ccd3037606745ee801f009e043c0fd80390ada04bc038404997b201d45138148802701140098cf317c5004e009804917ca0a240258be316562f9c465878b173e20cc03f822315fa09f426686ed044e30f4115804917ca2f6414389430fe6357c1ec891b090e03146668bb91b42045407280eb082a19c418b407f97c6010c095804917ca004c144818918dd012e5f1804917ca004c595804b17ba2c4468a83c880e707d4102404b80922f940098b2b1a2a057c5ec82bd1196004c0248be5008a0bd42f5878b16560c5c5a9804b00e6025c021807e813f121c0a5837c812f02b4687408791961d4203fcd8118dd01ce18b80df14f901ae3fd84290dc22204433404b96562f641e488e70aea2f7408782bd02be00e40e4821d0ea101265f18b2b17ce004c0258533008a0c1c0248bd9006a359c19c80c515e6344c2f585a316aa1fcc41980a100d600ec1708bdd016207a462e866a80d72f640628339008a26441678c5d01c619aa025cbe717b23372024c2c100d61c540f8401380261b9c0228997173e2f9c3c58b2b17b201245f280c5090e2f8c465882f1b8609f4484875110e207e420e8be3105e05ac0a281510866012c32d81b104ce09dc49d81cc80932f9c5ec8e2919b9004e02185eb0dce01144cb8b9f05262f9c3c58b2b17b22f8c465882f1b8621c411182910336246c0098075018a121c13e82d3022200f43898148807b2f641be80eb01ca1aaa009c7090476004a01acd671941005e5ec8015009200d40c68be303d624f45ba801717be232c01e404997ca2f9c66e403d85121e2c35d81b31552219200bcbe717b2005a01ac34f17b22f8c01a893d12862f9c5ba8049002e2f7a01acbdd02be0af42f58be500fa09c42368dcd007e15cc41981b700e600f4669401597c62f6400a8035127e251c4a48a2716ea09c201ac01517b22f9c00b80350c122f9c003801517ba0ad45ec82bd00fe334c04f8e7b000e38ec00a8ded1506031c5f18163056e00d47b580450d3e2f740af8bd9057a07ac11c8d6d00fe2abc7aa8dbd0bd6091404986090c0601cc15a82a313223c645f384a3145e2ab432e808713a229fc43040879fca37fc6f68d7b15162f644e48bdf008a1a7c7b58bdd1c9e38ec73d8d69032604142de8f03012e021c0b68d4112023dcc1e28250813f2f94236803f067202e443140879bfe2f7c27483d519b101fe5ef8e2917ce2f6441985bb0b6a1fcc1fe828917c900d65f38bd9000e00545ee810b057a17ac5f184a3039a00d44198227123601fc5ec8007002a2f740858be7094617ac0e682271236121c043831501b9021e0e6883317be38a43f9828880ff2f94278833f1b7e09c401f8b4701f6227c5128715142e1c4c0798bad01262a22024c1df17c500d6217842703a900565f381bf000e2f8c2f5804517b2128c01a87110d16315446682c1091e20b40e68be1174226445568a471b52089412e894f12460054024807f010e128c00385eb17c607ac01a88cd0e22123c0e68ba1008a264410a8c550d1620b45f082b10b723dac34f8aad1e0a2f640df81671cf638ec24480c7058209746d48225148e253c03f82e11bd6124c11c8d6d09ae36f47f28d751c9e094c78c8cc3038224041e289230d460ce433a8965008a1a7c7b58f051cf6001c71d8489018e37ac24982391ada07ac7278bd904a6147c31c89011e32257c69b8f7304a235fc66c816f0b1e308a043cd17042205f423e82f7113e317203fcb0b0791012614d83c1013e0a1201ace7b000e38ec0f58d690912031c5ec89c91af6021c11c8d6d090e06fc23680c5030e1a8c19c8be31c9e17ac02284a309c63c6415b807f1e0a330c01a81bf09460f0402485930b1e2284650404997b201140df84a30782121c0628be30092251c4a48a1d144e)) (q (ReplayFast.packedGroup 6 0x4c5ef88831772010c40b8f031cf609cc71d82eb0e7235b40ff8e4f11c637b47008d7b151607dc26589c90e2612c400a8ff9133e17ac7b5869f0dce3c641748d6909d2257c4988089029a35041528d5f123624042648da11ee6346c1f4839709360f9c0414017806605145ba81510ede00cc022803919e639ec009827317be010c71d803d05d61ce46b68bd9102e3c0c72788e317ba07fc6f68e011af62a2c0fb804117ce2f640098bdf008600f45ee82bd00ae011467985eb02be00cc24380670526220c5dc8055008a00e46798c5b007a004c5ef8bdd03fe010c71d8e4f05d6238c6f68e011af62a2c0fb8e7b04e61ce46b68bd9102e3c0c7ca8017085a3c647fc8f5512be18e47b5869f120213a411f82dd016501561e485751612036c04e894b1b2a066406f82270506246c03280ed06f901060208f550c7213a47ca829300262f7c0228bd90aa215dc5f3826d09763fe409c405180262f7c06d83c880972ab4022404197b236e45f3403d9f2a00cc022803919e639ec0a28b751c9e05440098bdf008638ec1398e0117b22c441e4876f17ce3c646b4834f1af6038433689c919ba0df41f181c7056e238c78184691ada21d44af8f55049e05a42bb8bd1093601045ec84691eaa011423783c9069e33cc0098bdf00863dac03880b3132e1b9c5cf8ff9048e163c52d853f176600f2020cbd916220f241a78be7008a33cc1be84691eaa3c6466e8f0312be11bc2438f951cf6004c5ef8043199601440388fe50dce2e7c7fc8a5b1bb22ad401ec1031652279c0e8866511662d8201cc033028a0a4c0a8801317be010c5ec80410bd6088c01c8bdd01622c441e48be7069e018401980410072004c5ef804317b217ac168804b17ba02c458883c9069e18b4313803d0e12315201ecbe700262f7c02a8bd90196010c111803d05a6121c147809f038615fc0d7406196ea01843b7819b007a0282030cb7504c2095c3b784e0809f1cbc272403d80262f7c02a8bd90196010c11182d3090e00f4088404b8066010462d86270c5a00e45ee8b1107920d3c5f3801317be010c5ec85eb05a2088c1498bb9039a181404d804f04c6004c5ef804317b20b14019804105263dac01c8bdd16220f2478c8be7016237ac73d859f028a054471d82731c0205840ab87051ad2258c0708739056e35b4661810d0096011434f8f6b17b208647aa8dee809f2f7c0218c5b05262ee45ec8be7009e055c13f8da105b201d43848c54809f2f7c02185eb17b2088c0e682628097147c163814280732f640098bdf008617ac168822305260af40af82b5051a334c5f381bb110601fc00f804f00722ee431681cd033a09ac12a85d70b9215fc12540418066011409b80e70c7d00ce0228cf30026012c1e48b1105d609cc5ef80431c761ce45ec8b0901b617ac5ee815f013a00cc2ba810b1b2a2ee44a580df057a025c6f980ab1eaa205c78183210996093c0f387af0a12357c05a80b71cf60b6472788331a360c2402081ff027a3fe46f68fe51c020114030868b145e35ec23d8a8b1ab2336434d82dd09ca15dc1e2808d17562d4a046ce7b00262f7c0218d1b17b20b647278e3b1c021a2c6bd89c91e0601040228b2d05020aec0d3855d046a336c0bd8d6906f1018673d8e4f1066004c5ef80431c7638040228f9500c2004c5ef8b530b26308a030c76f1af62a2c6ac8cd90d360b742728577016608fa025cbd900262f7c0468d1515d632f44a185eb0096077411180ac80972f9c5ec801317be012c4418bdd00aa032c0468d150b260d3c0218061014d01c6022869f1ed639ec5ec846d08d23c0c7aa895f038205a40aa4061890e0372025c08d00e2345465e89430096077449f834f0c5a189c030404b809624fc038808d0c4e18b468a859317ce0d3c0098bdf00862f6402b80c5090e0e740538223033a00f4294409b87720ef42fc8c15106901860098bdf0086088c2c9829717ce2f6402b80c5090e308c0f082d309160e7413f819d017600f408c809b0bd60b440e6828304f20182053cbe7127e02345ec8cdd1e063c6473d801304e62f7c0218e3b1c0235ec28787391ada330c15b807118b610b47aa8f6b008a1a7c6de86270c5a015c68a8593069e121c1ce82a11f2a32f472781c511c63f940e0851f06ee24044af8bd1024602cc0b48d690cd9012e49f808d1cf601c462d86270c5a34542c98f1917ce3e544a1834f00262f7c0218e3b04e638040228bd917ba37b417581ff0e720adc6b68f6b0d3e272466e8057090e10b4781839d1eaa330c1508dbd014e2f64009804b17bd029e72781dd11c635ec05381c1151624046ac8cd905aa02cc11f80171ff102e630081cc8097010c1118bdd057a012a046c94301860112038c943008a030c5f38bd900262f7c0388bdd110632f414b8421019101c65f38d150b2624fc65e8943069e004c5ef8045013203240388ff903da07746bd8c231b7602e2038c93f17ce2f640098bdf197a0a5c0228099019210844418deb00aa0f6444f8d15079e3d5473d834f01c62f64477834f17ce01140388099003a006c0018d150b2632f414b8aeb19260b241ed80bf1ff22a7c55a88df027e1d94142841d090e023418840bf9a2a2bac022807101320f3c7aa893f17b2004c5ef8cbd0bd6250c05f81dd044602b205fc045013239ec009827317be010c71d8e0118ce) (ReplayFast.packedGroup 6 0x10e1fd80ae80830104318883300f501065f38bd90bce092201ecbe7061d00de5f48be7061d00965f38025034a2f9a012cbe9061d008e71d8e4f1cf60362010cbe31196123a002cbe70bd600dc25482cd0009007e5ef8be311a212a4318834b17b20f3c1ed83d911b610845f4805f113e0a1c4cd86e50b260164222832680332f640ed8248801708b468440058042002c0028be317be232c595835a8017011c5ec400597ba0164005802117be2f8c46880590c6200645ec834b000a0314243873b1996122c2c982ab0069002e78c80211bfe2f746f58a831c16002c25a8bdf0d8600643188bd91ed60d2c00f8023006e208c7f28f95004a23b43cf8e7b1af627247088487061e2a2c781848b1eaa137426985831ada2e747fc8cc31b7a299c1bb89010faa2f4409380b3023e34da01bc02117be0064002863117c62f645f3834b006e2f9401e829d079e0f6c1ec8be912260314243837d053211c4584804102fe05d44fa82ef124e17c430886010126072c0eb843d00862f7402280590e76122c2bd85870a8a0bd41bf8079044606e2022c0210149010e044865480832f9c01b803d00420f3c5f4800500820a145ec863117ca121c1a580c50532244c5f18b09031e04aa020c02117ce0d2c243803d07b20f6c5f18be717be296c5958dcf08360c4c245857900b205c431780f517b900fe5ef88d1099a15c45ba403d97b22f9c00c8248806f2f645f3801919b900d634386c880432f6402381a517cd00665f18bd900022f74023898300022f745f18bdf00322f640238991005a00140108dc3173e1e2c4658be70696121c2458059082e25b40478a31039e2874490882d11361ea447e402f97be23442778c1280432f8c5ec802d005d00662c98bd9008e26440008bdd005a00145f1802f11fa22cc4558be700322f7c5cf878b1196021c194890900d625b200ace3b0aca0562009c033002a00d40108bd9000e042c15e815f0bd6004c00b8bdf17ca00fc1a085731b5634845a182830602365427a8107006e2f9a00ace7b17b2005c5f3801509e22f740108bd9007a2f9c0f48282802b005c0108be717b20f2400a84f1104500564a4894717ce010c4a489471e322f7400b8f05002602f46b68cc300422f640b3803d173a00d401980151ff2380407f80d31bd60114497866903c635a427482750d3635fc0a6804f0081010e0218e4f03c60122021cf1917ba005c7828013017a35b4661802117b22f940b3803d173a2f9c01a8033002a3fe406985eb1c022f7c71d8deb1fca01140218c9f102219a410685f506023dac2778d7b05be2a2c471810912be065c7aa846d090e02441e7840901ae2ec2021cf1917ba005c7828013017a35b46618021007a059c5ce8035006600547fc8e0101fe034c71d8deb008a082c4af804f0e5e01046bf8cd90eb23562020c0ff1fca01142638577078a08d466d8f6b0acd00f65ec8bdd002e2f94782816701a638ec6f58a83018e00d47f28021008a00746228bf11046004c0198e01002a17ac6fa8ff905a21ce472788e31a3a135c020857517ba034c0ae80330bd62f64168803d05821a1400b8f0502ce2fc471d8deb1506031c62280131c0237d439c8e4f11c6347426b8021003a208c78c8cc31cf61d6400b8be517ce1a8c78c8035006600547fc8f0501a638ec7f280451ab204244af804f0e5e33646bf84c70086005c5f286a3006600d4010804517b2131c2bb817b1eaa11b40d58208808715dc04240418792251c4a48be71e321a8c6618e7b03c6082c6b48d7b09d2257c4e48d7f029a013c26385770fce0f1411a8cdb0d3e306a01ecbdd002e3c145ec8be502ce034c5f88e3b1bd62a0c0638c45002638046fa8739006a00cc2f582d11c9e238c68e84d7002a3fe4010801d10463f9402287111ad235ec5f38f19021227243518cc312be1b5c6a0804f0e5e131c2bb83c5046a336c7b58566806b00d400b8be4806b00d40098bde806b00d45f3804500822c2c0218a5b007a040c6ec8713133e20bc5948057173e1b9c19b804b137627bc4f989c519061c0469188a6809710f418689e480870ce45f34041902e2f6201ac59317ce00845ec846d067200d45ef801714b637645ee8afb17b200fc2ba835919f60dc201ecb0b038a2f841e44021808200f40098bd9002e2f945ef808b0236008c0108be7173e0314236848700d2317407b8baf05821bdc3768715143e0ecc5ba404180662f645f38cdd002e2f9201ec033002e0104419868b007901061568033002e01f42f58be500de0b1401988cd0482005c01ecbe517ce2f6466e4039848630f41264033808a026200bc04505ea2f6401c82bd006601146798039002e004c01e4039802e00cc022803919e639ec0a28b751c9e05440098bdf008638ec1398e0117b22f746f580b10ede2f9c78c8d691af6326c66e80e1028603644e4805b1e060adc0c084cb0826257c0a684e4807b39ec5ef80430bd605145ba829302a238ec1398e01008a2f647b5869f1ad2038439c82b31ada1dbc6bd866d1392071c2848be71b7a220c7aa8bb9079e024408b806d015610b419d832f123636c40328414802f2f640628033008a00e40a28b7502a2005c080804b17ce24fc0588bdd00262f7c0218713096201440af8045028a05443b082f119e617ac02b803d00ce194a01ec04519e60a4c0588bdd17b2))) (q (q (ReplayFast.packedGroup 6 0x374c017400d800e000c5f1800900022fa40b28bdf040210dc213844707b618c40f2860b17b20cc42f58b9f145e26441118bdd069600141038b19124e27c44b6800d04f610e2006c0270142066c0ce825f0bfe018c468802f0b620cac6e94009895200245f3400b94b618045f681cd1b9e178a004c00d069600245f480030c622f8c0da801100fa002c1004011802200345f1834b00122fa431881b517be2344595800317b2088c2f581e5040226641ed83d901aa2e7c44f819f180e0aac6a640118c620d2c54c8003000a2f6460f846308e200440048be917b211b45f2834b17c618c40da800d0006002c100401184460b9c2f581e50402182c0b983db17ea066c05082b900620b62005cbdf17c6002c14b8443003e2f72005cbe30dca0bd45ef88d100060d74134868917ba2f7c2548b2b11b60f641ed8bd90bbe1e3c0058654801b0d2c00180050c622f8c5ec8075018a004414588f304920df42388a99001900462438bd9018a0d2c318802d08a223cc1be847115320036318800305ce04d42438bd9018a004403a8005001900461118002801b2fd40dc812500a60a0c0a784208013044c001cbe700062f7c0d28be917ce0c3a001cb9f004a2f9c5f188cb17b200343c5800317ba000415e801916560024006863117ce0d2c0018bdd00020064595815317b20df42398cdd17ca092446d8487018a0af45f18dc30f1600f401b8025119622745848121192e056c607891f050a06441ad8d0d0316061465b40098022334440e81ac800700340128be300362f9c0128037001a2f8c1a5863117b2031424383231af61e2c7fc88cb002a2f9c0128037001a2f8c01083d907b60d2c3188bd9018a121c191878b007a232c14c800311b6000415e8b2b06a22c4466e81a1167e1d4413e8bfb0f62084c227896d11be0484186800902f1000e5f38025006e00345f18e4f1af609941d28e7b1bfe15f42a085ab1ada0f1c2438bd9018a27243618ff9007a3d5434f8f6b119600146f58003005a3e5466e8f0309ae36f400e8897004500760128be717b2000c016834b06fa2f8c6e1878b119600743fc88f5031205042cb871b0e31007620b875103122b9431b87a50281005600e80370d3e3dac782803d1eaa39ec0128dff0afa15042d58d6d1c9e01f471d88e30c622f9c5ec8be51c22000409884bf0c7224046f58a8b04ca0e941e384d71b7a2f8c2a786a313921b0c4658005008e28fc01d8f19116622ac1b98d1b002a35a47b9836f07c20e5424d881f008500760478b2b0ea1006e3748c01007d000e6f5800d17c6232c001837b006e1a7c01e8f551ed639ec0128dff1af615f42a085ab1ada393c13283a5078e2a2c36385091b7a001c71d8be30a9e2f9c1a5863117b20314243832313921b0c3c58ff9119622cc4558d6909d203f40a382ed147e093c78c837312020b541b78f7309361f5401c885d1cce0c9402e812718623f92001cdeb006e2f9c5ec8025001a2f8c7278d7b04ca0e9473d8dff0afa15042d58d6d078e1b0c7fc803d1eaa1a7c7b580051f2a337478184d71b7a000c4568e3b1ad213a409883e50aa218e47b980b31202306c40f849b0fb202bc01a87e9003a1f8c78c812c800700dc34f803d1eaa3dac7278d7b04ca0e9473d80251bfe15f42a085ab1ada0f1c5f38bd919ba3c0c26b8dbd06963e546f58631090e031414c800d17c6370c01083d907b60c8c361878b119600141c685951c7620b409883e50c7224045e8849b005600d4001801b009a018c05180a9063e0c642c587f5083a279c3338921077e065406740398f16232c32389e71246247c2c5823712d900d671d8bd9139235ec7fc869f1ed639ec68d8cd90aa202cc40f87d9015e1fa43f18d6906f100ae34f8f6b1cf637fc6bd857d0a8216ac6b686391202393c13283a5078e135c6de8bd1093638ec5ec89c91ff221747338cd90aa202cc40f87d9015e1fa43f18d6906f1008e45684cd1c76008c6b484e90dda18e42a8806312020dbc0598d1b0936207c1bc87d9068500863188bd917c6232c124802d091e01ea006c63117b200843188be7069601245ee878b17c600dc01288cb053a00346cd8be3043600ac2438035035201640394035806a20f439e8ab511bd0036156863117ce0d2c5f18025119600145ec8487007200b4006829b0352105402c81110bc201ca006c039006e00345f3848700922f745f18dc3007a0bd45ec802d0c620d2c1568299053a160c259804117b200b414384328083108415282970b5a0a04445867700b210741cc804b0b3a145405c4021808200b4010807a807300dc318800d17ce0d2c156848705320a740248bdd16222f8c6e1803d119600145ec837d009e0a1c01c803705ea003201cc079019e1bb403180d1055e03ac20a80e5053605740228038809f2f9c318834b090e00941528be3119601cc02c88f480932f8c5f38583004a0d2c5ec80010256016416b8041084203d428c8487073101065f38bd9049100365f3863117b22f940068be517c618c401b802511962f640248041053a0ab46cd81ef006a33a455a82aa80932f645f2846d17c6370c5f3834b0b0618c401b8025119600140628cdd046212640248be509662f8c1e081c5100d012620a8283011603dc02380ef011e1dfa006cbdd0002353c00684870379011e066837a808b207418584571a91) (ReplayFast.packedGroup 4 0x3c1e78be900020d2c5ec846f06f9000e002800d0002001c5ef8be300060b2c254800f079e2fa414e800b00120ccc6398543083d00160068bdd000601f4000800717be2c4418540038016000c002863117b235840f285ff04aa097c06284871c2d003e1008002801b002400188db0401002e005807d00020d2c0018223001e2fa4004808102c2001c5ef80050c622f8c5ec84a9173e08044cc815d02be0f642108bdd0596227c01488ad027611ac3fd87f7001a20f44ad82fd0182292c1f6400d890e34ba005c0010696000c111800f17d2002404080050c622f642548b9f0bd608044cc815f07b210845ee889f0052121c22a800d0002001c5ef8be311a21a1c2d3800a801b0b8c294400b97d20d2c004841d12b616642a6830c800f0d2c004800317c605945f48223001d0006001811317d200045ee800917c605945ef8003000e18040068011004e088c4c88a4711a21a1c00540118006088c00881cd1a52083a008c00117ba2f7c5f188d10d0e291c4c88ba10b4e256a005c0090006154c005400d80062f8c5ec802d00ea0522003c00717b2000c0168be309e201da003c00917c62fa40b28003000e088c0008bdd069600143188bd90bd6079419882010c160f6c2238437001a0c244868913004e02840cd83b5033a097c2ff853b00c6)) (q (ReplayFast.packedGroup 1 0x600080328017000404a400980020262003c0010c7d00160008e2c8007125c000cbd917c600040098be719ba00045f1801717c900065f385eb0006) (ReplayFast.packedGroup 0 0xbe717c6000c0058bd9000200245f48b3b000a001a005c00b17c5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000804000008004001000000000000020084000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000804000008004001000000000000020084000000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000804000008004001000000000000020084000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 86, 91, 101, 156, 170, 183, 206, 215, 231, 235, 250] 0x400088000804000008004001000000000000020084000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
