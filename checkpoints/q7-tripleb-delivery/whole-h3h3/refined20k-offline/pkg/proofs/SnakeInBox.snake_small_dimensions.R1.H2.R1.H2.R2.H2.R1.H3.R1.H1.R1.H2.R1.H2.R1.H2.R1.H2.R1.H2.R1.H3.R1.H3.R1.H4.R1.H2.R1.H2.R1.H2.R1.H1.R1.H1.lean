import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc53897)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3184b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1be36c678cb)) (leaf 0x1da2c4568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c22844e821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xee19c31827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13b846))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11d80a)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1121ef)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1b432845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b22844c889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1942a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb5563234)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11f88e)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1d432863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3ec798db)) (.fork (leaf 0x13225c4a889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c698cb)) (.fork (leaf 0xea1cc2a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12689c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e638c698b3)) (.fork (leaf 0x16228448889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021c437831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11e88c)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e27c4888f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4f01e)) (.fork (leaf 0x1762744d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb956b236)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c32863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1da394568a5)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2744a81d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ca38c52865)) (.fork (leaf 0x2022043e879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea15422815) (leaf 0x120890)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b837)) (.fork (leaf 0xee17c2b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d897) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1d439835) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742a81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3646a855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e434839) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc05792f0)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4778e9)) (.fork (leaf 0x10e18d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0xe21b42682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15422843) (leaf 0x20230440841)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x85)) (.fork (leaf 0x13e2744d88b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10c175) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842f851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x14227c4e89b)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be344678c7)) (.fork (leaf 0xf21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc758730c)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc678af)) (.fork (leaf 0x1962ac45883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e234467891)) (.fork (leaf 0xfa1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1422644a889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf21d42a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15222414809)) (.fork (leaf 0x13a26c4681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc3d802fe)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b21642b819) (leaf 0x12581a))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1422744c821) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e324638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbc5712e0)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee2e45b897)) (.fork (leaf 0xbe1642b817) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61ac3184b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x112a23)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21e42c855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x10d18f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20238440861)) (.fork (leaf 0x1c62ac51883) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1151c7)) (.fork (leaf 0xee1bc33827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbf57723a)) (leaf 0x1822c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1161ef)) (.fork (leaf 0x15a2744680d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722d41c835)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12781e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2744a893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722a453889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1121cb)) (.fork (leaf 0x1d21c434867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021fc3d877) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c234467891)) (.fork (leaf 0xe21b435865) (leaf 0x131832))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722644b889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21d432855) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1742681d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c434851) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744d895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc357f23c)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f821) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x5702e)) (.fork (leaf 0x1762744d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba56d236)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2744a815) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1622bc568ab)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0x1d21a432849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744681d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c861) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16e2cc53897)) (.fork (leaf 0x1ae17c2b853) (leaf 0x122894))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a472869)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10210418821) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1141d9)) (.fork (leaf 0xea1cc32835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc728e3)) (leaf 0x1622b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63cc71873)) (.fork (leaf 0x14224446889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc157b2f4)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b819) (leaf 0x124898))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4778b1)) (.fork (leaf 0x19e2444788b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6354698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x14227c4c821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x87)) (.fork (leaf 0x1b627c4e89b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be36c4f89b)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc8589310)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x123896))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2444688b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3282d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1a432825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x10ea1b)) (.fork (leaf 0x1b22644a889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1d432835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb4561234)) (leaf 0x15e2ac4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2844e895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021f43d86d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21842c855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15e27c4780f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227448821) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1a433827) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x72064)) (.fork (leaf 0x17627c4d893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbd5732e4)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431843) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f63cc5d8b3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf61b43584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61bc3584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642a819) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f63dc79873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c629451883) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1111c7)) (.fork (leaf 0xce18c23827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d88a)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x114a27)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x107607262))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844f89d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1b432825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22e44c889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622a453889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xe21a433829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1422744681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc658523e)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xca18c22825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ea1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x1a228448889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c436831) (leaf 0x110619268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x18620c21803)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xde19c27847)) (.fork (leaf 0x14227c48821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5602c)) (.fork (leaf 0x1b62744d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb9d6c236)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45689d)) (.fork (leaf 0xce19431843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x17e2dc578a7)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21a432849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2022043c871) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe15c29817) (leaf 0x122814))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1101d9)) (.fork (leaf 0xea1cc32855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63cc6d8d3)) (leaf 0x1da2c45688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1a224447889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac33863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e42c839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0x124818))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e2444788b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0xda1942682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10218428821) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa25449815) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c4e89b)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de344678c7)) (.fork (leaf 0x1d21e434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x420740c815)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239471865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e29c4b837)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123816))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac3284d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d434865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1722644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2781f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a626c49883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b452825) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c32849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x19222424809)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846c8d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45b839)) (.fork (leaf 0xc21642a849) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844e891) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x6d05a)) (.fork (leaf 0x1b62744d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1dc33857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbcd722e2)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619431823) (leaf 0x128820))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x10f195) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6388f)) (.fork (leaf 0xf61b435863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc4b837)) (.fork (leaf 0x1ae17c2c857) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439855) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1be36c6b8d3)) (leaf 0x1622b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd219c32863)) (.fork (leaf 0x1c62cc51883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19231c62889)) (.fork (leaf 0xde19c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4d81b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43a839) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbfd782ee)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xb215c2a819) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x2023c4778ed)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x5)) (.fork (leaf 0x13e2744d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61ec39863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee35c5b897)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc758723e)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd259d338))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x19623c45883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c234467851)) (.fork (leaf 0xe21b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1a432825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b22644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21d432835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c434831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21e42c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f821) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1131c5)) (.fork (leaf 0xee1a433863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x6704e)) (.fork (leaf 0x1b62744d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc33837) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbbd702de)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13683c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x17a2ec568ab)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a432829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043c841) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x17e2e45b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae15c29847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1941a825)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e27c4b817) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x17a2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5983b)) (.fork (leaf 0xba1542681d) (leaf 0x12681c))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63cc69873)) (.fork (leaf 0x16224446889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c437869) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11e80c)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21842c857) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4e01c)) (.fork (leaf 0x13e2744d81b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f636c5d89b)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca38c62865)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x120810)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b435865) (leaf 0x106605262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d436865) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x110a1f)) (.fork (leaf 0x1722844c889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1d42a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb4d62234)) (leaf 0x17e2bc5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744a81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43a86d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11f80e)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642a849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e821) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xee1bc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x79072)) (.fork (leaf 0x1b627c4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee19c2b837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbdd742e6)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d439865) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61bc35863) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4c38b4315858e2c74161431396b61c62188cab70a760ea2186c6a70cb90c2e55b854507510c2655a854503c10c1e76e84df1dbd0c1679185a31e490c0679981631e690bfe558871116d21c4a17ec7e90fce04fa0f3c1e715690bee3d18b750f490bde559879316ea1e42179c93f0fd21acc32e42ef899e2cd426842e1927a04fa16fc3ab156d0b563f28abe82fb05f43ad8abc85a711bc28642c986c60d7c09e42a9957a12ac259807f09b60502153cab5032214f40d0425786ce095a14aca83104109a65398a5684cb08541664263884e108c0a041e183c22ad2130cabf14ba2e2c52c425f955e026c16c80f284bb1c04557425b92da25c40a142598e0a2aba12bc365027909562b8825387ba0f6c09e4251955e113c04880ee813f2abc227809f01dd093e1d883b7028109367aa8f64834b06946d7424b834a36b2124c1a51b55091e0d28da8848b06946d3416b82d63322120c16b198d08fe0b58cc4847b05ac661423b82d633020c4c189197508de0c48cb8846b062465b4233831232d2118c1891965064e0c98c9c845f064c64d42298326326210dc193192d083e0c98c948417002c6464207834630d20ffc1a3186507ee0d18c3083ef068c61741f58202304a0cec19d1805077e0ce8c00833f067c5fa41a7833e2fca0c5cbe5034e062c5eb41dd834e2f4a0ebcaad118105fe553817e83ab26dc55d41cd866a22cc55e41c794e619cc3fa41c586c214420d9c6c5152e21820d8cab70a760d141d141af8e5e1cc4565405980b2015c388888f156906966d180011b4906860ef8ab48337051c493894115720244043419995661e645ac8796832b302c60680a18cea028455c4193992205246494189995e32c40c2c76103262ad20b7cc9f161a32820b5ccbd02ba32fa081cc7d18f6313c5828c508017002c63b8c64801706bc08181a3186e065c61481a118320674604818502de06240ca819902d6002c7b18f611731002e0058ba682d705ac5da419983322efa0cac195179906260c48bdc82df05bc5f6418583362fea081c1a3032e04040ce819f1896313461d8c35184a309c60e8c1518062fd40d2818b030a2f545eb8bd1178a040c5e141a597ca2f840d241af8346065c0808c6118c6313c62881a9188e30d46138c1318162bc460641a998a2313c61c8aff1875069e0d38bc1028a2f0a0d3c185178906963858ab0834730ac0a58c2c832f04040d08c168203068c0d28197031606145f38be917c22f545eb8bd1178a04045e141a5833e2fda0d1c19d180906860d0819f03362fe20d0c19d180d067e5f7800317e106765fe814717fd066e0b7819717d505be0c4816f17b506260ca8189179506560cc8195177906660cc819b1ec23d7c5cb419b80162e920ccc16b1765065e0b7818b17b105be0c4816f179106260ca8189177506560ca81971ebe3d745ca419780162e8a0cac16b1761062e0b78185178d05be0c4816f177106260c4818b1eba3d6c5c9418b80162e820c4c16b175d06160b78bb7030a06247ac8f57171d06260058b9c830b05ac5d5416f82de06147ad8f59172106160058b9e82df2eb40b5caab1751002e5538b9a801300245ab800a82cf00245aa800a82c700245a9800a82c300245a8800a82bf00245a2800a800f0024594800a800b001456d800682bb001456c80068297001456b80068007001456a8006800300045698002829300045688002828f00045678002828b0004566800282872ab45548ac682832aac5538ac4827f2aa45568ac2827b2a9c5558ac082772a8400541399512002a09bca87001504d6517800a826728b400541319452002a097c8d9000d04b64698006825723340034129918e001a093c8a70005049645280028247228400141219132002a08fc76f000d04763b6800682371d9400341198d42001a08bc699000d045634b800682271a4c00341118d22001a087c651000d043632780068217192400341098c32000a083c6170005041630a80028207184c00141018c22000a07fc0070c1a001207ec0070c16001207dc0070c120012075c0070c0e0012073c0070c0a001206fc0030c06000206ec0030c02000206dc0030bfe000206cc0030bfa0002069c0030bf60002068c0090bee002a067c0090bde002a066c5e9001103262f28008818f177400440c58b960022061c5c7001103062e28008817f170c00440bd8aaa002205dc553001102e61ad8004816f0d6400240b586ae0012059c355000902be1a98004815b0d4400240a986920012053c31d0001028e18b8000811b0c54000408b860a0022042c1a70009020e0d280048103068c002407f8342001203ec19f000901ee0ce800480f3066c00240778332001203ac195000901ce0b0800080e30574000406f81920012036c0c7000901ae062800480d3030c0024067817e0012032c0bd0009018e05d800480bf02e4002405d816e001202dc08500010156040800080a701f4000404f80ee0002026c0730009011e0388004807701bc002402f80d20012016c067000900ae03280048053018c002402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x21a2f0c14701220f5c0434165829206340b2430d828e0c32179c14705e5177e16c82648bbb2afc53789e114ad17663dc820918fa31ec396872709e2054455745d388322cd420d45cd80d2017420b45cb80be01b420b4259955e1bfc5b0825883732aec4d28b6d135906de55981b7161206e2065c14b019517263d38ab48b8f1eb455a45798af22afa2bdc57b157d0fe61fc8ab88b8b000445445c393f22af20b3c1670bc503ce0798aae8b771bf455745b78dfe2aba2d9c14b0d4916be4ac8ab8863f000418f45ad92b62ae22d5c0030cad166e4d68aba8b27269455d458f934e2aea2c6c14902c90fde1fb8ab887f70fec55c43fd87fa2ae2200c401157111b60af846c87ff0ffc55c4587828e021a076c0ed155d03be0778aae81e303c455740f581ea2aba018c1450061078e0f18ab48b0b26ac55d435d800a0d72259c4b3157912a62548abc895f12bc55e44ad895a2af2258c4b1157906f60de8ab28b0706dc55941bb83762aca2c0c1490e910c3e003830e8aff268c55d43a5874a2ada2bbc9fb157915d64fe8abc8ae71e5c55945718f222aca2b7c799156515ae3c98ab28ad327fc55e456782ce2a8a1d6c3ad156d0e8e1d18ab68acb296455f456194ba2afa2aeca55157d15664fa8abc8aaf297c55f455594b62afa2a9ca57157d15462b98abe8a9f1c5c558454b828e19722a4c71b156114e63888ab08a6f1c6455845358e262ac2114c7151561002600485ec83f713842738ac8833f08a40fd8c85190e040c5588c6518d631540cf8533987230ec3648aba83f707ec63243719cce0dc473441b5836a2aca298c36b06da04f2296c5bf032205ea223cabb0a1e143454d84468a3333fc3db8d008807098c201447b88f604f228ac0090baa17b2282c97b13062b2a266c4cd17c507ee0fd8c6e860b0c147944503860a3c9a0cac195181d125e24b8c1e8a0300fc026838a89ff09c4587827489fb38541dc8e1689f7353441b8d4e89ef399c4b98e6889eb272c55844f3871202b41c544f18f8208440a18005028113966c481f51b0d137e6ad8d4d164e353a26ac97d159512ae00083d30255111e1b789a288830d14269442587222b7c1c643a9890a0c5e29e829483cb079455a42958a1e2ce4283420b957a0cc42d084aa81ef2abc07b8adf01e507fe346829483eb225455841a985ba0b120d1c68d0e21065e18b8abe832711044b98ab8831318f40bec3a9156d05ee2a3844682df051430d416b82f605f45594101884a108456440e19576269c5c189a2801705bc26a816b03120674656819303fe07d40058101032e068c6468c8f0352082c61d8c3918fa31ec6058c0d01c21b44557420b9826309c1058c3b18fa30743848ab0841730d46118c33189231746328c7283eb07d4621820b020631620ffc20b020607fc62e8c750016323a26acccb19a905be6748ce709aa335c0b78cd889ab06746548237048208be6658cd2833b08bc26a81fb18ea06740ff8c5e89ab322c0fd8c6f18c907ee0ce8c5b18b206a40cfc18b187d06760c581f51889062e0fd84d509be06740cf84cd0315137e0ca8c1089ab125c61044cd956e13345588be10c7a2f7a266cab517c201845ef44c79b2a001c6cb44c59b9e00146e844c39bba0dbc6ef44bd9d2e0c6c74c445b897a116c55e8ef9142e3bea25ecab31df214b477d445b9df2147c77d4305860a3c942188f22860b2af41828f2508b63c8a182c305157d12ee7a281671e8d081e7a680091e9d07fe0fa8c49040e125c0cb8c2483eb07fc25d819503e912ee24b8c22832b302c0ca8aaf013a303225ccdc3068e370225ac099012a2ae44da8aae8943061c0f581e4893735341528d4e892f306c1a48c1c88ff31ec63e873d0e72050a23ecab907a60c942004477957e297452f893d05f911ae55f8a6f0faa2972095c33f06d60c7a094cabd025604a44fa44698cda1fd2233c6a90c42186a232c9d911890f4676e84e51dbd046655e89fb16fe27f208acab1022a046438943c787a20f1c0a0446381560502230ce671cd20d344c28ab888bf2afc52a8b8514b9071629d81c488b7163c22cc4311579112e2bb8abe88932ac4362888d0e21111e1a284c8888b2acc29281b6887b24ac55d443194e2164c55f442b95621c5408984298e42050a203c5170a422b221fac703155d0fc6579827287df0a2c0b9827487db03cc07c886b00822aca1f4c599051e09c21e2c517078a0e4210bc28b042e05a413a43e389b613740a043e181aa035c09e43df891e123409e43dd956e0eb418d436f86de2ada089cab10e2a044c38843db80ee021426743cd849e0e2a1e4c95715710f0e4fb8abc875f26a455d43ab851a05021d3c86b10da2abc22783a1813603ba1cec981130e050a137c26f15da09ca1c3c7a315690dee19e84db06ef134c58984cc86eb1f243e68aca85c324fc17043059e463c941828a7515710dce29d850c86e325dc4ba814286d30e9c55b435b9a0a346a148cd4d0522353a1acc4810a76141a1abc53d0a0d0d5639187c51135078655a81e7162607821a9c74f0e910d462838b490a15058678681611e1d0d3e59082c4869b399c2148e68869729645be8a5e86931a3c55843379c72393a19acea302be3a9218ecf2f06390c8e240857086030c0479c431d86023cda18dc461156d0c6635686fe862f15ec58f85708627) (ReplayFast.packedGroup 6 0x29404441158e561ca4565411182220452378cab50f5e1d742e3433d8992134419e808302811bbe17882c2822f1ebc0a14111822e044429a46ed9da23b82100ccff0402340226ec18709ba0bba375cd4d107e353a0d3c51919da09120c5ce471cb639ba081c18b0206069a372c0970ca51b8e70f86e19be6382236eccff0f8e340236dc875038d1b6676e8a111dbd1b5e079802f01dd1b5667f81f31a0110e673384391cd11b4e7608ed08da333fc3e08d008d9f3504360cd251a591af66a688411a9d0e76733839d1cd108b60a981408237209c08d8820845708ac116813c8d77087410f813c89af136426b46af95061a340ff811b104d16b641786ae822b04542d646b798fa31ec35ac15102ae0502358c581027d1abe41a8aca8d53397c73940898112161a353ce731d051a966d881cd1b651a8e29d8510821b15ac086856e8327064c0a041fb83f605022b8c7590ae1135e26b8ac88d4320cc0a1469f85f22b2234ec7730eee04fa34dcd2d1a811a6629e85068d2f20cc41346958a922d94114468395621c7c341854e8d272abc33988750b751a462a285068b4b21ac33c44598b4a1162347cabd0a4a2acc3ac8a170ae90cce433866d10c107360e6833315711a26292804107111a162da85c10ab919fe1a485388cf7219c33cc77510c119de55984f30ca6160a0adc3490a7105660ad8159159119d63bf877d027d0b3e17882ce8cdb1dec3bc813e8cd706342c64663955e19bc38f825c825b15d409683c28cbf121c2378481157a197653785528863157c21840a181422aba0f7cab303de00fc0db465b95e60ffa32cc591086310c42a9447b88f211ea1d0caaf05c60e82105cabd02f214ac198820b168e12a232bc325063d1956194831e891707ac0f782628913122c244813c8ca707ac0f781408b47026c1fc44318862168c55e465195660b8c0b681b48c9f1af42a5464d93c2278c09f4227844e05b41364451936e114455c464b9ce639d41a68e5b0c9338f472346478a3611bc0e246458a360d8428646438b7e063c2644641812e03ca31fcebf1d9d091e7598e8f048d18ee7358e7c8c73390c72e46019c86395a2fdce1b1c61077e0ef8e048bf337bc70244c79bde382a261c4c7098517de6a98d668beb354c6b645f388b634f22f8cd291a7913966948d42847708ec68d420f841e33da262ccdd19ed12e61078cf0848b337467842338466139470e423383be131470341df8972077c11982451b7112e625c8df083bf13c40ef85fb1afd13c626685f91ad1133625d85f71aa912ee22d85f51a7d116e22d85f31a55116e11d85f11a3908ee11884cd1a0d08c6107823b19e5083e118820f19bd0d56439800706a9021e0a380d5012208b404343058f7208242784303950a230a0c0c3030301062e0c58600834f062c63581a70976320a118c18b0462116c636416182c20c122fec5fd060918de76d8eea8c673b6477546319db63ba2316ced91dd118a675c8eca8c4f3ae476446259d0e092a30ece651cf1186e7318e788c33399473b46179cc639da30ace391ca1184e7088e268c23384c714460f847e37ea0d2cd73034918366ba81a48c17352c6af46099a92357a303cd4b1ac118166918d348017002c689460380163442300cc6b0461062e300818b1881180661e8c56840f3cf410342419e76081a11bcf3d1e8108be79d8f40833b067467d41dd833a33e2005c19d001633f20cfc1dd19c10676300822f048208dc0cf819d195518060ee8ce48bff077467142079e7e081a180cf3106010c1678f83048a073c6c28141619dee05822fecef502c1125e7798496897b3bc424b424b9d2a092a124ce9304910cd67488335097a3a7219ac3351d51139670184c5897237b211fcdbf047d08f66de823c846b36ec11a44c39b6e08ca25cc245098613146da84b91b8913162628dd28987130c6f041a59b0a069210dcd83043507de6c081f6898f35f40ef42458bf609142638d7b09ca362a263c4c71b3117ee6b285f99aa217de69d85f59a4e17ce68c85f19a061336677823b841e336a118cc81034d083e25d84cd047608c46518c7f041d13366658ccc897731a422dcc3d18a506565e88194849b2f3c0ca4207849a081c25d8f4a840f081c7a9424d849a116c25d8f4888b7081c7a8416182c23c2c22d8f0082c3058478a4497892e3c2422d8efe892f0584789424b849612f4750424b866a3ab2124c249097a3a7a124c3351d55091e12384bd1d35091e19a8ea6847f08fc12384b91b99091e2628dda847f130c6f4423d847a08fc25c8dca847f13146ec423d8986379a11ac235047a12e46e4423d898a375a11ac4c31bc908ce11982350972371a11ac4c51ba908ce2618de2834b069411984e51b2508ce2638da08437092c10d84e51b21086e2638d9e83ef09240fb84e51b1d07de2638d9c83bf091c0ef84e51b19077e2638d9a83bb077411f819f194e08d20eecccb19a1069e0d3823d0466086c65241a79996333a0cac1f7092e06540ef81a703ba13322f7c62500862aba2f6cf030a7e3c122f5c9e30ea21f742c045e99d1a3a2c2f48e8b08a23a322f4c1d51571095655f85b504a9135654c850a88c3399c734846109a9179e0a3866b0cb917960a3808f010d0fc62da84408257000409543ef851605cc1f883ee88cf0514233435382920d4a2f1c1470162))) (q (ReplayFast.packedGroup 6 0x10aa32ac51b0d1d193e3ec86690c9d11ce23983430ca9169e22c85a6863f0dac18f436586ca120c3c644678c6a119a23ccedd1dbe0f443f9412b88f20f4c194812a8cd71214335454381ae1c1228ac54305f21452262c19509890bce333868b05e5215655d89b50d5a0eba320c641155d214e2ed855490a322bc4b0484f94e61552426ca830aa9212e2418485027921263ed8552908f29b455f48458c9a1592421c6b91083221c3f285a4907b095c41dc51b0a110c7e241831e84933a0c124483980ae00c241bc2d904e120d607a8afd01d920be1268626879f37ac6f943cb87960f3c564463d846208ec1ad86d519d50186030863d156920b60b68cd680c726d41d7405d80ba018c1384827955e025407b47899cde0cd63c48e7f0669208e5038ede840733fc1ba8d0080e333fc1018d0080df01c4143406980d201bc138406780ce01ac138425d955e09745ac83f4822f1ecc08b4821911221823f0c7e30fc204fa08ec11d02851d4e010801f0d6e2abc3b28ab08e533aec7608ed70c6e17b41808729063a140c353c753097918ee3538248879f38541e78e168797385c1e58e14848f18ec123480f92560f5455c47dd8a4a14322bccabf0aa22d0c2bc41bd8fba2ad20ddcab3037a2b8c0dd46b38d6619943e9880e89af135c0a7815507c502d605a8140903734e427d88159a82355a409c53d099e2cd426844a189422ad2408cabb0b362dac2bf43ab85160eaa2bec5910af9203e49a868b0a95202e0068367006e1ff2404c0370711137e6ae84df1a723502403cab706c206c2161c2cb15fa0b0a401c21507d1200655b817d16620da2189c31315611ffe19f83d30ca91ff609e83e100611bae37586bd02851fce2758ac88fe32aec49389b50b25119e3bb8466871b2acc16e858287170e34595838a8a03146c1e644f389e614040a047ed88a20eba3f5c7871d891f762a281a08f930cac0a047c596560ff23e1c5450c891efe29e84c889a314f426847bd8d9a1b2c09f47bb82d6156220cc4191662105a3dccab908022bbc1fd47b59572113c04d83fc82bf057c56545698ad22af2050cab7156a01442a28369009a0c2204ec09d01411eb655985250f591ec638880030281170e1d783dc8ad3170c5b885688f5f000c21981408f5b01040da43cd86c20f323d5c18d09911ea60b8826c8f4f05b4171826c8f4b113c3444795807a113c3ca47a387822b223d0c03d07151e7e02182f68f3700f40a0479983ea20a23cbc3fd0802024c192813c8cb702641fe421181de019c078420999fe34041048211028111f61e983250cb611f2214c71f08511e56198851b07111e4e0da807b0b0514de558822916c614da3c8c26d00fa09c23c7c32b0721060e0b481830b191e361e983430cad02e605c81408f172acc28d8abd0eb2285c2b5467b911a19ea3b5ca1706c2142a030c061156d18962ed85d70aa517fe0818c64899b2ae426683f68bd32ae404d876b0b42133659f83f882bb05740a1424d8bd21892123c24d0bd2091a19ac5e9066906560ca85fe89871a9426142358d4a08d2022c195008a13346b6423d8d4a08f2307c6a50c1d07760ca81dc833f06540cf420f808a0654107419d832a06720efc045032a1a940ef45f3832a01142f944bb832a011425d4233808a065435282331c6112e60228195097113c60ca804509e118160228195099a359a11dc195008a08ea118c195008a08c2081c195008a040a22dc195008a116c6a145fd801618122f6c5ed0bf905862f68160892f17b424b44bd8bda12f2314c24d0c51189e1268626849317a4124424b8bd23a241254789849a3ad23c3c24d1d6d1e1655d86bf127e15fa215cab101f618bc21547838e8211b4564478195660b740da4771925a24bc09f40af815e05023b7c03701dd10d66a682a31a9d10b6216843515911db61db803d071d1dae55c809b0b420fda3b4cabf0fca2a0c2ae46858fca1a123b3c2d905891d9663e872718f5062e55c8e3f069a062a3b1c16b0eb209d23b0c14f029a101a3aec64d027e22bc500475b8bb60eba3abc64d0c0604fa3aac2f105951d4e7738ecd1da11d4676e87111dbd1d2e022819504620d6c11d851919d91d2629287478a122d2c285474585ba0b323a1c38b0e830ecc1da8ac88e7f093c19d83ac8c572abc0788aed01e905be315861f02dd1cf6292850c8e773b7c4f28edd1dbe27a4388810f0ae50e865578041089e0e8239ccab505e21cde0c881e48e6b0bc41664731956e13f4711472f89fa387a395c3010a060c74394471b86360e8a301cabd14da22bc1e1400b832a180c3958ceb0bde1c6c005472b83ba002a2f7c6d519ad093675784871d61065664f816b1941011602281950bde0932022cab3049a01140ca47299e86081a38dc19f03391c6635f86870a9503ce02f805d01e51c5e29d85128e2b146466c4713868a012e29d84c88067012c01980308e23284450781428e1f0d2434684168e1b0c6c4e5841c8e171b0c31a816e8e13015c55b47078d7e1b0c09f4705806a00c2085c54f021614e2381ca830b82107234bc6810d2d1c06391872515951bfe558871f0d02152237ecab10e3e1a042a7404980660124018430d8d0e0c3228fc51f15791bee55a8057156a151c0c881a0863f0d0418f46f7807200c237acab10d1a0bfa17dc2fb15691bce1f182ee8113) (q (ReplayFast.packedGroup 6 0x24666b581f6922f0504127835c922b0d6c6978d408173107403280b89227313c5578ab118ca1d942f94911849218b43f58ed51dca1cae25e872a8fa31b8c48144f189e2130a281cedd0e223b7a22ace491cb6218c2818e6e845b05341164031806e00c20b3c2e708aa059a0efc1df09fa10f21c4c5f9087903963e887d3027d038e07280e30711243e002842884b3188c39082588b031f9c257c75f0b010b462578abc85970bb416882ca8f5f33ac3d78ab48dc7380455b8deb09fa1b8a2ddc9b50b751ebe25c87ae921b125c395490b842a1d52484c439028210ce73384331cd11ebe1ad87150a651cbe7008ab71bea382439746679cce39a421c87af07390c36333830c920f18d409f49059a9a0a8c6a7458d82da163246ec14b0285235e0ef843c885f399c2178e688e971f4c1864503869a38f218ec503063916164da891f0d5a272c2c2463d923e272c42a453391ae14cc31e472991ba1ca22fdc8d70a661d2a21ec43d0bf5011629988d70089185621e8614866f10f419b420f8a66083a0efc53311ae077a2f9c53311ae17ca25dc53311ae12ea25cc533097113c629988d709e1181629988d70c0908ee29988d7047508c62998230820714cc081435b91ae0d6a22dc8d70a66116a2fec8d70bf9002e46b800b1a4634da180c8dd06010c7646e831c920710f471a490191ae348247fc8d71a3d23f621e8e368d4320c4350423391ae10f42998e0104651cae46e81610e5523ee1488d388e231f2c0a5871084a7116447884cc844b06143894197957e065c112825291f3001c56448f7839a109247acd591a4a17c2448c8f1112123ce1318ab891e329b404d8ab891df1f2c26547bf8b7e1efa476c8d70a6612e41ad85ef047523ae14d8ac88beb17d40fb4849957e29bc42448e98636272c20a41b58a5606d20b8c1711129239e1ec892707fd238e2aa8b8d111502d616088e3052a14ec55b404780da011c05a400988ba0022472c08104e9238e242848307c1238655f8927109d237e2da87e5157d237679585c11e59137e6a384de91b719d4446886091b30d242a442a385460a7c0a048d79a2a088c68b44b39c2a0ee470b44af89662c3c25748d5875613fa01fc03f076e0e2a469c7eb1da92026227880891a3115c14748cf8bf218062fb84c28a03050401e8500810f02c41eb80868bc704f41f082530bc5091e30082468bd3113c2f448cd8a4e142a465c533156231943b282308bff17fc299c533156116266978d410b1123263648e0c918f093c14c8740918b175c45f48c388f61432460c999134214e245fc5250a1522f655b833908ba0eb245dc1590451122624483450f5517a655c83310bd10576219898102b90f1e70a83c71c2d22e60fb8d571ad522de1e9813c8827104c59f841484cb0b5c13248b5916a1572352c18b066907de35281f689871a94261421b8d4a086a306c6a50c19069635281a483bf1a940ef42338d4a08ca45acb790aad22ce55c814104c60cac1ff48ad88b2155a455c0ab082d05760ae81409153113c55c48a788f6146c28946e588020ff419586e48bd71d7c2f543d987b224ac55c48a586361c3403280b4823f04b408f8142914711bc28e850c80b7014c02d841280cb10740328412914316d42e085608f170b840a4878a913f2afc53989230ac922762a283508e63383c3984269957e249c134489b8d5621a4430489989ee394a360cd5b09be13ec3604799858e0d3c3cc4897957e1f945498a810aa922562d0826c91231164537826c8f9713b427781408b2711442278593124e2ae2284c5250a111dce67f87cb1a0116261488d568adf149c28d8558823b13bc3b9410d821a04742b741678b12059a0ccc11703311ec600281428cf72a5c3ed867a8ee713b43d8474f80ce209a358c04b0a7601e603c84d281b71ecc30f857281a7034c06d87730e9e1d7c358430b956e093c18547bf83221efa147c28f05122b22445cabf0e3e1572331cab505e20a9a1facaaf07ea2d6433146a59af20b946bb419d8d4a06744428cf4833b0674686488599fe34046768b1919d510f67168e2b07b210f455c46b18c9a1ac2399c45914da0ff2396c72d0e66050a2adc4590ab615820dec1850ebe06f2440c1f511120c52351caaf05b20842085c68d021507c624086a283db07c40f68ac890ff05041d5809910fb019c034805d019521ee66c84c51566342468586d519d609121a7c34f058d21ce16b86bb058921be55d82e905c215fa167c215059d21b6355886090cb0cd4431ce6f1ce213dc729860090bf0b641f082c480c30184558485b813609b238fc3d9157219be4938aba87eb2abc337871f07e909ce1398af304e9182e493860a90b32aec49989cb0afd215e22c87428fff353414f8d4e8fe72ae41ff8af308011f662cf81668f6b0c6c4e582630ba5182e53687428c0f182c3038d4d1a9e35145938d388f0f2af453783c28e872afc2a98b7b0aad18a60b881648c4f101c3a1424d849a18a2125c24b0c5108d6125862683ef07dc11a41dd83ba3432352c19d1a1d18a63c38628847f1e1c763423d847a1a9411f8dfc8f1b08f46fc46c9847a37da174c6c915610b961728ab305d221ec55746c78d8e2ac23aeca6d0eb91e2e298813d08f61ffa3abc75715791c1618d88551561168e55c85a10b451a3e22c87b48d1714943c5442b81d6) (ReplayFast.packedGroup 6 0x143472983450b8229f466b851709a61ac438989a90eda03cc18d85891c7a097c056830b0282018427388ba8b1324242a28345135231442ff81a7032a06746998d450d82002c3038deb0c1e145c73d8abb155e3aec18d8457075e319437289af1366080c056895d02820c2c27381d902b233b42fd85f30b12179a33fc67f0bc103ce0798141032d03ce079882700da10522f3c5f50436179a056caaf05b21a8c413838102a202b440049a983aa0dfc2e149a58bae26920cbc3b1032d269624089a4934f0cdc30b49a58a8a141a4bdc76b0ead173e46883ac876b145c1da842482cf173c0b3429787620edc14b47a3891e269224dc3ab077e0a3a14dcd4d1a9e126c482829b077e1e8a47cc6dd0ee6050a06fcabb152e2afc24080de8d3f0bb434f4297853a0a5a06fcabb152e26542a288f906da037a47cc9950a8a141a0cbc3390759037e55f80df032d21f63b081408c3b1d04203839081430d844d380a1090e18742378abc8c3b2aec55f8a970c15179e364861c8b7b16f40044383875621f40a040a18a8a0e0c283850d0ef21dd43bd88f9134e2ac455f877105720b0415689c915761b141a28abf0fca151453689810aaa051c3f186870bce170438986b1031a26a418d871b07ba028402b897b114926a655d83af08a226a24e4c7c3157925ee046813c90db2afc536897a87072ac443685450c8a269c55f87e5111223e44358aaf016a0d142a28abd14da155428685c109a61ac40598383070a1a8c0a089a290db269c55f8927157521ae435886c91f3269c55f8a971575213655f87e5109913460c884d0854f04f402b82a686d307e40a0415580a20da20a7c14f02aa0502427cabf0fb6213a30ecdf30e62383c48086111cbe185430e88f88ddb01fc13542a19d9a0c1c376429d85420a740a0451387be144a4e3c1a70bde256a4e0ceed0979208e4118edc815b018429b40a9815202b40be487d812a21f20b7c16f027d26fe2da8712937b018440049bb80c214e24dbc0b1083126b6172886b01dd26ae6968815902a24620b3c52102cd26a61c280ee834f13144ad81a711fd269e24085d70a8a0d8428340df8b6a037a4cfc28b133d26962a28506934701441db8800933f05dc137499b924e2aea4caca9b1575264e6ab821a931f20cc23449118d9224424c3c5ff130d25f672d8df512f9263671186149317180427d84c29313130c2f984fb0c01261e262895a871b0e34559466f8bae19bc55f498595660b8c3d647818d7a10de21a8304885f39a421b842e8a3b2acc28e81790f0118de75d89011cbe186c41786369307095c2844967956e380427e896693032afc326860a92ff1aec42f497d9c1224aa4bdc64d0e8510f621e85f90c0220ae3758003120908de340882a840f08dc10349798d0e14e24bbc4fb0be925ce3c68e0c84ab0d2420942418f260502117c22f0481065e2da819704a9206e40d89188e5b31f43968c7a8aa32d342a8496582060912488ce0d11fb388c48048eb8b22026c138415998fa056463d48c78f9e226a31fcebb0c7d202e31c88648f7b1b2c3de86750bd51cae6928d2d09ca2592133cab305c6099c3d647299cc239ca106ccff041a3402261cd250976180447d84c2852f231c14b87408dcb35346a7849b11d50c161828cfe823b3b7408e8ede8c6f391c4884629847e1ca476a83071dca18dc39545c98c5e1722244cab9089e1b9206fc013001e1222069c0df0fce034a23ac475043a18a2306c011001e202a11ec60d047906960d2823c8c1f18343074301834a183a11bc301046d08be180822e8c2b23f430a495591fa3932480c8fd1c9507760ee8900833b0674480421b9ae2086a47fcd0b11fd178e11585e2914b272c45243ed85ca0fb212cc259155d238e4718abe8cf71b1433d460b8c162afa23ec47d157110c624384308cd324a4334474b8cca1d2a2c2c585157518f631e8aba91eb01840fa822888e70f4c239417f82d605fa0ebc34703ad115622a818a8b13162447a4917811e09b2302cc7d18f625cc35b44c38c0a130a488ce731cb62552065c099019523e64178e73122121863e788608c77355c2fa41f79cc218ea022c04503ed21ee1ad84e488c3098c48b442f885e23e423045b390f623fa282c5050b65240e7108902924b13ec6ab470f849e0e4a371c6e31249107620e870f06360bfa4bac62f0a9125861ad89611a01044608889950225193e343864e92c333644b08ab28bef17dc2614973800a1cb24b8cc4f155e33645598ab118ca1d94299496f847e3b522fbc9370bed25b66f58ab71c0213f41c4496b99b22acc55a8ced0daa251a0d4c3e10351259e704894c92cb23d41488d56836b2acc02081b492c7054c26b496186b614cc2ec8cfe92bf35bc10d442d885a10524aecedd0f963b7a4adcd0911fd1e3e1d8878e92b313bc4abc6670f1125561248e6f0fd60cd43944305860a34024a8c0ab050d19a633487d2929b387c481438d80820e3249dcd571275251e122835a9283391c72d47d38fa61c621aec3b106b924ee7048d6b03ee37ca3f1c7e3061924e61ad8d2e926f0d6c2f8415d9cce39a421c815c919f233c21e49359bea38220aec98702b924c672d892b9c3e24964818e468e5f1cbc48141bb95660b5c0dd4921920a001437548f59a5e23d248ec00508fd23d669c881b1a8223d248dce5b0f11)))) (q (q (ReplayFast.packedGroup 6 0x26c409b8deb150231942d289a904061d24395860f19ae086c1b486c91be6383c39886110c2a18dc4b34a438f76120455f4a2b8f7628ac2408abe945702d41608aaf156228ac55b83610e9128ae55d8a9715661dd405647a18f420eaa4dec0ab11e525c61b088c4925315141b088be8fb30d8445f444d889a1f62031cabb124e018a1aec26306560d72200c401157523b622e8ac88f8f052c089824f137915f62da857c86470c8c55f47bb8f8e2ada2bbc16b0f762e342bb47c7858214ec14a4657867e195a3b4c92906191cfe55b82c10e7e14ec14a41f383e61f1c559473f89022afc39f8a9715751cfe55d883b157a1da455f43bb93460eea2d2cc65156223b42d289708ca72adc127854702aa1cfa0bec24f067605f20ddc023003e2acc0b98653037527161d88a2a8a9f2ac439289c50a9d21fe2a2876a8d2b1a54558455b87620edc43f44958922125413641b58b82156a0bccab302f206d251ecab904c61f1241dc46f10760d8455b491d8ea61b7448e820088872ae42ca844307ed28ee5038ab490770b0441d490f921e0502476cced156a2abc627876511d91c5e24087168beb092419a824b0be928e62928361007d12262448582946f0f841a744af8d3a12ba287c5d70a1d28c61b08ab6945f24fc49e866c913b0d8444e4a2d824e06e20f5cab30a4a07ac0db4a2b86560e3a169c51b05a50dce24383728a47114c291448b956a122c0f345e98bd22ae21f8c53b09020fc2328c65115650c8e2da83228def0d9c37b4a298a621a42513c5310a0d237606b80371071079e55a81e515d2079a410c6dd11ba08021b8c7e51041064e1b880030325288e32688488e2f14941b087168d9b026c4e946cb8d9a1b2c32687bd127a212250fc3d50aa5287655886c51575286e55f89270b111bce23786f28e7f1cfc0a04a19956207d434685388adb088c2b647878f0e2af250bc2d90d760b32508c33514130d34737456d8ada15722a8c09b04da22442c88556819702ac065444b957e1544225450f8a7a120428747af81422aca39bc4850a0d19f655a853d0e6d19861708abe8a97198433e854a8c870d1432145fb8bfe1eba299c5fb0a662aca479c01f00321c7c49388f3083103f607f80fd0e5a2ac24b1cab10d5a272c189492587de258a0eec1dd19fe06740cf8cd919ae2c5c680461d86c218721b4c36900890a9e1538ab4847708ec49247b984761ee24f6c9ed157115d62ba8abc832f065c55b43b586c20ed2503c6ab0b49268e4d18ab6918f22244634a038a7e287a1a5c34b157d1c6649f87188327064c73349d593aa271a0d3c1a70b65026604c87c49403007400c820093ff008c00f82008ca30104328442395720cac21187f293fb010c07749fb88b229bc47887a6805b0eb401683a293f3146c2864567942a29a42b34357890e0d5a1f1c3e31571225e44b8abe8f5f1ebc4a349f7971a157243ccab705be2ba41d6456790f2159a4facab30a4a01042278793079924367708f17121927ce2698b15099d148e29187d8832739a421c819283f331445578c6515620d6c2fd8cff1a021b740fc860483bf38040ef496385ae00fc43f45a38fb629bc2b044d795720cc42d143e3864a0fe20d6c4d712c605341f141ab835a06ac077465b95721664221865a863f0c9418f49f18a4a0e2a4f7c1e5005606824f6c099084e0ff21c6cab30a4a0e324e3c9c70b6504b655e875914de04b2426cabf152e1da6499884d171a1da24f5c64d157d279e537856491f729b447d49e5952e2aea4efcab9089e00f445945758eb229bc2ba41e9827a015c0f449dd86c22ada4edcab907a60c941ff49d988b216442b043ef842a0b5c1f749d7956e0c6c1ee8ae905bd147e50b851e93ab256c28c85b2928f33ac55a8ab319ae14644a3407980f2132242dc2d90b22088442d49d3844216443c847198fd21c6242ac4f71c7d1f8e3f181408f930d1435842a9957a050419682a88f73249448c44b5886a0802197c92715720cbc3dc4401924e21521ddc4511572098c3e28401096a1f22147c3bb051d273e21183390e191e1e3ac87868913122c24449cd8a8a0d8439e41d18a7a1cf20e7c1d1039e0e8a1d2cb37074914262eb8508939304f416488388f8b2ae43e283fa938f065455a8ced19ea271a4d4cd2d1a8e1b020fcc7b703f22ad24d2c061036126062eb8852883f16fc20f49258bfe065467a895b1a5e116c492804486870d0c24187be92ef249c55d48fb957e2a5c4938552885f10bc73348bb89060d5a1b4c4bb12ed08260498586840333fc68082091566146455a820106d1225e3f2855c8f731c7c21187b890d7098c3dc463f843e1d9a314c2230ecd17d67668628808b17fc0ca8cf512b609141ad872b1a4a12ec02288fb0be9125e29287168543125c150863f1dc521863ff860481e71b1407940a186c202823f1c3e30676134a050c0a108de02842a2851b0a19162655f8a6d0b110dd64e183748be7267c1c145a5911a16922f3c6e507760a6a2c4c64d0aa503ce44488608143028455840df80ae04f2056c8890fca21aa050c0a101be2af44d28abb157e249c44487e50fc626043bd886a81432ac455e89a501be0284243860b1575028629689a5157e2aec49386c5155e2af45368f1701be02842a28d3911121f9442688971d9a1554776873d0d220b6416085d10baa) (q (ReplayFast.packedGroup 6 0x83a364ce2512011b0671289548c2b389430a46579c462552308c78d0c2117fe3c68e0e8bf71b2430845f18d92383a10dcd590435178e6ac891883bb077469845b983ba34ca005c1dd001506760ce8d308b6706746994533833a002a272c53309c9168e29985f08af314cc69744c58bfe13120cac5ff0329040e08184c48133026455c44af8d962afa1b4c7d71115039607284ae847708ec1b4456d952e210a1ecc93307b1152e35f854a8a4723ec55f451d926626f2284c5a3157d123e173852286c70d8c46e439f926623ca1c3c835155d0dc645a8abe86bb01840fa8228861b24bc186435b83ea0d242a4433386720d72167c4870ad909162438698848337ac055411f8c0e047a0fcc21100760904387411f823e06920d3c1030329059e55c844f06561332055cabb156e0d6c0b3819f033a02ac6328103034e0e7c699860f1352137c6928d2f0a7e07e416c8c650206009c1b085d7059e251c28483df091a123c04785e283f3067c0ce8c650206069c1cf860f1a6626a469287cf1562147455f8a971562319408181a7033e0674699839f0c1e22244d48d250f9e137c69786c501562ad4676896b048a219c0fc83710ef21dec41082e115721d2c1c383330f86177455e451d957e19ec5598041152e1b1401383610a4a147455e837310d6212455c893d127e0e8443488da8a7f34e427d81a0885b025c07c439b865a10921adc167033e06746b18301073e069c0818c6482cf336455b8167032a0674005835b085a2adc66b853f19b22adc1ad80a11572335c50e802702ce06540ce80ab125227344ca8387138e21041cd453f8bf62afa216cab50e7e34cc303860f135234942168abb0cf62ac2216cabf19ae175c38b439f801634cc3034387801634cc303860f070e212c0438d3887370e8466b43879a663514360435b82ce06540ce800b19ae336455b80ab1ac60c044df86071a661cfc10a82dd05e20b3406a884b1399084e1e9865682cf040c63240ab95760d8c4e485b3139206540ce800b06c626e40a28d6305ba23742a18ab519d601845588c65111a33d436289d51a66181c30789a909be349469786c110de351469c821501562ad444687750cf62afc462884f0a7e0e1a055ccd902f2091455e835b12c233fc680820d18a2084c37f83050a4a099c2bc877d10ba2824055897102ce16e41cf839b0a8210b2504cabf05c20dcc424457990d21f3c46381b3132a15e455f45b3860206540ce800b0c0e34cc2d988dd0e7d15e624085789393040c63249bf9a72002c304860709f6349469849b9832a06740058cd7034e34cc303860f09be23744a38d2e931712ec4c549b181361e9a137c08504dd0a7e135829f1051218e31c8862921f008400c82d90756025410a84fe921714f445f424195660cac2928240920738fc55c863914111f0624382948c6f3b7476f8a0f09da33fc6808a010c6e140c55987c111d71b5455a40cb851a109c065489581362252407c80f11c71c7c55f474d952e2a6448544af827e1d3425748df8bae141a2fcc9031c0217e2456c601115728043b9892089af2ae422784d6913722a41f1488b8efa226a0ffc88f0ebe07fa437cab11396046a01cc13d00722722186c7e90619105e05284168edf2abc04d844f05b21dba435c37311f515f624085d70af9213e0c28481137d15f6110857c9077212c38943e981360fa241cc22f0bb6081a410c0a1147515c6293851b0a4a2af455988750ae115f61ea857c90132afc491884e8f77380455b84fd0c2500d610f821d07c204f42988035107117961de828e88371aec2f243d987b2249c20d842715711ede10f85308e7f2ad467585190b75047e4d4895e8233047c08c41c58a3e0712398c105021215ca2fdc929169e27322a5c93f0a95026613180990281158e2fd85f08697121c2e0856306951cae1b089a2804f0d8429d80270582141a33cc02d028118463088e011c190c8655c83210cf11b1e2ff82448d0b14942864679804600744358ab88b7733d44ad45ab813609c447588ac8b5316844cf44c1910e19e219ec367101107964f7833d03c90d76011801d06b9107620e8ab0897f16ec5574319955e10a418c42bd85d60bd456442b7889e094a109c2130f6e2aca155c53b156d068e3d985aa834335146ad4181940a282c565411b9562223c0d14063830216a2027c04f0a762ada027cabf0bae120414a402796962ac40318abb0e7e2adc1a280b5155e0c6c41d8abd057a0adc155811b03422adc243831b0d8e170446f85b504c22afc47d845914de2a5c4208ab911162acc0138053009e1e4451c87b48343016c013411b9562222455d8487155e1b1c25f85c111be16d426085bf0342098455f88fb13de018422c8a6f152e1a1455c888b127a24fc3368ab309421ed41a4805d0236243c2a444bf86362adc1a2805b004f2adc242884b0a62009c0d841a1897e13040d045778aee2af2129ca6d04a51a2638f83d511c519b633680ac8c6f1dcc41045a595720f542c887c4840703541f08257064a1a2209bcab904c622ac4594063956228ac0318ab515660b044948ab680c71cfc3638a43016a2abc55d8a9700c62ae41a68e3f1cf61d943f28c4f0bfe06540ce800b1456271c699860719da1eec2438e5310760b0405687790ef63bb4170886f0902197c1d7855306de3c5c44b8d251372) (ReplayFast.packedGroup 6 0x12f625e88388fd738fc55c87eb12b5177655f893d0bb926de55f89331506214a44fcabf1506227a318cecd08f218c24adc7b1066e0b024a3ced1040e3b9c25e490d8bca2432160ce53069a0b0247fcab9012e109c1ff43cf92e60f3a441c187095d209e18e88388f3737cc505864b0c110b0630b82c08c57142447f410b9396042a2a6c54d10110f2e31588270f350f1e29e84810bae0a52149c3cb078e0a4c4a8480985f200222c5c7070afd143e1f0803288e3162c26244479106224c56541818302096a0b7c70702dd0f3e1e788f2887f0c1c75d443b887610fc56441e595720cc422781e483273b347728ee71dba3b7c36c8ed109de064a160c82f101103ce0798abd088e027c28d8abb0a1e2afc54b82c0888f03cc55e846f08e22ac40798abd0a3614f455d809f13961b144998446922700dc07c464f869a186439482350c9d18c631686308c37142430d48ff897a081a2f7c6190e5218222c5c5ef0b7511c655f847107aa2ae2238c0f3157a2afc55c858b0bae11c2477ce5b11f624aa107c1030bde083a238c4711579181e319860690131aa432745b59d8216d23f5cdeb0bf51f7e2a58e5b105e14cc327c62d049218c628488d30c37081c77284bc8c1320bc124862d11a6181e2848ee5045e12f625e831c847f08fc31845ed847e3b5a2f2c7eb0c6116d63f58ed68af3398473a454b9cbe186a299ce5f1ce914ae29986088a3f14cc303400b8016181a284cf170bd9058678b8160863b3c5c18e44e5952e2afa257c5c111dd0e161c28abc895b040c2da447188e22afa147c5e5051d0da6446836880670db40194219895a2af2058c2190161122e24484e486bf1f7c2a5421386be084a244c4c50af1116e24382ee8113022409e420f841e256a221c3370c310e4e2958392870b22c4507855885832afc541880884cf121c28341e5849e1d0404b844282bf208c47f815f08f103ce55d809f01e621320c5c51f0a1903ce2eb8316813f2ac404f80f311122aec4338481157e1f6c54b81b3145e197a079cabb156603cc16e809f09022afc3ed8487152e09a432f871f0a4a099c2444147889e22ca079cabb013e11bc2408abf0fb6121c54b826915720d347298e3f19b2067c62784c50b662ac4557876518ca15e426f85330c0e2acc36a8a1d0cbe24fc434893d11b633b422d89b9047a37ac2fd83370c2e39ec38f8abd14de228478b8483090a13ec7768deb19da2ae41a68e3f15661b5466c8e53156e380407984fd119234e447e89131cbe18ec73987d1031503ce1788191054e122c4db409f813e14f414a40e980fe0bba04fca230bae2afc53787db15760b042ea82b9055a176c29e8a2b10ce12bc55880f30ef61de428482e10b8228c44a3850d028e193c38c874b1572027404f8aaf06ca03dc0748037070a04f4266818d05de0794060876094572adc4e68ab2895f219c55f87db095e1302511cab7157a15143224a2188f2053408e49c9904623fc0d789c8943f3b7476f86d909de18121efc3df0529283669c85f68233233408c44558dba1dcc22a464b9ca6192c45a8e5e9417394c30d86171cbe0d3471e891c916b22d43604a09904623fc5654049809228f2497c955143d193e497864e93f337d44b3448995722acc0208488907f353c41f8d4c93ab008c01083c68f6337ac48e44558f62080219ac4550669091e55c8e3f069a091a4e4cedd1dbe208c3a88a0d022908de4198236874b2adc18d83a50e35271e4ff8604896712cc4a6430386062882462cab319ae1b7446249bf90f60a423ebc5f91c8d165667a87d68953165425444698d4211a24decabd14f222bc2b449b989f6264a234c469028526564a686c088ff1b7423f491d9be6261a2dac939123a15e22bdc93910f511c62da84710af5261e2ff86c892e3212c0e8491189fa244218bc481062d142655f85090aaa24fc326446d88ae11b23c1c4570f0524b60138d628b3711442cd4851925a29b4428484999d62ad438b84b910911b3e69c87d50d9d064e0c98ec092d713f447e4291852222e2431cd25106917d6431833487270cc41c9418b831617d24b0c4f71ca6396a4aac80f1575251e5118abe8de714f437949198a7e34944d445f19be617c2481cdf5098d218e4318902916f0f5c45b4901890e14f414a46ed810a1bb232ec65d157d176649c8d0119fe2ac463285d9109107be559852503dd23fe76e8a0d1dbd1156729845491f713f455b48f3916a1852475c4c50e7e336246ec519118b259449b471799d61c5a364c6c9116b3804704488b8b461802435c1170b8d177e17880d50bbd0e6e1b1813c84130ec41cd40b181620f5c104485d92be2322427c46f0a760d844fc484992721c542bc477d956e0ecc39cc4570759198e0cb814080571ce401586628bd71df42f544c5898a256c47f88850d8d210e3008201126d20d643d88b90bc6208614884b083270cd40c98e6e902b2ac4632876509711f5e4ad85ef02051f3e49b85ef0b451f1e29d89f28f5f0e3403d87ac8f1b109425284a704d916be55c8a790b5d13d64e687ae893713d44dd428f851e0f041d5428f851e126a258cd39126d12b62588b2d09591dd649c88148207040c4ad88ff110a259238bc1a719ea23fc39f8cd912c91c3e5598cd70a32261a2fec5791272336428c88eb19ad047e2fe811e8d971f1c55b420f834e))) (q (q (ReplayFast.packedGroup 6 0x294c4ee825902310a9e55982938e922772134cab71ac6313c0ca8ab519da11c42d9851f04d2335c3638ab3155e319425684df12be069455f80590bb639ec29e829508de24047768ecd10fe04b45578ab10eca3194559875910ea335c55c834d1c7e2afc5378e53189e1f544c788f90f72184419b8617045637ac6f9422b9c7e2ae4729822a84d32ad429e80590bb61f6455b422b8bfe1b2437d823f0d4a259a0f0c6230631016655f87d500b103fe19a810080cb12bc2ba4059956a2abc5588abb0d5a01642438065136a277455b81d112a22acc55e86930c420a9a032cab50a7a016424382950baa174473d8c4f032a33b423885b30a3e358c6f5830118ca10e45578ab10eca17f426f895f0bf63bb47668ab91c7e0d9419b81e1156a0164243822b0eb22afc5378059090e39ec6b18c4f032a2ad4676847118ca10e45578ab10eca17f47768deb00ca335c134881b051a03fa134cab9069a394c6278195156a33b423885b30a3e0c046328439155e2ac43b285fd09be257c2fd8e3f066e185c7668df3123a1bec08086a512cd08ae55989cd156d078655e8ebd060e213c28d84dd0fd637fc286881b11920d9c2df819105e213441158a5509b20a4a032cab5139a2ada02ccabb04d22ae46f58d63189e065455a8ced08e216cc6328439155e2ac43b285fd09be257c71f805919b22acc36a87b9123a1bec6f9834d1ca6147c18085fb066e185c73d8eed1d9a0404352896680b3131c55d826915722afc537865d114224bc02c8ebb109e2ada02ccab9069a394c6278195156a33b423885b30a3e358c6f5830118ca10e45578ab10eca17f426f895f0bf638fc19b86171cf62aec7768ecd0966313c0ca8ab519da11c42d9851f1ac637ac1808c6508722abc55887650bfa137c4af85fb1c7e0cdc55c83650d5a14f455f8ab7068a1f644e6836114721f4c2e685d10baa121400f8427073e019451e870d082e0d2422b859912e200e40f68059056a0782259ccd709660a3440d8df3123a1bec08086a512cd131e55e884f156d12ce3ac8abf14de313c0ca8ab519da11c42d9851f1ac637ac1808c6508722abc55887650bfa137c4af85fb1c7e0cdc55c8e7b1dda3b3407f891d058225742598ab681ff31946278ced155e2ac43b280ff0f7112ce55c834d1ca6065455a8ced08e216cc28f8d63060217ec71f83370c2e14f47768ecd140200ac3dc8d391be624744c486fb098e040425986a48fa73bb46f58ecd09fa28e44ae82c111fa2324700476984162ae236ecabf152e177211fc249049608fa353cabf14de1934130423f8d4e284411f40ff8dba03fa3a6c8b512b5173e72985ce8bb3313c2628aaf1196176237dce53069a1aa235ccb210df608aa2d1cc4f155e2ac463287650b4519f66768ab5155e2ac43b288348ccb218c36a8a428c571c4440942479ca6091a1a9c75f06a50ee655f83b90ab917b655f89331506176c4fb89b6883f257447d8435119d0406124823f04960c1c75d810086d314ec28642db957e1f9435c8a9710d217741b488db05c219943e942a7957e249c3b4886c850f257416041019d8217b42be85091d9a251a05dc84b0d31014e2ed82cb068a14ec17881910b7e1bec33e874d0dde0a9c2de88b701760b6c0298101050e234420f43b9971a15520c9c5f70d7a20bc12488d30c66064c31541a38e420ee40d14607868a00b211fc249049625bc30385db047d295655c8e3f11fa295252bc4891a81186e19b861a94ab3b3418382c0831f16fc1b68531031e20ea529c6ad156121561a28547099513be3c48855115902e676e8edf096e13bc05c40ff90ea1dcc22a80ff08d1293e35e824894230c1c75d48ad8c72284235ec34d0e5117de1a68618841b34e410644378c761af421b420d9a4a2b24372820d0bed1a0e55889cb0d05130e6928cd71a72168c55988ad098520d66278c6508721f3a3a9c093147911fe6278a430ea6349466b84c51a5a2acc41a847f01fe1152526c82b09e111fe6928c4f19ae13146968ab3155e290c23f883494931d4c2454a47956e213c55e495188de1f0a0becab702fa050230dc7b10c350a362df821505e20644146895090f3103c43c4a439a4a335c2628d2d1566122c1188a2a94771a7c0f44a2f80ae1aea44ec5db113928ae45c84351a4a20d445c86bd08a921ee692887b043525060ce851e865b146c1b0832d07620e423efc0670281192629d88a28c3737cc3548e09049225344a0861a8b9f22d416086490fbd0a3e14785ce91af14c41a848438a3220d42b68d62904310d446b41ff8fce07fa40ac9051171186e30c8789105e186a21ccc4f102a2aba105cabd0b42082a219cd25087210cc4108842943b13f44c649f991fa0b02410c83f0ffe199a10dc9931042086a2f7ce490bdd26fe4fc8e4692b7394c325854b0c11186e760861a8d4f3b042f6857d0a1208bc353831c85433b0c150490d9dca24323c0c993086a264c10d86bd060a24da150cecd0c663b447738161040e0a8418e44379a4a33ac55a863b086e08ea25ec72701960c1221fc2490496256c21f84bc8c3717b411fc23f0c351c563c08a1d137e1c542454a239bd608ca2bececd0c6512f676085ed1d9a15f43198ed10a123b9c25e4a1d85221e024dcc34d0bdd1e0669c8d4111721e0441a48eb832a23aa4adc249049608fc4b785091dca) (ReplayFast.packedGroup 6 0x223c3ea810d1566149434283730cbe22846f5803f119223f4160850312ba18bc39088d9073d02e605c86110f620cdc37d861702021a946328aaf15621d94627884919d610e405c87d0825b37d44b3410d957e1f542ee8a6f109e3aec1b0853b09fa3bb402c8ecd155e21d43ac80d3131e04b471f8ab9157e2abc17084671bd62644464810d13f104b63a1874b0cbe193434e850d0c421a2a086caaf1dba3b7c36c8751141e078205ccd25155e2ac43b28c65189e1c5423f406580ca176c05c81c7157902e655b80591562223c55f80650bb6313c0ca8aaf0eca319410785b30a3e358c71f8ab91ca63b341a2854715762e2c5468a91113a1ab477689291d760d8473d8ab319ae24044668231095a137c4af823d0172290c30887b1066e152c37d8609013e268c28140b995662ac4356888f157e29bc3ea88750eb215d40968565131e0bdc09c810d0c461e7423486a106aa28145658701138614da032c06515661da46278195155e2ac43b28c65041e16cc02c8065156633642ec84df0a3e358c4af823d1cf608c436a888f157214f455d86ad1dda38fc7668ab70f760d144278361139a0cdc75d89a303a214f455b83611346213c75d8e3f189e06545578ab10eca319410785b300b201945598cd90bb2137c28f8d6312be08f43dd83370a4a2afc1b989cd068a13f47008e7b111e2ae455d86ad1dda3b3453787d5125e37ac46488fd0582140c05c831b0855074643181bb0f62098c1608edd0a0612dc31787210856236447440ad937605f2032cabb015a0164558888f0a7a3bb46278195155e1d94632820f0b66358c71f8ab91d9a1ab455b8e0109fa0d1442783611d76268c73d809f0a06083475d84fd1dda313c0ca8aaf15621d94632820f0b66147c71f8ab900b23b341198aaf10ea2afc3ea8a6f06c20d1435680d3111e14f429281d106e6197c23588a1125e0b845408a7d08ce18d43108991083a159c2db842704c61c040c38a1300c908ce66b8231095a37ac26f830112be184c464833713f1083669289a9023e257c3098337058223f46f588c8815b02b455e409f956e2ac431786230856068c4eb405980b22afc04f8a971575027e55a8059148e027c55d8ab70c16121c27a409f80b22afc04f8a971575027e04f80ad909e2ada04fcab51dda3aec557805915621d94676843918ca313c04f8e7b048e2abc02c8e7b15762ad429e8eed1d7638fc55c8ab10eca33b421c8c65189e065423885b3013e34944d48d2d148e147c7668abf0fca02b43bd877905c228c455b89a3041a009c55a8ab906ca14f43ee874901a210c415c803909420f5c3a9420d99ae122c1068ab709fa380473d8e3f157218dc3b98921132608f43dd8337058223f46f588c8841b21ec022820d047a1eec3d8801f0465091e5598cd9037607bc36a820c84670cdc143420d9c7e2ae40ca84710b6634944d48d2d0a3e394c766887b008a08f43dd87b1066e152c37d82c1087e3b7476f86a509da1cbc482814109e204661468d3881a312140c6821d0b19016602c884f156d01660688ab30232176c5238ab500b22aec305848713ba074207fce5b0db2255a02ccd63189e065455a8ced08e216cc02c8d251352257c6968c6508722abc55887650cca034455986d519b2262c6fa85ff023e18444798ebb0232176c7298ecd157238fc1a689870c2e1bec11a8e7b12ce1a94124896f1d820a84768824703de24344ae8435051a34e46f5823281a33aec55b81190bb6358c6278195156a33b423885b300b234944d4895f023e34b46328439155e2ac43b286650c22291c7668abb1cf603443058eed13ba121c6f587d11c0214b40e88df312e6130c479864b12da282c07f40d19cf62ae471f8c4f156a358c02c819519da11c46928d2d18ca10e45578ab10eca19942d989a912be1ec437d8249023e184419b8e53069a185c4178547068a04642ed8a471d9a0d842e885d50efa268c77682c1020218c41e8850312ba1a9406880e7051a1cbc106826883bf3b7476f86d912b1046655b8ab5023224a45594119956a071c55b81df156a151c1a28ebb155e2ac455d86ad1cf604646b18c4f032a33b423885b300b234944d4895f023e34b463284390eca19943088ecd136a3bb449483f506c20b2c28387470a4238043be8973143a09641348df512ce1d320efceed03bd09a666b8d2519da2ad44c584c3051a115212cc5471dba11e425b880883bf358c6278195156a33b423885b300b234944d4895f023e34b46328439155e2ac43b286650c2238fc19b8e5315720d3430b8e7b1d9a37ac6f9891d0df610fc352896682330464559829282332abc558876519da10e46328d63189e065455a84710b66016469289a912be047c6968215043a087c69c8d411456184408c81df059228742ff8749098637d208ccab5038e04620efcdff079d046655b8e531ac6313c0ca8ab519da11c42d980591a4a26a44af84391a5a085469c8d41145631945578ab10eca0a4c2618df50bfe259c45a854b0c962aec3568e7b19ae3aec5238ecd1dda09644da83f5023208fc31b811d066a10d40ef42599bea17fc7298ab91c7e0d3436486170d5208fc4b386a48233256c4b34059956a01642ed8119157a071e29e846f0529046655f805904d22ac42ed82a7155e2ad429e829508de240453788750eb21f544c781c71576)) (q (ReplayFast.packedGroup 6 0x2abc0298ab3109e3aec77689b514da248c27b8a8309fa2ad467682450d2210e42b28ab118ca1d1c11187650d5a11fc29082cb07ea184473d8e010fa225cc32b898d156a2acc01585db1ac63b3462783450efa09a412c896d0bdd014e029884f1579043655f89331506176c3e0810080a7313c0ca8abf0056176c55d83610e92335c26285b30a3e213c75d8eed15222a3473d8e3f1572358c01c8ecd155e2ac463288cb0eca1a3435685fd09be257c11e805310de258c3dd863513920cdc086847f0f6226e43e88e4680a7313c0ca8abf0056176c55d83610e92335c26285b3155e2ac43b28c65119617f426f851f1ac6257c11e853b0e6e213c75d8eed007224cc73d8e3f15722a0c27e8ecd156a33b4122869109061d1c0808d2508fe1ec430883370bee38044d180531a72130c6fa89671c8e1af44dc823f0c6e257441088ac821b2afc54187d50d661a9a029cab50d72014a080cabf0faa279a072c635023500ae0158039155e18f4558402b8056213c55b402b9c7e380455b84fd1ac62abc01c8abf156237ac627819518ca1d9402d85b30a3e0c04309833715761ab442c836f139624cc55c87ed00563aec55e80e51cf63b34776810100722afc55e8abb12660342080cd251352257c46488fd0202290c3e88e470c9e3b7476f86d9141e10a434689628203085429283730f1e215c492402b81ca2ad455b854709fa3804627819519da11c42d9851f1cf638fc55c8d631d9a2abc5588c6508721d942fe8deb09be0c044af861311920cdc47e8eed0056040401c8abf157a2aec49980d082033aec6b186650fa2391c327828d12b90396072884f156d039671f8ab91ac62af475d80e5155e2afc01c8a83157624cc1dc8ab709fa3804627819501a234940ce8e7b1d9a2ac463287650d5a272c447805b1bd621bc42c868308562464367811f00c20dbc3a8895f0c263bb446483370a7623f432788011c8e0edc1d888150fa1039655f803915062aec4998abd077206540688d25033a3aec69c8e3f1572358c55a8ced08e22464367895f155e2afc01c8e01156e13f40ca819d156a33b4238811f0c260cdc2a38e7b15763b34558867d0d5a178c6f588590f621f441b78e471dda193c0c986391346107a068cabf15061f541dc40b18c5e068a049cab70032006c028830a80b7083c475405989061a6201ccab715622abc01c8abf1576249c4da89dd0d5a024c0588e3d00b2394c1a2853b109e3aec02d85db0b861c144d283b7155e2ac455d86ad136a2afc4938e01037213f473d8eed148e29b462781951a4a25040ce876518ca0c3444786ff10da1d0c6f58105090e1a145598cd70e1e14640d188cb091226a40ae875110f6210c30787bb0c35016e6278195012634940ce8059156200e455f8abb05261c3c4d48941155e1d946328cd709122acc28c88cb10f608f44da86ad07ea14ec4ee8a47016238f4729888f0ada358c3dd8a430f620cdc2a5805b0906141a049c093157a213c55b409380722ac402c8093157502e61b08496815b0d84292874906e61892049cabf0faa02b40498ab2816302c455e884f156d02c655d8ab7189e06540588d25033a016401c8ab101721c3c4d48aaf0eca319466b848915661464465887b128208f455f856d1ac6290c308888f061a1ab44da83f5124e27747768365069a394c76683450a76213c75d8e7b1c0225cc50e861700b6176c43685c30c4218d46f587d1034637cc3a885ce80b738044b98e7b109e3aec29d83451ac6016428c8eed155e2ac43b28c651d9a313c39b80e5063603442d184bb1a7233ac2df821503220bc40e786ef00b607a2072ce0112e639ec21587511bd61f443cd40d18a760d1402c8ecd155e26940168197075a24143008df50e5e192c30487510c46068a05ccabf124e277453685250e92176c55b83730e8502c602c803915622afc3ea809315662aec056c759157e1f5455786db1062034c43a830d0ce626d435684bf04ba18843928429143619340728a8d152221442d6812f14261d72049cabf14da149455d8927052627743128373156d019600f801b030e1bca01fc84b0d0900e655b884f1d762af455c803f1576009c1b0853b1dda2afc4f28345156201644468aaf0d563b343f28841156633643a48685057e0ab4243809300ca07bc01c406580ca34e42df80b107de212c01986f704c6018420e880f0d12196440f855b07ba1122032cceb155e2ac43b28c4f18ca34942458195098a16cc28f85d909be08c473d8ab9069a38fc72987810b4608f43dd83370c2e10dc3d886fb0582040403280b88127231c3bf82da80cb3b7476f84ed00c900e61b0853b15720d94559834503760344131803907ae087c0498a3d0b0e06d41a480a50e1a02b2032cedd1dbe18dc5078a4c807f2adc01f884f157900fe55b803f0bb62abc5588e7b1dda313c0ca806511d616cc63287651092137c28f8d6312be08f46758ab9069a38fc02c8e531d9a14ec3ec8ab319ae14646f587b90bf637cc19b8617045502e609686a4807f2adc73d8eed189e065403288eb0b6631945578ab10eca212426f851f1ac6257c11e8ceb08722ae41a68e3f00b2394c76680b91c7e313c0ca806511d616cc6328aaf15621d9442484df0a3e358c4af823d0f760cdc7008abf14de213c75d83610a7613f455d86ad1cf63bb455c80591d9a) (ReplayFast.packedGroup 6 0x6ba080c707027e1cc45098a15038a121c32f8101152226640d741f1956a034c3ac888f0cd21f5449380fb086605bc06c89e1115e26f42ee8757073e171409a8a9103ae0c0c50141299d763b343ac87d514e60e7409484430d0219c434b88330fea2a0c540887110ee394c35482490126208c4e48504835f29f440c81af0e3904a675d8ecd0eb21f544938a73073a050c221809f1ca6272c3468a83113e096c2438969038a04a206dca730faa19a43ac843f06c22ad4069888f124e213c05681f10902149c3ab86350de20fc406d87d5044a050a1f8c38507e110fe55a80d3109e14ec21f409f873a1d4404f443f8eee25ea21dcabd109e2ada21cc92714e61f5405642379d9a08da21bcab319ae237207ec8b9149203f445c4433956a1ecc2e440fd852203f4245443195621d4434081130a9227444e44247848e3b34369442984ae13ca20fc8fb0669107671e891d0dc20fde71e853311dd0c1e4b28290860b02dc33c41cf9ca623241a686e1039e23ec18c40fd81fa0c120acc6b709c2056211bcabd1d7a0c1c0494225846e089434b4293905e1aa4124809305ee18dc3c4893705250d563708334850f2ac443781ff0e0d0836481820d050e0d521fac53b08810f4629d8a26878f1dd43704355949e024a19ace53132a083c04982490df614cc71e89308597394c1a6891a84bb1c5c6758ab51566335c28c8965122903ce1248334813f1aa41248093905e0582003c3c7157e1f5404f8ab914e62aec4938ab7015a2acc0038951156d001e75d8e7b078e2afc1208e01156e13f4309809f1c7a2aec16583551ca60d843ea8ab9124e0d1404983d10bb6197c53989810b821ac448489a7105e03cc6b18c65034e02b466b81030b6614b448c895f156219a450d853d0efa17442ea8ecd05b21d646f5818b119223f4354824902c211e44ae800705da0a640a6825d061e07f439843d18a7a03cc14a83a909060f8431f839b156d0b2e55e846f0f862ada12ecabf0faa29cc55d892713022a042e0862513c6176c32f85dd06aa394c7668e7b03721c1c4d789b3156e38040708a0909fa0d1412e88c911fa1ac448482ca83231ca44b08578813f2aec04f8191010e16fc55b83631075027e1e38abf0faa0fd45378355013e03cc1b283d10bb62adc292804105ba113c29e8abf068a02b442789cd06c20d8c51c871f090e1e944b88261114207341fb8677079a220c2b443d1889e0ea4485820306ce21ca04fcab71bd60f1c55f824101e6358c63281a719ae040c2d9891912be17ec1fa8ab30eb20d541b2834d1ca629bc3ea84fb1a7239ec29e8ecd15620d14427836106c613f475d841d0bb638044d188c903a2027c71f89270cd21624470865f0d8617040c587130d62134c0c68263073622dc20b870d0f961d6c4a78558813f20bc7008c6519ae040c5598ab111fa0c641e886fb0dc2314412488b90d5a058431b8503122a2594676888f013d10761b18361109e0d141e38abf14de113c29e86990e6e0914285887f109622dc13087870caa17040e6876d07ee12bc3e5818708c10fde213841687eb2af44a88ab687a320bc47e83190df61b8412488b902c2295c76e8edf0db2283c39643cf829608dc0c284ae81a32afc49980d08237319466b8965118a046a196ce53134e247419642258b8208921d2c77d0c39068e48181a2823731945588937138e046a1cfcabf15060402165c9a7105e1aa41654355957e1f5454189330bda24040804353850e20bc4958a4f02c100fe1b0853b007d0cde0b682728527180414942c19c7a0b0455c416191a617940b04319869a394c4ca86fb0492092c49583188573213c75d423f923a0784417862d045608bc18e823f0572234a19ac78905e50cb6417832c859718b4165432d8c5a1bec165c22b04920b2c41c43199cb61e2417b85db05e5058611f8161104d0bce4b7863304560bcc1034301847e0c7217bc96f0c6608ac11782f3863a0bc611f824714221b4a165c2cb06390b6e45c88ab05210b2e469823e84ab0c6c12a42c18d5214cc219897c8017077400542918af60a4425885e2856b394c1a682b509fa0742146c6a90d7a13dc14642b984921aa4299843305250ad66ff81cf1bd61b82072c0e515610ab64d586e0841b240c3eb41c7838e226410642a78e4225d2150c3610d090a4e48187d71cb50a3671f892a850f0d340e3425d8a8e0972015c02b156e12041b0853b11bd09a62bd821a81731f8405c405b9a4a016c521425d80a20e92058c623016106560ca847111d5096638b81a70b29091e77389c082c33b940b0423f9dca2702119cdf50bfd08ae7768508841f26342a5420d8c2a152a0f0c3370a9507464c68616839f185430b41c78c2a18620ddc93909bd068e2fc86c0832717e47244181929a392209cc9fd155d016e02d8714821b043455b412d865a140201cc5d70071046e3e7856280b7016c2fe40b986a604fa01cc481017100ae01c8abb148e2134015410d956a151c4f7410b88760fda029c23b0dc100ae55b805300562aea029c84f157900ae5588abf0056176c1b087491566043401c8aaf00a6213c5488a8d0b0a223c35689cb0d1a034c1798a6d12462a0c4b1811b0216153c3918635027e193445781230ad206044b4410d9ac6065455f802b0bb60d843a48cd7098a16cc01c853b021a34944d4895f023e))))) (q (q (q (ReplayFast.packedGroup 6 0xd8455883dd0b1509460ce89a9034212d42dd411985b60a4434d81190401093655c844f0656108c129892e84831dbc36b86bb0e9e0502117cabb1022166c0774225800e08744d840898d760222103c3e101f1015654185c1082601543814081810209aa102c5d1091d07e6558802b089e026c16c85db152e0ea442f83e10d76220430680370ede018407c86ad0e4e08a20fbc53d090a1eaa0f8c53d0056035406b83e110961eaa0f6c53d0056001c04d82d908de11d42d083f50932127428687b704d9079610a8734838b31945588d25052222e425c81bb907e21820b8c21d02e1057669281a7033a1c5c4d48ceb156a2acc66b851912ca09a204fc15d0a06027a0dbc52b0a3e13ec692819c835f2acc17180410a4a19443c98429036d03f666c80fd156505360a68ab682eb2acc56481ed0a5206da0a6c3610bae0d6209fc07f04dd04561ee8785156103d604d82e70b3e09c2078cceb086e2ad2048c6fb0121034627782ca813f1aa431682490456234c1808097845e176c10340919ca61072001c00301ce2574510842c80db1aec0c1404f8a2e14bc2884007813e010416e804f00da1f6c55d8a97000e2ad42928ab7004e213c01c8361157a1b7453784390bd60dcc056809715720b842228793028a024204fc06d009e2aec0038ab5156619ec558409790ce1f6c54b87bd098101b655b806d0bae0d841ac406d80da2adc04f8d63012e001c55a804f156e213c55e806d1566034c29d8361013e03c40038ab51562223c02787d51576176c2f685bf0bba1c1c04380d11096197c0a282e081a30d14558871301a20a140a2860d082604fc030831b12f103c639b80f109060f8416c834e81e314ec14a409789f6001c6328d3904ba22e455a8ab30a3233ac66b819f0b7616e44b281bb12be14ec76683611bd6025c39b8115090e120c1f0804f109e2af453787d51576098454183450b8209046f585fb000e2ad455987590a760d8427e844f0e8e1dac32a8787039a1db40788edd0a062574275842702861ecc07a4115812e14ec14a40f5822a03d20a1c05f082a11743b040f1957a29bc3ea8abb04c22a0c2f88ebb1cf60cd43708e00812f001c55a8ab30a3233ac66b819f0b7616e463289650376257c02782410bf613ec69c825d11722ac44278abd0faa3b3473d8abb0bb617b404b84870c1638fc0e78e00812f13f4766884f157a3aec0038ab5156614646758cd7033e16ec2dc89650376257c27d8d3904ba22e402782410bf61f5455d85ed01e23b7476f84eb143e17c415a85db0bba175444787590a760d842278e7b0a1a062c1128751023a1ecc04b8761022a31441c389890086240c2b983190d3a19a471f41158c4615c207ac0970c8203d4172879e81e317c473d83350dc2380206dc9030669034629d8365010e190c09e406d8a4a2adc1b0806d01aa035c0ba406d956e0d8408a85d10baa013c2eb85db01b6149402082dd013e113c55d8ab102860dcc0a687af0b0603c435689f1079a025c07c872701a201b402f8397072a0f6432e8371044617043a288e911e903463068091957603440278a6f06c2113c3ea846b02ea24bc2e08091068a03e42e5803b116503c62c1836103f203c20a6cab70a4a0d8404f82dd01b604542ea85d102860dcc55885d70bb601040278a6f06c2113c55d8007156a1f5444780d30e8617741708707028a18d40ba809104a203e42338727132e08a20a1c041089e2af40a18393003e025c0f2814d01f105d6425836882872af41988393049e05d40df8205010612a43a041338e4e23d208bc6e90a6d045655b83610e91036e0278abb08722ada04fc09f1566013c55d8ab908722ada04fc04f15762ae44938a73035e176c2eb8743000e013c55d8ab9124e071408b8ab106be1d640d7809f156a278c4f0864d0e0e1a7431a867114e6001c55a87d5111e20cc34089810fea207453e8a8101b6152443b85c702660452097ce5301e5045e0e281af009e2adc04f8abb1572249c53981f7022e22c40978ab90a761d641b08a73090e062c1c283450f8d04be3128569025e1fbc2d741179576013c0d785d70bb62ae44938a730e862adc29d80071576013c55881c503ee07c41b08ab9090e062c33489e1156a045c3ac8abb0d3a050c2b940f39c7a07844178ab9125604a472d86d90af2199c07941f7909e2ada0f8cab71572013c21c8aba838b2adc4278abc835f2adc04f8361035d050e3ac8ab50cd2223c06987570c6a187c3788142835f14ec39b850709060b6451b41299c7a23f40948ab8826b38f455c86390af20924126886505ed04a60e3892b066a024c27b81f68203010c38540db956a223c40e82fa813f2ac40278abb1572249c5398e3d1ac609040038ab50faa19a4447843b0eb22adc1b0809f0bb6175c312898110da121c1b985c10eee18d428d8527044a0fd43898385030a21aa04fc4fd156a034c3ac888f157619a43ea8519124e39ec6758e010c2610fc06d843919ae213c0cf8ebb0e7e37ac2dc853f12be232447e809f0b7214fc4af88c91d9a1f5427d8d390d5e1b6420f86c7078d027e080884f1d7614ec766836101a6223c33487d5124e01843178635073a193409f86a708860e7c4de8e53068a200404f83b7079d040609487b303e2171c08087590cd21f5406c89e1137a177430186a7026a2a3454889991342) (q (ReplayFast.packedGroup 6 0x31c38b8ab70a7600ac003805315060d142e080b7156a2ac4447802b000e349438b8291040a33ac55b853b00a60d1418d845d08ae02c455b845d06362ad4558888f00560814003809b19d614ec16c80531576207c04383ef1006056425c8c510d5a0bfc18980610c6a1ba42a182e110961d6c28340b19a721a6c45c81c51a9e1b946288805017a02c2063c3f50996121424183e1018e34e434d88b91a9e10d43ff8805049e0f746758ab51562223c0e280b118a1033e55988a3157a036c0678e3f14da249c05640cf99b22acc01580071a4a077455b853b1ac60d1476685c118ca040c4b289a9023e257c3dd8003052228044ff86d104c6248445c80fd0d36314469c881f102e2ac435680cf063623a405b82850995036e55b853b00a6228c55e8abb16f62ae453689270159033e55883130dfa12f2063c27f04c902de692802d075a104c05b890511721a6c69c83ef08c502c60c482fe80072adc29d88a31d760d3472989a7105e081404d8abd05b20d143d886a906ca1df42278041117e0a8412485d5090a05841f08edd1dbe11e407c800302a61c42012c02b000e34946b18c6501662a0c0a68e7b1ac602c40028abb004a2af43058ab90056001c6928ceb03ba067c39f811f1352257c3dd8e3f1c023b346f581ce8163213c55b4025956e176c3238abb00a62adc29d802b000e13546928d6319d607740cf873f023e26a44af87bb1cf62a0c700814d1d9a3aec06d8ebb0056001c06382151a7234946b18ceb03ba067c39f811f1352257c3dd8ab50a3239ec700814d1d9a2a0c63280b312ca25cc49b80250036007c3ff895d0c02033a012c02b042a34e4700897315623aec55e8053156e14ec2ed87371576358c73d814d15063b3407680251bd61b8427e8365089e093c1c083b7066a0f8435180b10a05009655b8ab10a76176c39b834506220f7404d82d906ca113c35d83e1004a1dbc07c82c70d5a04ca076cab1111e3aec55e8abb151a28cc52085db156e14ec015800705b2014c73d8a83068a38040a68e531d9a2a0455c8e3d0f62078441780ed03c23aec55e8d25016e37ac11f8edf0db2283c333882b052503b670a83ad07ba0624160845d022209240b08edf139204742758229012a0ba4356876101ed036e76e8c65016625cc47d83351bd61b82067c935083d031e0298ab70a76176c06384830a0d031e0298ab70a76176c39b885f005502ce0818ab519d61464183405386c22ada023c965097233643368c50804700ac003818710aa01fc0428274803b213c55e40059c0237ac01580071a4a007467681dd000a2adc1b08a830a762ad44d18905090e14b469c81a1068a319412c869b132623242e087c903ee050473d84fd0156184c51f814d1ca63b3401184fd1c7a23f455c82d3157a3aec27a8d63127603ca011c36304c6084c45b8417073500760118a831d9a00ac0a68a3f148a00142e08ab7090e1f246f58007003a14ec1b0850d0a4a014c5598e7b068a38044208d63008e00ac04a843500320d8429d850d06fe00ac0038d250a4a335c0cf819d1566213c75d8abd05b213f46f580ab0c260fd43e48ecd1562319405881030166140c4d48ceb12be14b44648d39018d011e18883dd0b86018408b40238046223c55840238056001c5418ecd029a28fc52280050b822adc24387c91bd6007429d83610a1a149402980950296349466b819f033a2acc28c8e7b0a42213c75d8abd05b213f470080ab0c260d143be86b718a21c3c4d4802306fe0e0410880ed18ca24b402382310522257c0a189730dc2033c510833480472a0c766802b029a28fc52280050b822adc24387c91bd6001c011801d0a760d84286852500a6052c559851919ae39ec4278ebb157a049c27e8e010156184c69286b70e260d1418883dd00c2076429c822915623194675868702ba08ec326869d11921b84082873b0669031e156833480a72acc28c8cd71cf62adc4278ebb157a13f470080ab0c2634941b086b70a760d140a0824f13460c441ee85c3156231946758061111e057429b811311921ba408e833518a2014a00ec023024e2adc00e89e3109e2af2011c0c70056001c6928ab706c237ac24385c115060fd43e487130a7628d45228a3f068a38040a68ecd16f6278c4f0801d015a0b6455d850d1566335c73d857f0b260c6c1ee81b1005a093c1c080950046358c5588c6503b233ac4278ebb0165031e55e884f156d02ce1c0824f033e146427e80ab0c260d1472981dd0b7626a44af88c912ca0a443708335132a3b7c28180f309d602c4131814301d9008e05a89ad0981007655d8707156100165228a3f090e2adc1a285c1003a008c0108005076214ec1b087e3022a0f745588abd15761934361857e800b2adc55d853b156e0ec4093836f018e2ad400280210046007424383450056170426484d30fc60f740be818501662af45588061084a278c383888f0d9614e4292868715661a7443540c793aa008c5228a3f090e2a0c55b83451c0205340158ecd0b82001c2a383770a5a05ec1bd8d2509da139c05b84e11a722af475d8edf13c6278455d8e7b04ba0dbc1d683dd100222f422b8061038607645588c650a0e143467f8ced0e0e069c06385bb03ba0ebc29b81590dca26a434d8deb0dd2264c4e680ab18a21eec4648cd709e208ec06d425d957602dc55b8547068a) (ReplayFast.packedGroup 6 0x1a3c072c0030aad037e557809b05b210943c783250481036e0e482cc81130f8445b8088819f004400a884b0bb6005c00a8982801b003400a897e815f0ff436b8069015d033655e813f02ee0862063cabf0006225a05ec2e90d8a0b32058c1a30419026629d8736801f2adc55f853b013237ac292851b0a760d8439b821d0026003c42581831d9a335c75d80850162358c0a486430156001c692819f033a319408189a912be17ec55885db09fa2afc55c8abb124e39ec5368e3d1a72000c305869b10a6278438382fd1c0223244b580bd18ca040c5588d2501660b6c45c89651a9e10d467687fb0fee194c31a831b0a7102f637081c7125604a441781911dba3b7c31b8a1f0492283c27682f3105604bc27b89cb0c7a1e240728c510c7233b451140b9957e29b43b88844816b2afc3f28003124e2a5c1dc40b1957e2ae44bb80b10fca2afa058cabf15722aec54b8523000a0ee204cc36106e62ae4536899b0132000c2ab84d51575026600780130bae144a042cab30a4a194203bc07700ea09ca03dc07b11c90206003809b05b2358c3ff8d2518ca069c0ce81a112be39ec4e98ecd06590156111845904c22aea012cabb003b007455a8025090e015404082d702e6015401284870056001c29d809b04ea021403b82ee81032acc2b68aaf000e0b6429d834507b609cc03a80e880ab0afc01284870a76141c1b6836b0d75014e243853b052900960158a9700061f944ec801d156a221c04d800705b21b343c88897057e085410e821f127a24fc33a802505c2051442583d0804b000c3af80250b0100b6003802a804b05ac14f401d957600ac00382d90136061c2a38345003a121c1ed82ef00fe09d410f821d057e28a200ec3450fca00ac0038a9705b2007404d81870a8e06d437684cf090a120c00e8a970fca06d42a3802b000e026c0c38791004a0acc10f81e8804b01ec040401d868a00ac00381870a8e01e4265801d152e2aea00ec48701361f9400189d905b21bb2001c14d00062dec55d8005003a2ae42918abd109e2ada00ec0251576000c54b802b000e0b640298005156e05345bd809b005a154c32c844f01621aec3c880550056001c04d82d9000a2dec55d8003152e00b432c802500a605342a980b10d761e442278ab1003a02d455b83450c1609341208a071566089402088b7027a02243cb80f9013217841278029080a0b7a02acabd02e20cc445b8054816311cc19282b7157900b655880b1005a000c00e8887157624f449f867516f606cc01589270e3e026c54180b5152e0b640028ab7068a170422785e907da108c55e85cb028202f43d78abb00061b1449e893f0cea1c7c4438025005602d40028ab70b8202e4083815b0f92212c241841a817b113c55d86c50cea026c2c786f9074204e405e40b19576000c362801d127a24fc33a8927110e00ac04d8a83016a0b640298005156e0d142e0831b132e14ec1d18061014a02c422785e9074204e455e80bd95661c2c05c402d8056000c00e8887157624f449f867516f606cc05a8053156e0edc01e83a713e22aca00ecabb0006014c55a8ab10d8a2adc2a3802b0136009454b8005068a05345bd85c103ee007445b802d017a170455b8ab5004a00ac04d801d068a07dc00180b500a62aec49380b6817b154c32c83af12a60eea05bc8b7156e151c04d8365089e268c04488b281632aec3628a9700562dec36f86e70e32236a012c00f15622adc0158003016a00cc29d8abb152e0b640298005029a2dec1698363157a2ad43058ab9049a1dbc5038ab30f5e009445f40a58a6e09542a440839bd613f4055861280ab1db420140358d761ea409e4025828200ac2278a8306ca026c16c8ab7068a17041f080250e3e172c4898088804b0d9401583e10282098c227800701360b6455d8005156e0d145bd85c10c4a19643998241116e00dc3068ab101f2018444786ad0e4e017c4748228803b00ac16c87c90046087c42540038056014c55b83450b8214ec00181f7006a170455b8003004a2aec002814d0bb6174400e8ab90c16213c55e40358a0e120c1f0863f073500962a680cd0a2900760298003156e0d1429d801d015a0c441d6805108ae241437284e106650076015809b0006170455b834503ee14ec16c8365006a00740c3802310aa087c274808309c628ea00ecd631506000c632802519ae040c01580071a4a0b642e08ab7068a07dc0a6836507c2079469c869b11720d340d3819d023e26a44af87bb1cf6394c76680550b822adc1a28abb00a614ec00181f7156200b41b281f915762adc002814d0c16007202ace3f134e1ec43548249046e092c0f68ebb02c211e41b182ed142d00d62e08ab7068a07dc0298457084206c402a80de804b036c1b28053000600ac55b85c1068a07dc01285d501b6081404d82d907c200d4166802305da02c455b834500561704028805703a6098c09e88550bc20154052845703f502c61888543027a1784052824e815b179c1de829a805b0c6c4eb871b0e1200b445b88a4804b22ec01a885e80072adc29d80531cf62aec541814d16f62ad467580cf004a335c0018ab70a76014c4518abd15762dec53689270159000e55c8e3f18ca00ac0038a831a4a358c67581dd0e2e047c4d4895f0f762ad40128cd7156e14ec02988a3157a034c28c8e7b068a053476685c10006))) (q (ReplayFast.packedGroup 6 0x151401582d90e3e01340384057957a04ac46b832f0f160f841588057006606f41518829104a2d8c5584051816e28f2026c00304462adc0288801077e01341e0830903c60ac415982af0d3e0614152879881532ae404d8ab704c605041fd8321145e02a205dc147157102de55b85450e5502861b0876c811b051455c809b05b200b4136889b0d75021655b8545157624fc0168009157200ac04d82d904ea09ac111821d043e16842988abd00062764243864d0a0e051415d80b680e32ae4015809b04c6113c1fe406b83ea222450b403980060bf42b04009924e2aea002c02b000a176c00480850a320ea455a4009800a2aec01c8abf152e01ac2ed825700e2002405d4071800a176c55a85190e922aca035c02b000a176c009800c807300142ed8ab706c20d62004c02b000a176c67f80d70062072418a400580562adc0028ab50a322acc00480390442087410f8abf0a62266c0348649157900e60028ab50a322acc01c808d000a2ad428c8ab3001201ac0388abf14da155c243853b054102360028ab50a322acc16b8179157901c655d80090cde249c407832280d7001455a8519156600e40018abe80d308840348abe80cf193423b4009800a2ad428c8ab300562ae404d8a0113fe098c0358009000e0b5c67f820b00822aec23e8085130a080c0d580f900ce22cc044805f02a21bdc55880610f6a1ab4447822880cf2acc04280410a4a2afc04d82d712aa0f5c45b8069035e019c19e406b9572113c015406787ca02343d38067040d01a611180030771017655c859904e203141fe405392662afa025c2e90d8a0b1a004cab90b220f541fe4005956e001455c802b013628044ff82630b4a2afc2f48abd089e276c16c8d0119fe07f4038854506c20d8c35d804b00ba22dc00483610a8a28044ff8263005a340467f81fd00e20f94195827104da080414e806b00e61a4428685d10baa1e0c2034009899a094c2cc859f00120d84072805306e6175420387610f050026100833900d2175417c80090d220d2c161406986c21514564877c80bb0014015804b06c22ae404d8a0113fe098c2d2844f1a0233fc0fe80e9147a0ffc459805306e616642ea840706fa1d84236404b94022ae44ff82630136113c4ed83630d760d842a285a5157e17a455e8abb0daa2acc3b9895511ce22cc0e6808900260634425866b1026062c3888576800b00ac55d86d5156633fc002880f00ba01a40508ab70a8a00844ff8a0119fe1d0c243836102fa0cec32981c30812012a050c069004227fc36a8ab3156e028467f800500ba2afc40782d914da2af405f833901da0d8406d830a80d31b5455988fb005a349444281dd18ca09644d48d0119fe07cc4ff8ab10c0a39ec002805d157e2adc70080a11ac6047c4af861300d2035c0708ab7000a203c1b085450daa335c4428c6512ca09645588cff1566017455f89cb02220394243850d1c021b5455988fb110a00b469281dd156e02846b1811f0c2626a44af8e7b1bd6146c4648abd1d7618dc766811906a9038620080bf18a22af475d8deb148618dc46486e11d9a0cd4094840f082207dc45b40698daa2acc55b80a1040233fc55880690baa1744002805d157e203c16c800301fa038455b8005101e2ac416c8cff0daa2acc02e80690ba2175410080fd06c20c6c0e481b081c30b34111898114d6299407040fd8daa2acc55b80a1157e340467f81fd080203b416681c903822adc2a2802d0e9e0d8422c880101ca1d0424380c1102503b655f800304460b3c1dc87c3157901a667f86d51566001402e880f00d2121c076860b01ae035423d8abc80d314f414a405d80d2028455b4005800a03f402e85d7062d03f655f85d70442112a034c2210bae0b0c3b381cb01ae03541ef405d800a00b416c86d5156633fc4ff80fd00ba01a45368abd156e02845588401017e0b340e483610e9e0c2c19c8200817f035c06a847b0f8501a655b8927005a03f409780030aaa1f9c55887e91bd6358c692888503ba319412c89a912be1b546808cff03e627fc302805d0802314452185f1023e184473d8743090e001416c81fd00e215141b084fd00a61f0c2e885d5157a3aec31b89e110da3b343838e010afe1b8408383350252286404d831f068a0b3441b877d03e202fc564405d956203f418d800513962adc1b08545032e00b416c820100ba01a42e941138006044a088c6d5156629ac53280e1156103f6493822300060ee455e82cf156e151432240e19a0233fc4e88374800b1164002822304422afc4938116800b2adc22c8cff1a021b5455987cd0ee607cc0fe80710a8a028407e891f04b6038417487670bae26dc55887430d1a2afc3f38b6d000a1c1c092896881c30d8455889cb075e03844d789b3022a2afc558868d1396116400181110aae15544b4812700a60d1c17e85d10baa1df40838ac90a72058c22340fd81fa116436a8ab3014215144938361022204cc1b0854505a504ce55e86371d760d147668e7b1ac61dcc442802d1a4a0774500892100061d0c1dc84870f7e34e46f581a109fa02ac4af85fb032a1b3c45c85f1066a1b84700412f8fca045e0018554822b15142eb87a30a0e123442f411385fa1552088c5d70abe141a07ecabf0bae0c8a079c45711d903b655f8003018f1574063862881cb039455f40e9957228044ff8263157e) (q (ReplayFast.packedGroup 6 0x2ad40fc8ab118ca09644d480030462009411b8e530432044408b81c7069a269c46d8005004e1adc73d83ed008e20bc2bd821b03aa1bec124853b03760b2c37181b300562adc1a2824702b6026c227802d0b7e011451c8136836734e40d984350052241205ac1f5016a2af2123c1f5157a02d455c420d956e14ec1a283dc83eb213c55b414d8f2a00aa057c7910fbd00b60fc8003041207d455e8237016a086455c80af005a2ac2057cab303c6276424389cd156d00b60158209000607e40fa8abd046e045c088802d05b202d455c83650a7a113c04d81c704320534013876f04be1b5c35d80af00ba276424389010baa2adc1b0802510fa14320fac1f903ea000c104820d090e146c29e850d1461071e01580e9115208640748422836b26540e3408d811a06d20e1c08d0385058e0468162835b02340d64045811a0112004c08d001100960468024816b023405a4067811a019a023c08d008e2afa007c08d001d02e604680b88227023408940a3811a028a063c08d018d000e0468002813f023404f4135811a04d2058c08d016104a60468128848302341438abe81270234049423f811a08fa11ec08d05e5058604681608477023419a4239811a0c6211bc08d0771054e046815282a302340a8414d811a05320a5c08d029505260468148846302344264195811a06520a3c08d028d050e046814284570234436413f811a04fa09cc08d0271034e04680d2826702340994229811a1d0a112c08d0c15088604687f1157d086604688e2825f0234097412b811a04aa108c08d13d50836046845e841702343304119811a046208bc08d022d0456046811480a702340294111811a0442085c08d021503f604680fc81df02340774209811a0b52076c08d01d903a604680e881cb023407240e1811a0382103c08d108d080604684d5157d07fe046856481bf023406f40db811a036a0fdc08d17162afa0fcc08d09c907de0468556833702342d34181811a066c55f40d1871203440c08e3d101502b655b80ad0e721b920fac5e9005507ce1d982bc83e325b42fa41c7838e06fa0eacab71c0207aa0c9c1d5025903460c980d0812f25bc31982f1012d07b621e85f483d737ac48841e192d607820f4c85d12d5078e559802b1572026c02081eb03de28f20ddc5b50afa091c04b419183221af455c411b860a0eb2054cd391a4a046c05440b381662aca054cc65156218040dd84c28053006c01480a883b3146c10441d3842a176c3aa41558636055433141cf9ca61bec1fb41cb87c207120e4c1e11132110a0e2c09b089e03e20e1c94312a61552068ce5b01a107064ca8182837f38fc55c834d088506f66928905075628320dbc2d902e1055655b83b702a905d60a7822d02e906d647188fe836718ec0028936836301541ae41af909e2af20d6c8e309ae00aa054cab706c202a20b1c8e31572058c34783c283572acc171816d0f59068e47e808d06a502be05783f882b308740038158818b0314557400d8026003204bc097011a08aa0d0c007048106561b88551157d031e00180c6817f010405f40a58d2a02920c4c195038900e6003803880cf000c0338abe806b001c01a40cd819a00aa0c3c2a71561061616c87ae82c725540b14171800e05c20c1c28d0df505ee003883682cb08740b24179943e00aa0bbc007121d058e0e689450fe5047e08f87ba82b30b5c19b40b399ae02ca02dcceb156a12e402d409782b2025a003c0070055056e003802a82b30c740464045808a2afa004c009157d00960128abe8227044c55f40a381462afa001c003157d054e0ff8abe82a30c3455f414d8cda2afa0a5c51d157d05261678abe828f27ec55f41438e322afa09fc8f1157d04e64488abe81a7034c55f413390b22afa097c785157d04ae3ab8abe82330bf455f4117927a2afa08ac9e1157d044649f8abe8217292c55f40fd8fce2afa077ca51157d03b63f48abe81d3249c55f40e593c62afa070cb8d157d037e5488abe81b72a3455f40c585b2023c06a80ee817f0b243fe40af8f2202ba022ccd719d62ad455980450ada3142054c24f1001009e0138ab681472ac4069870710dd023655b85d706c20d62042cab90482037c195851702150206290844c80f70b641a7407189b606b41e54057956e14ec303405581f21c9c07740218032007c010838280730b6425284a7064e1aec48b813c8063087c10e8ab90136113c12b83e30d760f840188708801300245c58aba801300244998aba803b0fac3b64009956e00b40048ab90e3e00ac04d885b0006007410e821f0736226c109848700a9007601c8009157200b4015809b05b23494139807b0516319469c80570d3637ac01c800915722aec55b801d1ac61ffc016802b05b209cc1458d391a4a31940d3819d0342257c44a8ebb1c7e06dc11e87bb11722aec00e802b0036007c4ae834d0101015e0818cd7008214940df4039805600e44c2404d828a022201ccab70a8a2aec49f893d005a002455c802b01360b640428039001200ac38f808d0e3e002455c8085047200ac0a2809b016e098c22789db116619ac044403985c20524026802d1572216c22c85a1157a193401c404d84da088c10a821f0006015c38f802b15760b840a4804d156e087c29885451572026c2e884530a0e27b41fc80a30152143c35d404d81a62adc0a4821f0a62) (ReplayFast.packedGroup 6 0x9416c80030a4e146c28b852100c22aec01a851b1d762ac435680251ac6001c6928c65034e067438b891912be02cc2f88ab309fa036c675800b156a223c73d80470c6a119c72982b51c02266441786e10856070421882490119018605c812b044605ac3b182c304da030c04583f30eda3aec5588abb004a358c0038d2518ca069c0ce87171232257c05985f119d6335c4b284fd00162ad44478e7b1c021b840da8995105e025c4e586f500c203cc40340979c023aec55d836109fa00946b18e7b000e001472981cf0a7603cc1248197013206ea03acabb006a0d84040403599d6001c6928c650e2e2aec0128d63034e067448c895f00162ac455a888f1cf603bc55b8e0109fa0d8401a802b156e03bc1b0802d000608dc69c80071a4a319438b869b15622ad44478ceb157600946b18005016622e40c48d4f18a21fec35681871242149451c8075157100d64b980351c7a38fc112805d01ca3b346f584870d8618d415a884f0a761b8475d850d132a08ec293852502263b7476f8ab318a227a450787770dfe066201ac02b005a000c077823701da01a467580071a4a319438b8abb004a358c0d3819d1232257c0058ab51cf60b6404b8c5101fa011c02e806702322ae422c813f0002113c3c8811d0342035c06a83e103aa1b8c01a8227037e064475d80a90492092c0f881ba81fb394c04b8c5119d6001c6928c650e2e2aec0128d63034e067448c895f001638044b987b103c2044c07e8ab8823b059c01541138056394c1b084fd01de2aec0128d63000e349463281a7033a1c5c48c895f19d639ec1128deb090e213c29d86e10122143475d8249049614940dd80a901a1025e27e80ef19d6001c6928c650e2e2aec0128d63034e067448c895f00162ad473d87b11bd617c404b802b15622aec356802d0d1a272c4b186e9075d025e729820f1c021b8c07e80911cb62ae4124824b1d9a02340ef809681fb2aec0128d63000e349463281a7033a1c5c48c895f1bd617c427e8ceb001639ec70086e30dc206440da824904960b2c15c81ba807f174401f40ef956e213c55e40e595762ac401680030d1a054c4e5804701ca25a40778ab1005a048c09281b912a608a2077c1190e0e070c1d740e5956200b44a58949045228b408940dd9cf606d441789951d9a2aec0128d631256068c0c88edd1dbe09242768a0f03da025a058c601016103667008ab7000e349463281a7033a24640f440c9805a000c13381fe816b00b4001820706ae07fa049cecd04922574049408d9d9a213c75d8160810314ec100407d8442314203ac3730449017e01582d9000e128c24f826c80bb081c016822b01ba044a02ac02d0006081c05c80e503fd0126015802d05b20b3418a85db00d100fe0158ab905b20202016c02d157600ee01580e915722acc102809b00a6009410c82d9089e071c0d58041030a0e343d68203038a053c116803b147a02ec1318ab70b32090c02f847d08320d8431380c9035100b60168ab51576045c088869d01d206b455e80d3041600fa005cabb004a358c0038d25001606946f585fa805b00ac02a8049000e2aec0748ab9013607ec16c8003001201d403f802d157603a455c8ab704320c7c0158abb01d22ae40128009000e0154111811701fa2ac4383807d01ea0b6410c809b089e01740b48ab706c21514024839b07c225fc0c08a1700d617541a482ed0e82200410689ba805b00b435d879113b2121c409405580562aec0748ab9089e012405a808d0136086402a80ef016e02ec131847d01122adc004854506c205ac039818b02c501560158abb01d22ae404d82190a7a036408e802b157603a40128049000e000c02981fb005a319455c80550a7a276424380b501b21a1466b81031a4a069c0ce8e3f1a7202240098044823b02ec4d140d986c22ada02ac02b157603a410c8ab901360142024c02b157603a40038ab9013607ec088811704320b64001814501ae046402a80d90f220d9c02440d980562aec0a2800303f604440748ab9022e046402a8219006102d60158abb01d2086426b408d95662aec05a85d501b205cc0b6802b01d22ae455982050136086416c844f038e07bc02088b3011a196c1928175039504060038d25033e06744d4810318c903664c2802a816b00ac4c28abb01d2009410c802b156605b40b98ab90136113c0f781e304c6090c4ed81a8813306f4068406d823a05e421a888a80ab16844ec82111579011e06c8ab10c6a090201fc02b004a001c0748ab91c7e014c0a28d391a4a00fc06a8c65034e06740d6802d07c2011438b8103105a0022022c02b1d762adc73d8e53069a380404189a7105e0d840038d251ac626a434d895f03aa1bec12481bb0a760d144258099059614342ea85d10dc6145c05688b8807f00ac558888f008a380455b8025000e03a455c809b00a60d3471f8e530432051416c844f038e00b41b086bb1bd6020c166805d134e319429d83450efa011c42582c50baa143420382ed1c02358c0038d251a72069c675825112be232455b8ab909fa39ec71f8ecd007e08e405986e0808f00ac01282d901d20b3431a8ab90136178433f835b132e040402a40458d862ac2016c3651571009e015884b00da0f82012c0250d8a2ac2012c02b016a38fc0168ceb02b634940ee82470136113c7008ab7010608240fa8ebb157a)))) (q (q (ReplayFast.packedGroup 6 0x20c6f5802f157600946b18e7b000e349463281a7033a2ac416c8d39002a121c1b9873d1d9a145c66b81030d3624644af88c9016e008c015800b016e38046f58abb004a358c0038d2518ca069c0ce8ab706c2151400a84870e7a335c081891912be232469c869b00262af41b985171d9a00d401680691d76001400685d10baa13f40418e7b05b20d041b2877d015a2ae471e88b901b21b8c37081c9032204a40498edd1dbe11e400f809509d60a6413a803102f5008e1a2877d015a0f841cd88b9009201ac04786e105da1a7c23c85b1025208ec01180890d1a126c0be403182fe018c0cd4015805600d40168013157a001455b800b157608a41128459027e2ae42278031005600342ea8ab7000e174401a802d00262af403482d90452116409f8271052e2aec1128ab9089e1e441b0800b0a8a00bc012801501aa01241768085008200ac00a8ab7006a004c55e8abb044a2ae4005800506c60222020c1550eb61ba41ae880080630e6c19284cc802700ac00685d10baa2adc1b0800b06c600d4016800705b2000c28d87c3090e11ec0a48229011e116427f826d052e124c212400580562adc00583630026012c0158007035600342e885d5156e13f41b0800b0a8a380404180351bd600bc55d80251ac639ec6328ab1005a349416c80031a7208dc00780ed013600c475d8041090e038410883730e7a062c766851719ae05940c68103020205ac34d895f1192001471f8045001a00d4017800b15762ac401689cb01ca04cc3ad8731020e253c50c85370ab20434087862a808b394c05b834d0e260d140e885b10efa02b4417869f080e22e437089950476060c04f895d0492039c3b0829903760c3c06881fd00da1cc403e4005805638046f58abb004a358c0058041090e059455b83610a8a1cf466b810112be23240b58c650206063476680070356062c0168035000608dc0768211001e026c0188ebb002600342e885d506c6020c0178e7b1a4a069c0ce8ab1000a34e4022868d139604cc023875b0e62041c082810919da286429b85390ad6259408681e70242043c449813b126e0a440fe815f124202c2025cabd08f61f0a020c02b000e003c04d8031005a00d4001821d002600342e885d5156e002c1b18abb004a349463281a7033a0b6469c8229044a06542d58459028e38fc0b4829719ae040c0228ab706c201442068878801b00ac55b836100160d8c2a280351576009401682d9001a229c55e890100d208a411280c708b204fc09c804100562ae422783d307c501061f08073052900d6015800b1576009401680030bb600340208abd1202012c12b8055044602d40ff8459156e00d4514405580562aec012800b0bb60034025825700b2217a025c00b0bb60ea2020c00b113a2ada018c02b036e003a017c02b1576009417482d900620b142ed8ab10d861afc0208abd00ce04fc356802d009603dc0038459040e2db4117802f02ce02ba025c02b00160b6455880311576010455e80bd05da1b0c016802505d20b142ed8003046e046400086bf00ce1164003813f0f2205ec1038ab90ba21754356836f156e113c14b8084808300ac0058abb004a0ba416c8031058a176c55886c30096017423a86ad005a01540dc845100c211642ce8229090e175429e851b00ca010403882d305a20de406240618056001c0188ab115761ab416c82e90e9e00b40058025058a176c02a81b908a21b0c025805d08ea14f4237851b00820334154803d01890156005836f0a7a0b4a025c02b000e2ae42d0809b00622ac455d86ad05d20b6422780f7023a1b5c0574031801600b410e821f006201a455e853d0083095c16940318056087c10e822315622aec35686c30d7e0ba4005802d05b2000c2ed804b04ae09140ff845900822af402a8ab900621dbc45b40418056087410f825700160d4441e81db0c1a11ea01ac02b043e08740058031014e0e6a005cab7006a176c00586471579002e01a85db0016191c75d400b95762ad40458001012e04640238e53156201845598deb0c6a03b434e80d30e0e33ac6328cd712ca001c69280251ac602cc0208e3d157200d406d85db1a721c5c0d3819d1232257c005888f1cf63b3403a823f01f610c204bc0411572081c01a83610bb600b400181ff090e14ec283408b80822ae4103803506c2176c29d808b04460322045c02b157600d4020800f004a176c42f4075957600d44278ebb1d9a042c55a80611566034c63280071a4a00946b180b31a7203c40208ab9040e13f406d80df19d61c5c0d3819d1232257c0058ab1111e39ec01680750c5e1ecc21985c70ff220346a788c10c0205bc11988af0ad217140988a031c02289449a84650252075c4e489cb0a6901d655d80251ac61bac3008ab919d6001c6928c650e2e2aec0128d63034e067448c895f001638f43d881c9006a176c73d89bf12da04d2030c03506c2176c29d88be808300ac55d803506c2176c0128061007e01d402089f1117e033c00683990a8202fc14b815880eb00ac6f580611c7e17a475d84fd1c022aec0128d63000e349463281a7033a1c5c48c895f016617c469c80f119d6002c37080dc80c300d41b085db00c214ec45f406180562aec01a83610bb60094030853b06ca1cdc1f0876f12fd018603a802b1562054455a8ab301a637ac227800701362aec01a83610bb6) (q (ReplayFast.packedGroup 5 0x71c55c844f0136265c4ce821904e6003401580e915722adc0e3844f084e0fac050814102d20062006c47d07c20b0c10b86b5019600344ef84f907990086010879102f61f144ef82c3051210842ea8626805300a455e402f8056001416c8007042a0fa404d82eb05ea09dc141828104e2106421083eb0c3900a607481ac80330014015802501d22ac455c809b010e085416c844f06ca0f8409e82cd0c1a00dc0d8400b801614ec55b40158056026c0a680148017002c55e884f156d004e00285d505ea16f2005c02b000a0dbc0128007042a0b6400c809b001616a4145879100ee085c13a845900fe00140158007042a0b6404d827502d603d404383e9089e2adc00982eb05ea1d040148037027a0cfc19283a4805300ac227838b071e149c0e6845b0785004e002802b042a0b6416683e10452121c109400b800a00ac00c82d9000e08541f48ab706de00cc1278013005600141b7801900662ac416c8ab713ea093c003821507d2113c04d85bf040e00a4002802b05b22adc1278007042a0fa41b782890016145c29080f3068a0eb2014c27101ea1d8c1f983e7076a1db41c8814106720ccc4e7877d0f960af42b780bd129e0eba009c03f001a0a24005851701e60d141d6400d8056001416c8ab713ea0dbc003809b005e113c10a82710ec6116401a803d0052003400980a101f20f0c19283e1090e190a01ac02b000a001c10a82d9013609d401f83e9089e2adc0a088b30672065c19589c5078a102c3be8409006e0af403788b680672adc002802b000e085416c802108b2000c1148237090e0454321811904260132017c0050056085416c800702ee017c127878c804700ac0028ab9040e0094003821505b2146c011899f0b3a165c25283b501c610940f982cc804700ac28d8095013a2ae40c9824f11ee0f2200cc02b1572081c55b836f0032023c0178ebb000607dc08a802280332ae41038019024e000c0fb401986de006475d8003004500be0158005042a0b64003851b03b200b428680d7006612442f9402d8a36230a011c02b000a009455b8e7b18ca2ae410385bf1c7a13f470080831bd60dbc0038d251ac608dc0fb8ecd090e14343e4852d0a4a2ad4559815d016623240f586e10dc607240948191105e1b64124866703761e2408c8e5b020e028c729401b8dc2232447e81c9105e0244124823b125603fc11e40198056001410a82d9000e125402f850c802b00ac002821505b2001c0ec88d4802700ac01e801b0032149c1e6400d80560dbc0e6876c80170014015844f0f1e1e82002c02b006a00b40098abd00d23aec002800d0ba2175455b84fd06c2002c1b185451c02) (ReplayFast.packedGroup 4 0x3ac07d872d00b6024400d801f01250026002802b042a000c55c80e91562002c2bf86c3025e001c0dc8451156e00240068abd02ee04b44cf84590451003600182251571002610881ae800700ac00c80d701aa2adc0018005003a09e441d4003805600140068abd001600641748009003a15fc55b831b00060354003821505b216ac243818f0f920fd415583450066046a00ec5bf000900260158005156e007455a8009003200841f080730a8a190a010c005003a0d0c55a401d956e002c0068abd003200ec002802b0b7e052c1a28ab1111e044407481170432035406b82e90136034c34e820b089e0c7c31a870b08ce009c05280430176055c1c34019956e00ac002802505b2001c0068abd042a026c166827704e2116400c811100ce05141408181050609fc41d4019805600140128007042a0b641668277050609fc00185ab090e1c4c55b400d80560014003809b042a0b6427f8277000a00ac01282d9013605c410a82cd01ae03541f0847b065212ac55b400b801600a40158005156e009400580e9007e2ae422782d9000e08541f4809b00a608641b7802f00420014015800b0432014c0748ab9089e00fc55b802f038e265c4ce811106de116403381070a6e003413e827b0756007420c400d800a00ac0748025042a0b641668ab7000e))) (q (q (ReplayFast.packedGroup 3 0x14844f985bf001201e40bd8275018200c2008c02b000a005c0088ab700060d840fd821505b2001c28d8039002a07642128023076e235200ccab700060d842ed853b0e6e0d94005400d956e000c1b085db0e91002e002802b0006176c01283e100f500260028ab700260a3a001c00900560014012800305b207942ef80d7156e0d842a2802d157a003c1a183e0801300ac0128003157238f473d8ab1001637ac07481b9136a31440558d63000e349463281a7033a1c5c4d4895f0bf6002418d89cb03aa2adc27e83610392380455b8e531ac6001c6928c65034e067438b89a912be2ac4766884f00ae2af475d882f013e) (ReplayFast.packedGroup 2 0x36c06f85db00223aec1b28ab91c7a1b8c29d8483010206440278521046a004c015800506ca002404e8001001a2acc012800315620b640e98ab501a6028c0a189068027394c0098e5b1cf609240dd8789085e208c0464009800a00ac0088017001a2adc00183610bb6085416c80070a76120c1a08081009e)) (q (ReplayFast.packedGroup 1 0xac000800f001500060158005156e13f470080251ac6001c69282d90006074c67581dd18ca09644d4895f001a02cc4b98deb0dc2265408f81b506c2) (ReplayFast.packedGroup 0 0x55d8ab70002213c55e40018032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000005000008000000000000000000880048020000820040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000005000008000000000000000000880048020000820040040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000005000008000000000000000000880048020000820040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 53, 59, 77, 87, 90, 103, 107, 183, 204, 206, 230, 234] 0x44000005000008000000000000000000880048020000820040040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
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
