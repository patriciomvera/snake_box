import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2c821) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23bc58871)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea35469895)) (.fork (leaf 0x106a0b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x5a09406805)) (.fork (leaf 0x1161a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023f47a87d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605408))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1622b454891) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x20230458841)) (.fork (leaf 0xde19c31847) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xe210418829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e21c436851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x117183) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xba56d2d8)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1c61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd212423845) (leaf 0xc216410819)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1c43782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1021fc30841) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xb4561234)) (.fork (leaf 0x16e2d459833) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ca33462885)) (.fork (leaf 0x1d21c434849) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x17626c4981b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1021fc3886f)) (.fork (leaf 0x1da2b45282d) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x70060)) (.fork (leaf 0x16e2a453887) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1922a444887) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbed7623a)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x120890))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x19e23c4580f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21d434839) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x109145) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d2394648a9)) (.fork (leaf 0x1021fc3e871) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb155b2b4)) (.fork (leaf 0x1e230458891) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf21c434865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023e4748d9)) (.fork (leaf 0x13a26c4988b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x116a2b)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x54028)) (.fork (leaf 0x10f1a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18e23c44887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xbc571238)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 19 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x1822fc588a1)) (.fork (leaf 0xea19431845) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a25449885) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10317b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xe21a418829)) (.fork (leaf 0x1762b45588b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da374668cb)) (.fork (leaf 0xe21bc34851) (leaf 0x128820))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e438861) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11b886)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae32463847)) (.fork (leaf 0xde1ac3182b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1ec3785f) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1d232454889)) (.fork (leaf 0x17e2bc5388f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1e43b837) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18220420839) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x115189) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xc1d7c23c)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc21742c821) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23a458871)) (.fork (leaf 0x19a2b446885) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc34839) (leaf 0xf35df258))) (.fork (.fork (leaf 0xca15422805) (leaf 0x11e22c0780b)) (.fork (leaf 0x15229c52829) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1b234464849)) (.fork (leaf 0xfa1c43684d) (leaf 0x12689c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10760740c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x119802)) (.fork (leaf 0x1822c456831) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21c434867) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfa1ec2e83d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe21a428849)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e220438831) (leaf 0x129822))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b452885) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3105208c11021441004) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xbb56f238)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 62 [61, 46, 30] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xea1a432863) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1422741081d)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1b632c4584b)) (.fork (leaf 0x10716f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021f438861) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb5d642c6)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0x107169) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ea394718a5)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15229444885)) (.fork (leaf 0x17e2c45788f) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234464851)) (.fork (leaf 0x10a175) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15229c43827) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d45a875)) (.fork (leaf 0x1a22c44888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1f22043c859) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452829) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1c43786b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1be27c4d88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1021fc3c861) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb355f2bc)) (.fork (leaf 0x1161b1) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x19a32462845)) (.fork (leaf 0xd219424829) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62744d88b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d639c71863)) (.fork (leaf 0x1fa1f43685d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1021fc3085f)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12a824))) (.fork (.fork (leaf 0x10413f) (leaf 0x43)) (.fork (leaf 0x15229c51827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14e25c47887) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822fc50841)) (.fork (leaf 0xee1a433863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2d44a885) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x10c17b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e21c437851) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16a29451885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c42883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb85692d0)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10b139) (leaf 0x110a1f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1dc3785f) (leaf 0x105603404))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10a20c02803)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23bc768b1)) (.fork (leaf 0x19626c4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xc3d8023c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 2 3 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842f821) (leaf 0xc6585308))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b458871)) (.fork (leaf 0x19a27446885) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc3a869) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422805) (leaf 0x11e21c07807)) (.fork (leaf 0x15229c52889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b232462849)) (.fork (leaf 0xe21b43284d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc788ef)) (.fork (leaf 0x1822c456891) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee19c31827) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023e47b879)) (.fork (leaf 0x16e25c43817) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1fa1f43d875) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19231c24847)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e21c434851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ca2a452885) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3105209411822042804) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11c888)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c61ac31823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1de1c43784f) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021f43c861) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb4d622c2)) (.fork (leaf 0x1762d459893) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x19a31442845)) (.fork (leaf 0x104169) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1da394718a5)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1622bc5588f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x103175) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1821041f839) (leaf 0xf3)) (.fork (leaf 0x16e2a453827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15222442809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xbfd7823a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1f21e43a859) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1a624c29813)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc6f87f)) (.fork (leaf 0x17e2844f88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1021fc3e841) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639471863)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1b634c2d853)) (.fork (leaf 0x1622b45288d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x5d03a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14e23c43883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1822fc58841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x13a25442815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x10617b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10614b) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1da3446688d)) (.fork (leaf 0x1e21c437869) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1021c430841) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xb7d68236)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1ce32463847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x105139) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x104e02262))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023c4608b1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1b634c49853)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1201c02803)) (.fork (leaf 0x16e29c43827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1101ef)) (.fork (leaf 0x13623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x10915f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc216428821) (leaf 0xc8589310))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x11e22c4380f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1f21e43b859) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x12223c0880f)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1da1f43886d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7d87f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x108609264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb0559232)) (.fork (leaf 0x1e2304588a9) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21a433829) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x2023e47a879)) (.fork (leaf 0x17627c4e89b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1622b4558a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3446788f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4c018)) (.fork (leaf 0x1ca2d452885) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1e23b4668ad)) (.fork (leaf 0x12e23c44887) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbbd70238)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1171bf)) (.fork (leaf 0xd219431825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x720dc14827)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc36851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2022043e871) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb6d662ca)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61bc35863) (leaf 0x12581a))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19a31446885)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b635469853)) (.fork (leaf 0xfe1e43b867) (leaf 0x12b826))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x16e29c51887) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11e80c)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625c4a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f236464859)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x16e25c1b817)) (.fork (leaf 0x1d22a452829) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1c437867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23a454869)) (.fork (leaf 0x1021fc38861) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc216424819) (leaf 0x11a884)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21c434829) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762744d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d638c51863)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2c45682d) (leaf 0x16fed85ae))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1e43a855) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x64048)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1181ed)) (.fork (leaf 0x15222443885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x202304588a1)) (.fork (leaf 0xd219c31827) (leaf 0xd259d244))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16e25c49817) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746685d)) (.fork (leaf 0x1fa2043e87b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1762ac5188b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b434851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2a452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3043085109211421841802) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb956b2d4)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a2334648c5)) (.fork (leaf 0x1e2304588af) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b235469895)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x11221404805)) (.fork (leaf 0x1101a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23bc748b1)) (.fork (leaf 0x13a23445885) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xc458123c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c28821) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4748b1)) (.fork (leaf 0x15a27446885) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x108177) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x9a11406805)) (.fork (leaf 0x1622a4538a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b232462889)) (.fork (leaf 0xfa1c436865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023f47687d)) (.fork (leaf 0x1ba2744681d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023e4788e9)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x20230450841)) (.fork (leaf 0xde19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xa213424845)) (.fork (leaf 0x1762ac4582b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a428831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023f47c8c1)) (.fork (leaf 0x16a2a452825) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x18a29442805) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11c808)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c31823) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a626c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1921a424845) (leaf 0xf21641c819)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021f43c871) (leaf 0x133836))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb45612c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ca33462845)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1da394718c5)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1021f43c875)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464891)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x73)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1922a444885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x380400610bc17028020) (leaf 0xc958b240))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x14224447889) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f21e43a869) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x19e23c2780f)) (.fork (leaf 0x1d22a453829) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x360680c918c31044048)) (.fork (leaf 0xda1942682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1021fc3e861) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1e230458831) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x103133) (leaf 0x2023e46c879)) (.fork (leaf 0x1762744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1d42e83d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1da2b45582d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x5b036)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x12e23c43883) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x2023045f8b1)) (.fork (leaf 0xea19431825) (leaf 0xd0599244))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a885) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x104a07) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x10314b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3346588d)) (.fork (leaf 0xe21bc34831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e430841) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb7567236)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce32463887)) (.fork (leaf 0xf61ac3182b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18210418821) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ce2dc53887) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x15623c4688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xc257d23c)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217428821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e234458871)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x1b235c69897)) (.fork (leaf 0x1f21e43b869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xda1341680d)) (.fork (leaf 0x1622a453889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfa1c43682d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x132834))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x119882)) (.fork (leaf 0x1822c454891) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x114197) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x19a32c2684b)) (.fork (leaf 0x10f1ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1be3446788f)) (.fork (leaf 0x1e21c428831) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x42004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3105209411822042882) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xbb56f2dc)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xd219431845) (leaf 0xced96242))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1c628c31823)) (.fork (leaf 0x1762bc568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1da344668cb)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021f438841) (leaf 0x10c611420))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb65652c8)) (.fork (leaf 0x1762dc59833) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x19e32463847)) (.fork (leaf 0x10a169) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422744d81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x19231444885)) (.fork (leaf 0x1de2c45788f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0x10c175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ce2a453827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xc157b2f4)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1c619c32863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x340580a012223044010) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f21e434839) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x720dc0c817)) (.fork (leaf 0x15229444829) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1c437867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f23a464869)) (.fork (leaf 0x1021fc3c841) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11a804)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19231442845)) (.fork (leaf 0xf21c434849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce38c51863)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ca38c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1e43a865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10b13f) (leaf 0xc3)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x10f1ed)) (.fork (leaf 0x18e29c47887) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023045f841)) (.fork (leaf 0xd219c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e25c49887) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43d875) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x820fc1c837)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346288d)) (.fork (leaf 0x1e21c437831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14621441803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb8d6a2d2)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1422744681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc608bf)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x9211404805)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23bc76871)) (.fork (leaf 0x1962ac4788b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xc3d802fe)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 2 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742c851) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23a4688b1)) (.fork (leaf 0x13a2344280d) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21dc3a839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x720a40c809)) (.fork (leaf 0x1d22a4538a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43282d) (leaf 0x12681c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d239c648a9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1e2304588ad) (leaf 0x181efc5f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1702c050040)) (.fork (leaf 0xce18c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc216428849)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e21c434831) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e4788c1)) (.fork (leaf 0x15229442825) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3105209411821441004) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xbad6e238)) (leaf 0x1ee2fc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xda1a432863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a626c49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19a32c4584b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1021f43c841) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb55632c4)) (.fork (leaf 0x1762d459833) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x105169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0x108175) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x7f07e)) (.fork (leaf 0x1ce2a453887) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1922a448889) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xc057923a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622844888f) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f21e43a839) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x420740c815)) (.fork (leaf 0x1d22c4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1c43786b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1021fc3c871) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1101b1) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x19a32462885)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1762744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1021f43085d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x60040)) (.fork (leaf 0x15229c51887) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3345686d)) (.fork (leaf 0x18e23c43883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xbd5732e4)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 0 6 (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1a433863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1181f7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10817b) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe21b41882d)) (.fork (leaf 0x1d62b45582b) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1da374668c5)) (.fork (leaf 0xe21bc28831) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14621c42883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x19231c43847)) (.fork (leaf 0xfa1c43686b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x108139) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1422744a81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x2a04c02803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc357f2fc)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x380400610b816028020) (leaf 0x120810))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x15e23c4580f) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1be35c69897)) (.fork (leaf 0x1f21e43b839) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x107145) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622a453829) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21b42682d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021fc3e879) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822c454831) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c24829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23d46c879)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1151df)) (.fork (leaf 0xfa1d43685d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1021c430851)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x4e01c)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e23c44887) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de)) (leaf 0x1ee2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x118a2f)) (.fork (leaf 0xea1b432863) (leaf 0x122814))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16a2744a893) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x15229c14827)) (.fork (leaf 0x15a2ac5182b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1da334658c5)) (.fork (leaf 0xe21bc36831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1021f430841) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11b806)) (.fork (leaf 0x1141b3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ae32463887)) (.fork (leaf 0xde1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x16a2944a885)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1aa34c49853)) (.fork (leaf 0xfe1e43b857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16e29c51827) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x113189) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11e88c)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1c619431823) (leaf 0x121812))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109147) (leaf 0x820e410819)) (.fork (leaf 0x1d22c454829) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1c43784f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1822844e891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1021fc38841) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xb3d60234)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a424829) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b62744d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xc214424811) (leaf 0x1d638c35863)) (.fork (leaf 0x15a2944682d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1f43c875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x6604c)) (.fork (leaf 0x15e2a453827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19222443885) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbe57523a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1822c450841)) (.fork (leaf 0xee1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1762ac5182b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b428831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc788c1)) (.fork (leaf 0x16a2a452885) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x110a1f) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb9d6c2d6)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x13a2544681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1822c4568a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea354698c5)) (.fork (leaf 0x105177) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3a05406805)) (.fork (leaf 0x1131a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x19a2744688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xc4581300)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52e0a58bf681ff03fc16ec27517c503fe07f82dd80560b7616c82dd979a0b765e782dd97860b765e282dd976a0b765d082dd97360b7657e8b9c8047008c16ec14b05bb0b6c16ec02905bb0c2c16ec2df05bb321416ecc5f05bb31a416ecc8305bb31bc16ecc6d05bb2fdc16ecc0905bb306416ecc2905bb30fc16ecc5705bb30e416ecc3b05bb30bc16ecc3105bb309c16ecc1705bb301c16ecbf505bb2fb416ecbef05bb04dc16ec66d159d00a601482dd861630aa014c02905bb0b7c60d402985b600a60148c0a85b7052c16dc31117f5052e0a582db84ea2f920a5c0ff02970c145e940ff805603fe16e8bb680572ebc015c2611761008e011802b98be31aa011c02b00470c44011c02900470c2c011c2df004709d4011c2dd00473164011cc5b00473114011cc470047052c011cbe500472fec011cc0b0047306c011cc2b004730f4011cc3f004730bc011cc2900473064011cc0900472fdc011cbe30047008c07fcbb701ff2f3407fcbc301ff03fc5664023975e008e0118bb082970c140a5c2dd02972f440a5cbd302972f140a5cbb70297052c5d8402b85b600ae185802b85be00ae014802b862200ae13a802b860a00ae16e802b85b200ae620802b988600ae617802b985600ae60d802b981600ae5fc802b97f600ae5f6802b97ca00ae5e8802b97a600ae5e1802b977200ae015831597362e82188c27506230c445f3427597b609d613a8bdc85b70c2c16dc2db18590c2e60f830b8006308216dc2df05b70b6c60e42df981e0b7e13c8c1085b700a416dc2db181900a618b8029862200a65fe802997fe00a65f6802997ce00a65ed802980522f7216dc2db05bf0c5c60042db85be0b6e16d8bea85bf0c2c16fc2df17b10c2e18a830b86162f0218ac31d062b0c545d6431d9f6e0c767da8b98862f0b6c18bc31117d10b6e16f82db85b62f5a16fc30b05bf0b7c5df430b862a0c2e1858baa862b3ed418acfb3172d0c4616d8311860a2f5216dc2df05b70b6c5de42df86160b7e16f8ba886173ecc185cfb117290c1616d830585ba2eea16dc2df05b70b6c5d342df9f620b7e7d78b9285bb0b6c16ec2d917490b6e7d782db9f5a2e4216ccfad05b33eac5c742d585aa3dba16bcf6d05ab2b8c7b5400b801638a2168c00b1c4d0b3e0058e24858b002c71142b98016388215bce1f00172b6470e40098012002e5af800a853f002414fcb5d0015001e004800796b6002a002c005000f2d540034295800a0a565a98006851f0014147cb51000d0a36004828d9656002a001c00500072c5400340018002000e589800284fb000413ecb11000509ee000827b961e000a13cc00104f32c340014275800209d6584800284c30004130cb0500050976572825d95b62bca12ccae304b32b64578425795b6095e5728aee84ab2b6412acae315d9093e4d8800a849726bc0054245935a002a121c9ab001508b64d4800a8457269c0054229934a002a113c9a3001508964bd800a842b25e4005421392ee002a108c9750015083e4b9800a841b25bc005420b92ca002a104c95f0015081e005820792ba0022102c00b040b256c00442038016080e4ab800883ff002c0ffc955001107ee00581fb92a600220fbc92d000d07d6495800683df24a400341eb924e001a0f4c925000d079e491800683cb248400341e3923e001a0edc90b000d0766484800683ab241c00341d3920a001a0e7c8fb000d071e47c8006838723dc00341bf800e06fe47a8004836f001c0dbc8f1000906d600381b591da00120d9c007036723ac00241af91ae000a0d6c8cf000506a63b9800283431dc400141958ed2000a0c9c6b100150636356800a83071aac005417f8d52002a0bec6a7001505ee352800a82f31a8c00541778c56001a0bac629000d05ce311800682e31884003416f8c3a001a0b6c00302db184400041538006054e307800082a3000c0a8c60d0001053e2ec8002829b1754001414b8b9a000a09ec473001104ee2388008826311bc004412f888e0022096c445001104ae2218008825311040044125887e0022091c43d0011047e21c8008823b10dc004411788660022086c43100110416217800881f710b400440f988520022075c00901d7108c00540e9801203a6210800a81bf002406fc41f0015032600480c9883a002a063c009018f106c00540c587620012061c3af000903061c28004817f0e0c00240bd8702001205dc37f000902e61bd8004816b0de400240b386e60012058c00501630dc400340af800a02be1b78006815b0014056c36d000d02ae00280ab86d6001a054c00501530da400340a7800a029e1b38006814b0d2c00040a3868a0002050c3430001027e114800081230894000408b82f60022043c177001102160ba8008810705c4004408182de002203fc16d001101f60a8800080f7053c00040798296000203bc0c9000901d6063800480d70314002405581860012029c0bf0009014605c8004809f02d4000404d815e0002025c001009702b40014049800201260558002808f0004023c0a9000501160008045814e000a020c001008302940014037800200de0518002806b000401ac09f000500ce042800080630204000402f80fe0002014c07d0001009e03d8000804b0154000402380a60002010c0510001007602680008033012c000401580920002009c0450001) (ReplayFast.packedGroup 6 0x109c7764481884e3bba23ec4271de10fae77f83eb87d63c0223acf5708eb128c7ac44738b2611ce28f856688e30aec17a446f878e11be512846f871a2b9a21ac007086905a60b4810e88db122c2ae446b959e11ae32f846b92661a22234c49b08d3125c12c44678552119e245843a88cb204c42644638c5e118e31b825688af266422bc99b08af2b4422bc2350399111e147844789ba0df21c6c29507191116509844594321116246856688870a54221c4f7071b0f7c1c6444189ae110659884d0887f275c21fc9d5087110f6509843d9432157221dcac308772af421dcac908772b9c21cc5210ac110de570843786ae10de2ce841286530ca456e4433901a2132218c39d15b910be1d9842f94aa10be106842f93120972216c399085b0e4c12a442b95ae10ae55e80bd9036213205dcae7017702ec05ec0bd0b0d0c7e561831e8853247408741b18dca06c60d88ad2884f3b9c213c0051dd1109622b84348847062c3dc44219266108649c8256846f08dc210c78f15a1107e508841f926e240a20ecab115cd106e396825c88231e6c3df440b827e10260478aca880f2964203cb8714a910163cd87be87eb13742ae43d3800e0f4e4e183f483d32b9c0f4caad03d307a455942e385760b8e15a82e3857a0b8e1e982e287ff04ac12c43d383fe0f4e57383d3956e0f4e50983d395a60f4e51283d387a62b321fec605117d0fee48d83fb9232095a1fcc06907f3179456543f590c225b2171c2bd05c70ad4171c2bb05c70b8c1fac26d15990fce57083f386ba103a171c2e307e72b9c1f9cab707e7284c1f9cad307e728941f9ca5b07e729741f9c3f507e708e41f9c3f307f32b441fcc26b15990fce57383f3956e0fce56983f3944a0fce55983f396fe0fce56e83f3933a0fce1f983f995c20fe64ef83f993d20fe61ae84ce87ef2b4c1fbc79d07ef1bbc3ef43f595a60fd651283f594260fd655b83f594c20fd61e98acc87e70ee41f9c98504b90fc6371825c87df18f43ee43d384d60f4e13683d395a20f4e52e83d387720f464c283d1931e09721e7c2b5079f0b2419a43cd89160f2e11a84cc87930d9457043c7945e0f1e51383c795a60f1e27c8ae682d305a457043c58d960f1635b825c8787064410b43c1843e0efe0eb83bf83be09621dec09715bd0e5e2c48ae687230e5c1c8c39104a90eee2c38ae687732b4c1dcc6d507731e743ef433795ae0cde19b8844876f057c1dbc161076b211456b43b394b60ece5c18a58865b0cb456e43b19f523ee21d7cfa71f7100060008ea8875b000475343ab80023a921d4c0011d450b6e16d8d5e874f0b6c6ae43a385b6356a1c5c2db1ab10e2616d8d56870f0b6c6aa4023804633aa07ec0fd19a90e1607e8cd2870703f4668438181fa333a1bfc0fd19990b7616e8cac86f70b74655437985ba32a21bbc2dd194d0dd616e8ca4805300a464d43738052326209ac13518f90dc609a8c7a826704cc628436f8266313a06cc0d918690db606c8c3286170c2c612436b8616308a16fc2df18290da616f8c1281ff03fc602409981322fca1b3c09917e109d613a8be086c309d45ef402b80562ed21a5c02b17650b6616c8ba286930b645d043479f562e321a2cae514690d0e57287ac867f2b8c27e430d95b20c32128cae304a10cf6554833d89360cf627a858886772b2c19dc03906772bd401d433782ba2b3219ac84d15ad010e0218aca849b1484126c1d7049b093414d433388b60cba198c6bb0f710cbe1ae832f89160cbe11c84cc8657284c52e4323931e297218fca1314a90c7636c831d8dd6097218bcadd062f0bdc18bc35306490c1624c8305893a0962000ce9d0003000474f42db9aa20b6e13e8d52829710445704029826a00a6640802980520c1209ac133026b052c09a4029829600a60148c5682670364099c133186d052e099814b85b630ea06ccc2f01b330c406ac0d501b32b3c06cc63501b32b3406cc0d91595035606a8acc826b314c09acc5f18cd04ce09981358616309a099c133026b0b7c60b413381fe04ce0a58c0681ff026407fc0ff17e902665f6809997de025604c8095959e02563038095812a2b2a011c0fd0047008c66b40fd999203f61468cca8047008c07ec02901fb0b6c07eccc501fb32c407ecc5f01fb04cc07ecc6901fb315407ecc5701fb311407ecc3901fb30bc07ec0fd159904ce16e8133804604ce07f8133829604ce16f813385b604ce1858133998a04ce62f8133998e04ce6568133862a04ce64c813398fe04ce09a813397ea04ce603813382660c5e60b8317984e30ea18accb3062b32c418acc87062b2ca4644413381fe04ce0a5813385be04ce1858133996604ce658813398fe04ce640813398da04ce637813398ce04ce6298133826a04ce5fa8133980e04ce60b8133984e04ce61b8133985e04ce618813382660c563328ace826b31bc09acc6d026b32cc09accb1026b2fb409acbef026b04d418ac667159d008e16e8023804632ba16ecca105bb09ec651402380460b7616d82dd80520b7664e82dd993e0b7664382dd99120b7616e831598720c5662b8315860a0c5663f831198da0c465938c6e860b317c63442dd99120b7664382dd985e0b7658c8c3080530b6c014c029187d0b6e16d82dd861630a216dc2db05bb0b7c60c42db82960b6e16d8c08804703fc011414b81fe)) (q (ReplayFast.packedGroup 6 0x4de5098137951604de49d8137959e04de0b08137856604de09b81438baa14da09bc24f026f08a409bc365026f0d5c09bc35d026f2b7409bcacf026f0acc09bc143026f04dc2dfc61d0b7f16fc566461d81aa1876159861d83c218762e6861d83161ee2309c7dd15a518262f18aca8ba72b7c2e9c8570ba7182446245bf959e16fe56f85bf81a216fe30c85d28487090c5664447950e157217ac2f515ad090e1b2824386ae090e1ae824395ba090e2df8243959e090e0b082438c26090e5a78243882a090e1218447849e111e114844786ca111e1ae844795ba111e56784478566111e0f084478baa111e2f984478a6e111e11f84478b9a111e11a844781a2111e56884479596111e2f184478d8e111e4cc87208487093c121c22904872b3c121c2b30487050c121cadf0487090c223c24b088f0454223c619088f2314223c857088f2164223cacb088f111c30ec5810c3b166430ec3e30c3b2b9c30ec5c70c3b16e430ecb770c3b09a45694619959e186604a86198c12186629b861981a22b2a2dfc5bf0551111e06b84468c2b2b7c30ac8c90c2b19e446245bf849e16fe11485bf86ca16fe1ab85bf86ba16fe56e85bf8c2e16fe56585bf959a16fe56f85bf8c2a16fe30c85bf8c3a16fe04a85bf8c1616fe33985bf8c0e16fe0f085bf846e16fe2e685bf832216fe42685bf8b7e187e3e0861f8592187e308861f8536187e290861f95ce187e40d861f84d22b4a30ec6190c3b093c30ec2290c3b2b3430ec6150c3b0d9430ec3570c3b2b7c30ecb4f0c3b16ec30ec93b0c3b187430fc4bf0c3f158430fc61f0c432b44310c78f0c432134310c5210c432b9c310c81b0c4309a4569461f84de2b3230ec24f0c3b08a430ec3570c3b0d9430ec5bb0c3b19d430ecadf0c3b24ec30ecacd0c3b0d7430ecadd0c3b185c30ecacb0c3b2d3c30ec6070c3b09bc30ec61d15a1181e0f086068c3b0cc430eca190c3b122c2ae461984da2b3230bcadf0c2f181430bc857118918561368ad68c270e7c56645f3856617ca308c7a10c230924569460f830a183e0c784688c1b0abc306c1e10c1b08e4303c48b0b69050e567814395be050e0a18607828a181e04a860795fe174a2fdcf9b1f3d05ae0b585fb8d422b5a2fccf710bf328647b945f784ce2b320cdc26715a5065e0cd8197832e2ba22fac7bd0beb1efc2fac0d50beb2dbc205454f833a153e0d5825886b70d6c2a745f3891617ce1b285f386ba17ce10d85f38baa2b722f8c49104b10e6e2d2839a8bdf122c10f45db8bb62b9a2f6c4d10bdb047426645eb844217ae585821e8bcb33b42f2c6e519dd16d62da821e8bab025c2ea446188c217964cd8adc8bbf2b7c2efc8c30bbf2df446045c58b8a2b2a2eec2bb0bbb0ad42eec2bd0bbb2b9c2eecad30bb728942eb432d864e0cb657d832c8bb309d404c45d795662b9a1cdc39b081d107e42f841e80c32ba4030c06103990c66715831990ca38b2189ce4306273914189c31306330c6457445d595be175604a85d5811e174e46285d390ae2b2a1c7c3e3071f0e3c20b45d1871e052a1cac413072b103c1cac3950b3117062e085ba8b972b3c2e5c13f0b9705142e5c0950b97025c2e5c08f0b972b7c2e5cacb0b9723142e5c8570b972b742e5c35d0b97172c20745cf891615822e6c2190b9b2cdc11045cb871e172e1ca85808b8f2ad4573423b8476171e11b8ad6847f08fc2e3c48b0435170656f85c196da23222dfc84d0b7f1f943e045bd95ce16f655785bd96ee2ad22ddc8c315bd16e65578ae68afb266c2bec9990afb0f3456842c9859215f22dbc5e30e4116d6580821a8b6726742d9c99509a916661eb859987be0952277c6bf09dd16260478589830a085a249c5930925161e1328acc8b0304542c0c11904a901d614b807580ea0a6a0ccc1a30333066412c457f84921f02169c89905a7228c57542c385860b4e169857f95ae15f640e8ad28aef025c09f45759026212a0a0cacf028305042bacb17028515ce0dd82588adf1a3c567456d811e04fa212c4db084b0bfc212456b81122ba22adc0cf0ab7035c12a4559932a15661e38a5c8aab105457044f1873e2b82035c3c700d713c452e4069959601a6028806980d601a6021806980d22b322a9c91d0a71153e4738ade8a9b2884195454b8d762b422a4c7870a931e342a4c7930a932b442a1c187042d15065738541957a1506512854190362aca29cc99314a914de09f8ace8a6b123c10b453181a614c606682548a5f0814297c1fb0a5f128c296c50f15cd0c961928adc8a472b3c291c68b0a472dcc347451f892a158228dc9e30a37277c12e44df89be1ee2287c9e90a1f27b412e43f18daa0fc2285c787108913fe56584ff8c0a13f642b85c489f7279427dc9e104b911ce28f84738b2611ce23984f99672158a1aac3550999062e0c584f98d862b4227ac23909eb122c27ac5ab099913ce0c384f3831613ce56584ef8c661ee2275c46909a913a62168ae089cf28643dc44e58c66139635f87c089c70abc271c23909c7122c10b44d9923a13661d28adc898f2b2c263cb03098b00f4565430d95be0c3656e830d90b20c32259c4b31da912c62588f34898712cc76b44bd89663b6225ac4b11e6d12ce76784b3852a3b42258cf2f09630a7c79844ad88c612b612b84a58f3e1f0220dc7330835124e1eb8414884f) (ReplayFast.packedGroup 6 0x222c56e40fb843603ee10b80fb83be03ee0eb80fb81f6096236cc5a90ad11b5e2d486d586ae1332038c07115991b4e4c48a5c8da322fc56f40f3932203ce4c3825c81c7038c079c0f304a91b3e14789028a7b2b4429ec3f10e4d09f6342827d8ade09f60e1827d83ca14f2117c27d045d1b3657086c786ae103a362c7330d8b26fc3b1402b80562f222e9c5d31ac91b0e2e98d668d7b174c6b446b39b7a3702358cdbd1b851abe6de8dbe8d5b37946f446ab9bca37aa354cde51bcd0af615e8df88d4f0af46fd46a5857a37da2e5c5cb1d911a8e7798ef88b7f16fc7954447888e3cfa206c40d1e9117e62fc8f748497092c7be429d853a3e3234cc5d31ad51a5e2e98d6c8d2b36f46e246939b7a371a348cdbd1b911a3e6f28dec8d1b37946f746799bca37c2338c2bd1bf919be15e8dfe8cdb172c765466b8b963b32334cef31df5199e7798efc8cc716fc7964661888e3d0232bc40d1e95194e2e98d6e8ca30af4700464d853a3e3a014c02919cd192e2fc8f768c93092c7bf40238046340a322c7870c8b1e2426646418a42190624586418b2215921dec9cb077b271c1dec3bd042d18fe2c082988c770f241a44627956e189a31ac6bf0c6b1aec31acacb0c6b023c1e1462d8d7e2b2a315cae70c57074c315c1d9156118a636686298d7209721d0c3a115c1189e136862784ca189e5698627944a0caa204c6c308131afc204c40909c505e656881798e4605e60bc872087430e84566462595a218964ca86238f1a1c82310ca2514b9187e3df861f82e21ee230bc1651599183652e8607944a2b9a209c93b082517ce10885f3831a09721b9c3730be70d74570453d82ea095a20ac995082b26742664413938e2a2a1b9c53d06e70dcc56643a584ca2b4a1b9c3a506932b841a4c165081d0c5635f83158d760c56361831595960c56047821885bb2b9c29042d98ca60b6632d825685830b0416cc82915a509d62098ae082032b84080c41702032d3c20a40fd8b322b9a04ccc5f18c9008e011802981fa00a6566802985b200a6099802981b200a6185802985be00a607f8029813200a613a8029805600a65e48029978600a6014810199820406658810186de04060808c4485b30b6416ec13505bb317c63242d980520b6666182d986f60b6666082d9862a3252015c02b05b30b6416ec34705bb2e2c16ecb8905bb0d2416ecb9b05bb2be45ce402985ba00a6014837386e20dce637837398da0dce1b985f3990e17ce5938c888ba735842e9c23b1ac50af62e982bd95ae0af66fa82bd857a37ca2e9cdf50ba70b246f945cb9d86172e1478ec48b7f3c942dfc0071e4d111e79d844788c23ce2206cf43081b00247a2429d9f160a762948f8884973de4125c3c71ef508a612c822988d208a622684ce832311a41cb413f9432111a09bc229026f093c09bc365026f0d5c09bc35d026f2b7409bc137027f103409fc13f03232b2c0c8c6170323174c0c8cacf0323122c0c8c1910b9500f601f803d95fe00f2121c2470859069e1e381a7944a0eea0cfc1a7033f067c57442379c5608de42c8e2c82d7390c0b5ce4502d721dc0b5c86b15d505865098a5a827f0aa409fc229027f0d5c09fc13f02c3122c0b0c24f02c30d940b0c24b02c305ac0b0c60702c3058411bc7510f7104fe0b5813f83c204fe09b813f881a04fe1ae813f95ba04fe1b2813f845204fe127813f959e04fe2ea813f856604fe245813f832204fe2f9813f827e08de3a8823781aa1ee20c8c2b302c105ae121816b846a05ae568816b86ba05ae56e816b826e05ae48e816b933205ae52a816b897e05ae1548161969e10f209bc243026f0d7409bcadd026f0d5c09bcb4f026f0d8c09bc351026f0d9409bc229026f093c09bc13702c305840b5c16b0323185c0c8c6150323092c0c8ca1903232b2c0c8c5bf032318340c8c1e10323122c0c8cad703231ee40c8c7bd0323064411bc621046f2b4411bc999046f295411bca5d046f187c11bc883046f0f1c11bc623046f08dc14ec231053b213414ec723053b0b2414ec7e5053b1f1c14ecad3053b0aa414ec611053b098c14ec5cd053b0a74312c1b90c4b0224312c4150c4b01ec57446238b6a0aa2310c48b0c4308d4310c5b50551187e2df861f849e187e114861f86ca187e1ab861f86ba187e56e861f82c2187e30b861f9596187e09b861f9432187e125861f8486187e306861f8f72187e0c8861f8f7a187e566861f86c6187e1a8861f94ba187e154861f95ae187e0f0861f8c0e187e2e6861f846e187e118861f8112187e426861f8f8e187e56980e781ce187e0768ae88b7f05842dfc2290b7f0d5c2dfcadf0b7f093c2dfc3650b7f182c2dfc5bb0b7f0d742dfcadd0b7f04dc2dfca190b7f092c2dfc2430b7d187635d87208b7f1ef42dfc3310b7f2b442dfc5bf0c3b17dc56945bf926616fe3cf85bf884216fe1fd85bf945a296a0b0c13702c32b3c0b0c1610b7f28642dfc5bf0b972b3c2e5c2b30b970d742e5cadd0b970d942e5c2290b97093c2e5c5d50b97187409f45bf959e16fe11485bf856616fe09b85bf943216fe0b085bf969e16fe1b285bf849e16fe3a885bf8b9616fe06a87b888db033c236c0d70b31092e339824b8cea16ea09bcb4f026f04dc0a1c2a908d904de1258137845204de1ae813795ba04de1ab813795be04de1b28137849e))) (q (q (ReplayFast.packedGroup 6 0x78c12b46ff8a421bfe57386ff8a36175a348cad30d231c44348ca2505b919461c88554844f1c34113c2270da117e63008aea8beb397c73c45d99cbe39d2299ce311c8d0af67188e4c856f0af415b437586ea0ada280cd8f0ca10db66c7836c86c30d846bb434b869635da261cd0b1a4912f66858d2a8617337c67942df99be33e206cc0d906150ae616f830a81ff17e407fc0ff05730ae415ec2bd096b176425ac533096b14041b0c3610967130c259c37709790e062fa8ace86ef12d41bbc4b306ef0e0406cc13306ed00ae01580d886df00ac1b7409980560262324c02b0e5117e6015869081ff00ac07f42b980560ae215ec02b0579176601586488a6700ac2fc4501805617621b0c02b06c1130e01584c2897b00ac25e44b5805612d2259c02b09650e06015838086ef00ac1bb448180561202099c02b026512ae4178a36895327dc37f430f895612a2129c4ab061d037628080dc826b14cc1294099813204d2394c09918ed0dbe1b787288903120463940d981b231ca394c0d918f104ce06c81328c9b19347cb47278c9a3e5216acf6105a91c967af82d48d4f3d8435346ad9ebe1a9a223c4471ea91a963528f54884f109c35646a38d461ab2361c4271e15000674280008d333a1434c46bd9d061a62359ce591cd91ac672b8e6c8d1f3964737400b801638fa334c68f1c7d0e2e334838a8ccf199c1c546718cd219c2357cd871b3d12c66c38da085b734dc16d4023804634721bdc0231a350dc61b8837a826b04d425844818902318a06cc0d918c51aa67cc8f9e868f2e741a342d7973a0b5a206c40d1ea50e9e1d386a88d5b0e9c78646ab874e3c1a1d1c3a31e091aa61d18f0881b30364625409981b20262240c0d9090119367c2864c853b3e0c14e42d59ed20b52353cf6705a9092e7b2824a888f3c7422346a59e36111a213ceb9084d1a8e75b842680033a6c00046999d3200021d6ce9707591a5e74a83ac87573a4c1d546959d220eaa1d4ce8f07511a4e74683a88d231a4472440ff81fe38ca348c0ff1c5d002e70d800a8d1f386400542d19c2e0b42346ce1505a10b3e70982ce8cf3384416742c59c1a0b1215cc67905710ade70482b881ff03fc15b467981fe382a1c5cde3071519c66f0838a8713377c1c4466f9bba0e221c3cddb070d19b66ec838686ff375c1bf466b9baa0dfa15ec66b05790dd66e882bc81ff03fc1ba466b81fe374a334cdbb0d21199e6dc86908cc736dc34946619b6a1a4a32bcdb30d29194e6d886948ca336bc358464b9b5a1ac2324c6490d650db66d486b281ff03fc1b646499b5603fe07f8d8c8bf3364407fc0ff1ae9176607f8d7885b7353c16d436b9a960daa2e9cd4906d50da66a383688b9735141b443679a860d9a2dfcd4106cd0d862df8360869734f41b040ff81fe0d2a2dfcd3f01ff03fc69144c39a4e03fe07f8d08897b343407fc0ff19e112d667a80ff81fe3372259c0ff19c10e1665e8384870732ec1c1438189660e02185ccb7070103fe07f830a896703fc65c437b992e0dea258cc9506f50de6648837886ef12c41bb42df991a0dda07fc2df01fd12c664782df85be31c2099c2df18e90266099809886df0dbc04c42df98c20b7e16f8c4889030b7c626402b805617621d7cfa3075d11f67d283ae868f2e241a342d797160d1a16ac2d50c91092e16b824a85ab0b5432542d785ae17e2223c47d0cad1036223840c88fb1204330444788fa111a240c481096911f623e84b089033c8c331447d9e4216fa213c4270ccd0e9e1d3866887470e8c3514427896611f21d3c3a709010e8e1d18426896712cc77243a7874e3b8a1d1c3a31dc112ce2e584bc874f0e9c26143a3874612ca2e5cec10cd50e9e75f866c87473af42e542b79c0e0ada1c5c6790ca10e26346866e870f1a3c338437f8d561a9a15ec6ad05790dd635283759b9e1aa21b6cda70d5d0b6e16d865286d70e9c34b436987461a621b3c38b0d790d861c486c28697174c1a5cd3b070d0c2e65a837e81ff322c1ba40d981fe036216fc2df06d903fe07f830a85bf0d2c1b540ff81fe0b7a1a5c3690697300c1a5c36706972f1c1b0434786960d1e1a38b9e87633e841d8c3b10e4b3e74392cf9b0e4b3e64392c3af0e4b3e94392cb671f451c8e1ca8ae08db3122436c46198c161862204c6bb08110ef64e483bc871f0e3c5704425800e10922bec9930af915d62ba8ad6883f0a3c20f439b87362b822d3c43315ad0df6147837c867b0b0c19e40db81aa036a04dc09501350cbe2d7832e8667169c199403d807a2b2a390c84d15ad131e26380428927124c57040cb8006032a02bc26100ad098e1318ad28b07160c573471f90962b5a38dc84f15ad1c564238ad68d3709ec34d4327864e2b72389caad15cd1a2e3458ace807f00fc565403b80762b2a0e6c1cd15a11c463ec8ad28e1f1f7c56946878d0e2b3a386c8c715bd1c2e002892e8e13230456f4707853e25f20aac27b02a916162c28ae68b17162c573433f878e0cfa382c8c515bd0d16003896c84f30f1c1a240b784f202da380c72715a1106620c8ae08dfb1c8c56846fb8e522b42378c72115a11bae3928ad08d131a2456746858d0a2b3a2e4c5c91595043e0878acc828b05145674147828e2b3a207c40f15c11b96147837c882f105c570403980722b2a30dc2790c351b7e4488adc8dbb) (ReplayFast.packedGroup 6 0x1b0a07fc789074d01ce1b8807380e603fa240c371090301cc25a437780e60dde1b884b285b70dc416dc07306ed008e01182da805701cc015436f80e60dba1c2c073090104ce039813285bf0dc416f40d980e6036204cc0990709192603986488d471e2435144278f12109a223c5e9088d0c2e1b8830a8d4b17a4352440d8bd21032355c7890d550e8e3c483a2856f01cc15bc371056d0d86039836186e20d8243ac37119c521be1b88ce4805300a4680486b94261ee2404c8e9081d0fe640484cc80e30fe4038c07115a10f3e16183cf95ce0f3e40d83cf95a60f3a1f7c3ef15a5208e5698823944a0ee204fcadd013f215c4114027842e009e10f8027804e027e04f8ae890d30fe4434c0650df9219e470886791ca13321d9ca2d0765218e1e38863944a0e5a430c89f10c3225c57543ff95ce0ffe5128712827704ec1ff485d905a2176328846890b709ac5664853812a214e3058216909f0194566444d8936113622684d4909b0c04426c85915b91476739851d914a39c219dc5650677147412c4031807600c619d803180622ba239cc7390bbd194622986508d9f0604367c18904b1176642986ce86f714842b043298d260ca61d483118ff61762011c02900470dec011cd0700473414011c023062333b4188cb2f19dd0266039809981320c466448311990e0c4618883288ff73a1c3fdc7fb1d111e2676d878987423b722f4cf4f0bd312347a6402980520dc666c83718316336a039cbc500e701cc1b8cadd06e31e241b8cad106e317a45e14073978a01ce566807380e62f0a011ccff00450ca6324837085f30be4194c32915b91a0e04a86828d8f2b84363c39f0d8d212e2948564909338ac424c3011c59145628a8a54832306445734659944a1962423cae1108f0e8436348458d8e2b823f1c5ed0fc71f8c268445b88b620ce1ae84cc905f11a4268482d89a220b65a484d4905312ac387482794ba209e5bf8a5a904b1dd457042c185860b02411c5e30db920765158a56902f1e943de48158bda03ea3f6cad10fdb1fb438048098bda2026268880988a21f8a0e7c463039f12b40e7c1cf0f71201e35688079eb2201e3bb8f56900b3ab4402c3c91d551dde3bb83048ffb24ec3fec7fd15bd0d3e1a78ae890073914401cb451c850c1e7158307860e38b2400cc6f1003048463647ff942613ba32ecc6f0cbb197463647fd881e1ff61a98ae081eb311407ac0f5188d1fee73987fb969639c2194ce2b0653216c7164327864e0ca65a1832884a3184412847f793021fde4c5825c863b33bc18ec31d19d91fc63ce825c8a7b2b4429ec53d0fe30fc43f6cb710df51a0e34185368fc704ec12c47e18a6e1f8659381488fbf127c2c547dd95a21f7637d87dd8de21f764c583f08fb715dc56f47d9873e103a3ebc6c10faf1ad412e47cd944a1c3a3e4c6c915950e3e570838f86a60e3a3ddc97f0f5b28ac52e435588be0d523d5c76b15b9136626c87ab873a1eae32f8a568f530d5c56f46f7937a1bde4e8825c8cbf266456e42c185822b9a255c6f70cbd09e64168279895609e23d3ca6104b91bbe77f86ef9e021bbe1ed86ef87c6095232fc6ef04b9196657382ba8c5b0344316c62d0f710e3e570838f873a0e3e1c78659882e19661ed82548cab197c32ac65504ad167e2cf8ad6881718c4205464f8c9e196632c8aea85f338ac17cc2f91c591e8669087a183c2347a3cccb1f05e9167e11c859f8b3e0bd23cbc2f70f2f024c01c474993321d223cac79d0f2b1ad43df416f82e205be0b786128f272b3c3c9c58102890cb61968adc8a7f0b0c573453b8a7e14ee29d84d485e70bcc1da478f8b521e3e22f878f86ba0f323c4cbc30f1301c45e247839ae21e0e3088d728f03122c281c5a90a070d742f644fb9eb213ee1828f56894f39cc253ce71094f1dcc253c89b15d50cfe7ac833f89f63d5a0d2ccef034b0694676430f965a073217dc4e105f70bec21a4125836215ca060c0a501830304092c125061f0cfc187c4a7061f0c3c28144a795ce129e12c84a7894e1dde146850e8eeb26643bac7490829046e637811b823631b23b9ce730ee7229c738407f80fe15ca3b8cae70ee32b1c3b8ca250ee315043b8c9fd14b91dbe51286128edb0fc437e45a78b4e2b4a395c0950e551dae4c1876b931a09723b4c78d15a11d9e16e83348ecb28543b2c98d0ecb21541a2475b88921d6e22882588ea726dc12e474f9dfe1d3e1f68f008e9b3d643a6c50f1ead171604a85c5812e171604785c4841b2954106c20d14b517162e2874d90ae2b7a3a5c9310e972754545474986ba2b721f6c94907d91d1e22c8747889e09623a2cf590e8b279c7ab43d393120f4a1c8cae1072309541c8c3910e8b0f8c2aa474395c21d0e2aa8743968e09d20cfc593033f16bc0cfc19f15cd1d061ae840e8ca30bfc21a419f9026067a088cae1022301ec088c1110ca1067e55e8334832f065c0cfc19f04b11cfe4c1873f9456296239ec2fd04a90fb64a2825687cf0f9c1f6c3ed15d11cee739873b914239c2361ce550d873944361c6bd0d851ce644e82568e6f25fc398ca2114b91cbe1ae872f88be1332361ce690d873994361ce7f0d8739ec361c6970d871a54361ceb50d873acc361c6c30e5f1aac397cf170d490b7640d82dc8e571d7c10b4729903e0b720f1c6d103c71c140f1c1c303c7)) (q (ReplayFast.packedGroup 6 0x200e34a88039cb6200e73d8803900624167258e668daf2b4436bc0f30dad240e3d08d2892033954480ce69120339ac480ce5b1203200c72748ff9b2e194a444c6ab11130e8c444cf17111123f642b81e291f711dc47dc48304b123e675688f987923aaa32cc8f90cb309b432cc26b0cb316bc32cc1650cb323ec32cc3a10cb30e7432ccadd0cb3196447ec5af11fb122c21e465994b2196632c88fd8f9623f611c88fd8fda23f642082f491f70f2447dc16511f716bc207486d90da1c1a47cc3c911f3118447cc99509e923de38088f783061f0247ac78d10a11a8630286a088172b3c205c0d5081523ce0388acc80df264c037c99500df2b74037c06f15a123c672588f18d2a23c67338e7a91df1484477c2a50ac923b63c3885091d71c04475c7cb14b9188623f86218a4a1582303cabb0c410ad615a86078576181e3038ad291d310842ec44ff80e213fe03284ff909e13fe56584ff8d9213fa07bcae101ef0e4c07b48e795c2239e1d088e78202239e0ad8acc80a7014c14c48e593a61d9246fc5a90ee9237608888dd82ca0ed246dc48d11b7271c2b047ad930a1eb22f7c23b0bdf1dfc2f748d995c223661ae88d9873a23662d4840e91af122c41648d592761582469ca5d11a71f4c38042f382220bce11d82f28b9f2b9c2e7c5290b9f2b4c2e7c2dd0b9f28942e7c5410b9f208c2e7ca5d0b9f27a41e8454f86a6103a07bcae101ef164c07bc3df0aa903962d485ce81c7038c072c0e501ed152e512854b957a296a255c0650957152c32f43cf8956153a173c2e7079f08ec1e7c3cf066914fe173853f847614fe1da853f8e3614fe5bd853e909f18cc427c84f15950ba608882e985d21c6a468c11111a30ba438f488595c222162ce888490d71afc43548cf95c2233e1d088cf959a233e0ad840e919b056c465cae1119709d4465c40f11970e642cc48c98efe0cd229ac0970a691306260840e8bff0e7c56645f98bfe17e2255c009095520a64148ad2918f12342ae486f9cba21be4018e5a90cb0e7c56647cd8db62b4a370c865159504460888acc8bb714842ed4647849e177a115cad30457191c30941ab8456107207bc25501ef038c07bc0f70edd068e0d581a383461f32353c8c115b91a8624a8ade81cb03943b7465f80ca197e033865f8af2197e32f8ad08af301942bcc0710de1103649986e085ab103416a4167881a1a9a014c0291a3105760148d1681330264437411182ba044656781118d4204460b38ad680f301e408840c18af2030213ec27d159d22be4578ace8c8b1e1c322403f807e2b2a213c42715ad15de1598576868b1b041a244f9943213e2187c30f15a11cae0c5872a918b184414d48c38ac2230e061855491831184460c995065d1d4e4e18752912f398444bce63112f225c72e48bf9f0222fe50988bf9f221c9a45ec39f117b0e8420348bb95ae22ee3c688bb957e1c8245ccad711731e3445ccac70e4122de4e388b591c20ff2459c1d914b91b7656b86dd957a15d20eac6df03ab075436e48b1959622c631988b18bc613fa22dc5b108b521564588ad6868b273c1a2c855068922c63c683b4915f18cc456c6050d091b562d886d4846f0be411bc23715bd22ae3a48ae091532b5c454c80d0e3d229e4cc8a54914b0f1c452c529114b2a64161cae705870b0c1dd48a390361c7a450c0930439134e26984cc8c8b08ec322c64509a72d84269489b8742226e1cf8a548f9303543e4c0d10f931f243dc4147828e2b3a286c3c70a1b143452d48999452095a24bc461092f0e9c52a448581be121622a848488f3125c23cc4790881225e72d8897900614ca44ace7d112b0eb444ac88b1009224e12285de91230f94574480590f2201640288919d661a923e6c7cd15a5223e230888f874e295a446c3ad111b1a94446ceb311171a54445c3ab11171fec73b4147828e222e5928536882f2b8420bc41711172d6420743e3966a1d8a1edc3e307b51dbe3b78ad287b70f6c445c3ed1117000c12a450b8a520a6a213cac70a150f2e24783ca87fb2b7c1fec85707f904b6570812d86ba04b61ce840e825704b4095c12b072d0d96570836586ca103a07fc6bd01ff39fc07fc69701ff3ad407fce7b01ff1a5407fceb301ff109c07fce7701ff1a4c07fceb101ff03fc445c44711173c5c445cf1911173c3c445c3eb0745222678a8875881a3d6a00dcacb00370d1c00dc01b05ad0e0e1c188748ff337343fc47359a421cd639a8d1e8d4b3ad4352c4270d4b1aac352405b84ca016e3ca8ad2807f016c01fc00f007d2216442888991122b8230bc61715c122261eb8274910b2b84442c42d081d0c1e36483078c661ee217cc30705f30be456546a59e2e1a92440ccef110312ac676487d8f3a1efa3d1c7a30f7d1b8632786e1928a1b8644f870a8db71b6c370c6e110fb0b4c1f8487b855a18d243ccf6310f311d4356434593220d1650d834490e33914438c8711c8504960928cec8b8b023c2e2cacb0b8b1afc2e248778b32052a3c4c4d10f1315c42b046d787e21baa2f8c81b15a5133e23f85f0890b133c242c4cd090b121423446c38a6a1b0e10d86c381020fe22f4c4210d1104ee042813a8913122436b4513959a144e1ce851380ce043a27cc46109f3144c52a44b591d2103a259c4f90acd0e9e3bf83a788ba2b421adc35b081d0dc62f483718f12) (ReplayFast.packedGroup 6 0xea49fc8610bbd0ec67c983b08ba30b142e8c9110ba339442e8493d922624f61b3893d8f42130a045c581011524e650c8826925f023c2a1492d9cd6174246cc15b11b1239612e88e5878a21f200bc6cb11c90046565801185ae00461a380118022005e00b8ae88ba30af42e8ce670ba308dc13fce810ba1021e56e80879202021e7b1808788ea021e35680879ca2021e1b8808784fe021a2e8c0010ba118fe5bd871a811718fc045c08b052d021e39d8256810b0214043c0870535150e11a854292572aa416149298d26243a43cca6b0e9521c643c85fa8cf319e447843cb86ae0f2a3a1cadd0e87396c3a1c16b0e8509fe56e827f9cb609fe438827e8e8739943a1489187d22242493c4b70b0916fe2df8912924b244472548f98cf223e616288f991e223e2109c2130dbd1e8e01582b8845f1ad43d14113894208ba03cc11300f1248e0c8892389da0962490c66b123f0b1448845898b6a16262c4891f827a1d6a48ec1ef0bbd245e7218917804a33b248ac3bf122b245448bc1850b9924561df891584b2245623d821a91f324441b84897897a225e2df88979226225e6c988978c96225e1c388978cf2225e478889786e2225e4888897858a1e0e1bf878386da1e0e3d086af89860d2a1c1c7e90f7d08de11b889680db01b41c140ff91f203fa039c78300e701b4039c23700e512063c1848180da12021bbc06d06ed0b6e03682da81b301b406c42b980da0ae2005c237001514ce11b85328d4723e435142bd846e0af215bc783056f01b415b4669846e19a21b0c06d06c31e0c1b0434b8f060d2a011c0230d5f1e0c35744b18f0612c601184b092271e0c6bd4911846e38d2487c8f91d6100a60148d308133026467e490d805234ca485c7831afd24263c18d8291e308dc71b48c7846e38ea460c8f91d65225647c8eb4911b026467d485b94321efa17ec2fd0b012126622802a8f2f39543cbc68f06e1187630e8ad0820b158c082c1050ac11d9e26d856481070204041c08305351d963b38ad68d4b284c141437191f20dc672a83719ca20dc673583719cfe0dc634b837180020dc6352837186e21d96759876590de23c221cc5910871188e3118ad0824b049467747439c961d0e73085d191f2174239ec9c9118d1b5e1e4840e865317d419445d19cfa2232193c11505310c661ef85d082bb0c9c56e40238052008e3d0802280530264014c02902bb33ec0aec31902bb2b4c0aec15d0daf0694682431981320c66014831999f60c660ae82f98bca341a11bc23705f32b7417cc2f906330c6456f40239a62008a369ca150f7119665608659941e1b4a1acc59308710d361a6835986b22ba22b6c18b0adb22842b6c0930adb2ccc1e14099813201b6659806d822232c2034c06d00d301a42b6c73d0071151e35d840485c30b8457043198632151e4248aca85c308e417043338f2e2b2a170c14105c32b74170c2e106670bbc199cabd06672b1c199cae7066720b4199c35d066715c4199c14b06670e7456642e185c20cce17a8333963e2b32170c14105c32b74170c85b05c32b44170c8c105c30b84199c52106672b9c199cabb06670ccc2a3c35d0a8f101c2a3c3a1081d0dce0a0837395ba0dce2a3837386e615b6560856d847215b6416856d956e15b6573856d8ae215b63a1856d963e2b321b9c14106e72b741b9c3730adb15b432cc6590daf09b4566465994aa19664ca865995a219661358acc8adb05042b6cadd0adb0dcc2b6c56d0cb3295432cc4610cb30cbc570456d84da2b3229ec1c304ad13f656784fd81a215b20a0c141159909fe732827f9c9609fe740827f9cc209fe0008894828308e40a0c26b02832b440a0cb1f0283241c0a0c9990283050413fc52104ff2b9c13fc40704ff0e8413fc6cd04ff09fc56f42838f3e1ef20a0c907028309ac0a0cad1028309940a0cad302832c7c0a0cacf028326640a0c52102832b9c0a0ca250283101c0a0ca5d02830e840a0cabd02830bd40a0c28302831b340a0c409028305140a0c14109fb2b7c27ec0d509fb034427ec09509fb2b2c27ec5e309f909fe135827f95a209fe277827f959609fe02d827f920e09fe4cc827f84ca09fe569827f963e09fe290827f95ce09fe512827f8c4e09fe203827f94ba09fe48c827f874209fe48d827f957609fe570827f84fe14f6366853d8d7614f6305853d8a7a196625686598f7e19663b286599266196632c86d78bbe1b5e36886d7913a1b5e44186d684ff122c13fc27f0b69173e50c85cf9426159213fc48b04ff173c13fcacd04ff2c7c13fc26504ff10f413fcad304ff118413fc48b04ff241c13fc90904ff2b9c13fca2504ff297413fcabd04ff0bd413fc27f0ac1242629085608b9f122c2e7c4d50b9f241c2e7cacd0b9f15842e7cb1f0b9f14a42e7c5210b9f09fc2e7c2f50b9f2b9c2e7cabd0b9f09ac2e7c2650b9f2b442e7cad30b9f173c484c54112132894484c2dd12132854484c9e9121314bc484c3b904b9241e1368acc90f321e439347a992761ea63d4840e909729ec425422d848a08b611685d6920b22742ef46c381261b0e24786c386ae1b0a458c3c911630d5c458cadf1163182c2dd48059596201635f88b08a7b26fc29ec75d0a7b274c29e480391f2200e48088039cfe200e34b88038d32200e728880388ea200e7b188038d5a200e402880386e2)))) (q (q (q (ReplayFast.packedGroup 6 0xc36047830d95960c3642b830d84a60c36368830d87920f320bcc03102f315140bcca1302f3209c0bcc179061b2b44186c8a7061b103c186c1d9061b0f24186c845061b2b7c186c277061b14dc186c93b061b2a2c186c551061b0c3443ec63510fb1ee41e9c67f07a72474231430d878e0c3656b830d84760c36173830d896e0c36485833484ef023c13bc60911f905e60188179942605e6413817982f209de1e9827795be09de5098277870209de29b8277812a09de0478277959609de1b2827790ae09de3688253926e094e49882538432094e569825384ce2b3210cca2d04331e7c12b4179846a084a018ca130063209c018c03102f30e840bcc90f02f3229c0bccad102f3084c0bccadf02f326ec43e4031891a00c65708031942600c64138031918200c656880318aaa00c62078031959a00c61e48031814200c61ae803186ae00c656f803182f200c61b1803184ee00c61298031861a00c601882198c6a08663dc82198f7e08660c982198a6e08660a482198436086640282198cee086603d82198066086638f82198f8e08665698219903a08660e880ba832702540c9c08f03272b2c0c9c5e3032500c65688031933200c611d8031846200c62db8031876a00c629b8031829200c627780318cee00c603d803189ce00c60188218861b0434186c0b5061916de11d85b795a216de04785b783e216de56585b7862a16da460ca131183209c460c8c1125f2b7c497c9bb10fb21f456648c1891a230650988c191de230604b88c189e6230611a821682f32b440bcc99902f309c40bcc48d02f3284c0bcc82702f305e4460c63511832074460c7bf118323cc4b7487d891a21f6509887d84ce21f6497887d95a621f6565887d945621f6314887d90fa257a0bcc23b02f308d40bccad102f309c40bcc99902f320740bcc8f302f31bf40bcc17911810ff649d83fd8aa20ff649783fd90ce0ff61fe8aca91fb025447ec08f11fb171447ec8fd15950f4e2a883d3925e0f4e1e98aca842714d4109c4f311dd064e42b81938326084e4c1821283272b2c0c9c9bb0327064c4af496f8dd6248e0c188c0832718a40c9c1930b91243e1d0890f914e243611a8ad092172a641cb43d386ca0f4a382c8590e09242655c80bc8c47188c568418d8b920636112818d831a257a311c9970c45240656e890195be240642b89018bc6240604f890183aa078a3b9cadd0ee724043b9c0010ee7396c3b9ce510ee70dc43b9ce650ee71dcc484ce810e8511ee074847a8bb324dc2ec4477957a2552220c4690883110423bc47704511f8e563853884bf1a3412f406180c22b4238acad10e2b0d7438ac7490e2b0f2438ac09f0fc50ebe38a83ae8bf717ec1d746a98d520eba478c1a7104d044e118811383a2044a23dc47b0781065e3a38061832e0182463c35d15b91f8e1ab8ade87a72b7c1e9c93b07f907e650783d283db07e40f6c1ed0fc5230610a895e88fb229c56e43af875e11f62d6847c912b34b41b5487199ee026205dc05915d1022e0c8808b8176022a2c1c9670b07092c2c1c29d0c990af612a82bd89ee160a11bc2bd046d1db63c683b48e2b21c457343a995a20ea63fb876c862324a4188c31107511a8e16486a385ca1c522e6c3bf0b99172e2a2829a888f1a8c22343a98752243a1b5c90d06d500a601485ca911b24342e54099813234522e9c0991a250b7e4468d1281b3036416f42b985720b7a1d6c3ad11290eae1d588c085a30b4446342cf859e23c21b5c36b1211172e2e9890886d30da4485440d8b96242a034c0691595054e0a9840c91d3165c49142e18b5a0b820d9c1b311d125964b78ad691df2594567431986322b82466c8cd15c1102e317840a9193232456b45958b2a23ba072c2b301c9139e0c584e6884728642114651890e194246cc8d915c1234616488d08aef15dc567460d8b5a18362d8860d8b3a18324b8c529082525be406833492d3364c4b4cd0f12d125b677f896d87b63c02489ce691227240472e436786ce244a4b2c0970a6d06ae57381ab944a06ae0d583fe92c30f6c080488b8e9a222e12e888b92c21ab234bc69711291a3634688c684ff398413f432991160ca6194896492d70f2419247fb9036214234cc94909850e1662f838483b7076c38840018d32000600087fb8ff639fa05ec0bd15ad25a669485be92cf0af44b3c23712cf399c4b3ce7d0d2739dc349c88b0d271a4c4b2c8c112cb243c44449638b522b82488c0bd15ad0b1672a82c5858a2446347891090932074424c8d315a50de650987b884bf1acc44b406d8c9201b61bc806d80da097e67b825f85be097e676825f8572097e12f884892c314741b8495f9376257e4e7825c8e630974398c3d10e61249616289248ca3063c328482b80e2207213cc27910552076566881d9636043a3d1c37900d90c9e4c1881c80ef01dc193430b8f460c2a4aecd2912bb16fc6c9495b84d60ed23f8c7f10f7d25662d48ae092af2b5c4abc81b0e3d2556512882692a72b9c4a9c5b912a71c4c4a9ca6312a728cc12b48fd95be23f631888fc92a318443df494f95ae119a323c6470ec525361ba894d8d5e0db24a5c65d00551a5634a88c092930ae418546e38fda1b8e56886e38dc625261348ad2928f09bc566494584d22b32496c00f0085157e2af892d96c61582488c911125b3944496403b816a) (ReplayFast.packedGroup 6 0x1f0c156ca8b055b25fc156c1c3055b18c4156c89914b9094e06a87b883fb2b140fec78703fb27240fec2b303fb284c0fec3b503fb0cd40fec2c903fb094c0fec30d03fb07f457342538cee094e15682538c221f0a0fec25303fb1e1c0fec33503fb0b240fec33703fb051c0fec1fd070314841c0c8c50f7d0c36566830d958a0c36509830d95c20c363c3830d85660c3619a830d85920c364ac830d84a60c3619b830d93920c361da830d92a20c36156830d828e0c36047830d95960c360a2830d82320c3608a830d92220c36569830d885a0c36207830d84ce0c3606988c6855b19ec156c67d055b0f8c156c50b1515094e06a87b88427084c129c5b115c1084e3c38213958a084e109825385de0cda109c2ad04272b44109c6bb0427094c109ca1304271e1c109cac504272b34109c7c904270c34109c81d042709b4109cad304270cd4109c7bf04271f14109c7ed0427084c56e430d855a0c36566830d95a20c3635d830d80e21892156c26f1599094e2ff8ae084272b843a0417987060cd209bc267026f09ac2d340fd95c203f609b840e81a72b44069c6bf01a7178c31140cd959a033601880cd819a034e06a80d381a2034e56580d390d6034e1378ad0819b2b34066c12d019b00c4066c0fd019b0334069c0d302f32b340bccadd02f32b840bcc1790427284c109cac50427233c109c3a104272024109c91904270d5c109cadf0427084c129cad104a709dc129c51709c5084e1378acc82f3284c0bccac502f30ef40bcc9c702f30f4c0bcc18b02f32b7c0bccad102f31ee40bcc8ef02f31e340bcc67702f309b41da40fd932a03f64a38ad0819b2b34066c12d019b2b34066c031019b033407ec78d01fb09bc56840cd8062033606980cd95ba033607e80cd9426033656280cd959a03360bc80cd95a2033657080cd873e033640480cd819a084e56f8213813e084e5658213811e084e28b84e2819b284c066c097019b14d4066c18b019b03343dc4179806205e61378acc81fb284c07ec3bd01fb271c07ecadf01fb03f40bcc78d02f32b440bcc4f30aed03f604b80fd942603f60c580fd8f7203f656680cc81a72b34069c03101a7132c069cae10fb1033656280cd8a6e033633b80cd84da0ed2018c031019b2b5c066c2ad019b08e41864031856600c601880cd81aa033650980cd959a03363dc80cd81a2033656580cd8d7e033656880cd846a033607e80cd8f7a03360be80cd8316033656180cd8a6a033656f80cd825a033656e80cd904e033606680d3863e034e20f80d38ed6034e069817984a62a2a069ca6701a70864069c26715a5033601880cd81aa033650980cd959a03363dc80cd81a2033656580cd8d7e033656880cd825a033656e80cd95c2033606980cd819a05e647381798b3205e6573817988ee05e61338ad281fb0acc07ec03101fb035407eca1301fb2b3407ec7b901fb034407ecacb01fb1afc07ecad101fb08d407ec7bd01fb05f407ec18b01fb034c07ec0cd01fb2b0c07ec53501fb2b7c07ec95f01fb083407ec3a101fb03f40bcc12d15b903f641380fd95c203f62aa80fd944203f2018c03102f32b5c0bcc2ad02f308e40bc40318062084e566812c83cf099c568419391a60cd2018cac3006300c40c9ca1303272b740c9c19303cf079c109cad10427229c109c9190427233c109c3c90427211c109cadf042709dc109c2b309c5079e15981e78326079e56181e79426079e56e81e7904e079e01881e7846a079e10981e795be079e1fe81e79276079e129838083270acc0c9c48d0327284c0c9cac303272b740c9c8270327189c0c9cad10327229c0c9c99903270e840c9c84703272b7c0c9cb8103270d940c9c5b7032718d40c9c7b903271efc0c9c61f0327064c0f3c3fb03cf14dc0f3c7e103cf19dc0f3c67f03cf248c0f3c70103cf1bac0f3c77b03cf1e2c0f3c5e103cf23cc0f3c88303cf20740f3c70d03cf2b4c0f3c86103cf079c34dc7c70d371f3c34d45b795a216de4cc85b7891a16de56685b7958616de50985b7847616de11c85b78b6e1f6e1da87db866a1f6e29b87db900a1f6e33b87db8f721f6e3de87db8d6a1f6e3e387db92be1f6e569863b842a18ee434881c8c4f2b0c313cadd1181138e29b84e392760ff654583fd89160ff62948568861b2b5c186c2f505c505e656b830c806305e4018cae1006300c41fecadd07fb2b341fec39d07fb0d7420743d3938e0f4e1de83d389e61f6a0bccac302f32adc0bccad702f32b9c0bcc2ad02f3167c15d4031856600c6018817982f20f4e11c830d85ea0b8a0ecc79b0f7905e60188179942605e6413817982f2076618681d995a2076645381d9959a07661d081d983b20f4e31d83d3908a0f4e56f83d384ee0f4e29b83d392760f4e54583d389c60f4e1e984e6861b00c4186c26b159905e65098179904e05e61e38179806205e6246817982f20c36568830d914e0c364cc830d95c20c36566830d87420c36467830d8c760c361ae830d86ae0c3656f830d84720c3643d830d8f7e0c360c9830d8a6e0c3610b830d900a0c3608b830d830a0c36313830d82820c36172819082f300c40bcc26b159900c65098031904e00c6018817982f20c361d0830d8aa60c36487830d89f20c36453830d95a20c36109830d95be0c361fe830d95be0c36509830d87020c3629b830d812a)) (q (ReplayFast.packedGroup 6 0x106c068c8c501a30974068c0fd0d4502ee56680bb84de02ee56680bb813e02ee03c80bb95c202ee2d480bb82b602ee36380bb95be02ee15980bb8c3202ee50980bb8f9202ee4ea80bb873e02ee20780bb879202ee46c80bb95ba02ee56880bb8efe02ee1a280bb8fda02ee37180bb8ec602ee27180bb82fe02ee2ea80bb849e097204fcacd013f027c05dc26f15a1027e03c809f813e02ee26f80bb81aa02ee50980bb8c3e02ee26d80bb89ba02ee04b80bb891602ee15980bb95c202ee2d480bb959a02ee0ad80bb8d8e02ee56f80bb873e02ee2aa80bb91b202ee56e80bb868a02ee19b80bb818a02ee4a280bb95a602ee28880bb8f2a02ee26a80bb8b0202ee08a80bb81ee02ee57380bb8eee02ee40d8118813f284c04fc48b013f0acc04fcae1013f2b3404fc15b013f16a404fc39f013f103c04fc3c9013f1b1c04fcadf013f236404fcadd013f01e404fc569013f02ec04fc461013f117404fc589013f2b4404fcacb013f027c068c7b901a32014068c5e301a3215c068c0d501a314dc068c6eb01a31b7c068c095031902ee56680bb84de02ee15980bb812e02ee24580bb95c202ee2d480bb8ad202ee56680bb82b602ee1cf80bb8aaa02ee26a80bb8ae202ee57380bb8a5202ee50980bb881e02ee1e480bb8d8e02ee56f80bb91b202ee56e80bb80f202ee56880bb868a02ee3dc80bb81aa02ee20580bb866e02ee4cc80bb8176034656580d1900a034642b80d18e2a034631c80d18bc6034629b80d183aa034652380d187da034637580d1812a034613b80d18b8e03462e480d1937617ca05dc5b50515027e56f809f95ba027e230809f8b12027e565809f90ae027e04f80bb8bc602ee0ea80bb84ee02ee10d80bb842e02ee09e80bb81021d6a03cc30d00f32b3403cc079017709bc568407995c201e60ad80798b5201e61cf8079881e01e61a8807986c601e62458079856601e620480798d7e01e631a8079862a01e65658079847601e6118807983e201e60688079921201e60a4807995a601e603c80bb806602ee05d881c861b2b34186c30d070309bc568430d95c20c36573830d82b60c361cf830d82020c361f4830d8b520c36207830d86a20c361b1830d89260c3607b830d8a620c36363830d95be0c3646c830d95ba0c36245830d85660c360c5830d8d7e0c3631a830d862a0c3619b830d95960c36118830d83e20c36019830d861a2ba2104ca1304130c7c104c20d0413082412e435b8c960d6e280835b9b4a0d6e1a5835b8bca1a621a4c3a106930e7c18f433782920cde0a28337811e2012186c059061b043c186c01900850bf61378ad0855b0f8c462416f82de1292153c8590e19094e3d982538e061c3a0cfc77b033d084e3ce82138d721f020fec21703fb121c2e641f9830a07e60c78258833f203c19a41478d6a23da09cc5210ad1033677f80cd87ce3c0204bc0cd012f2b8404bc097027304e40a3c031028f056c56641398b522b8208cc11902730a3c09cc39102731c4c09cc5b9027328c43d3411987da254a066c097019b0a9c066cae1019b2b34066c15b019b16c40664097812e046635d811995a2046608c813984d62b3208cc2130233284c08ccac502332b8408cc78702330edc08cc09702331b2408ccacb02331aec08ccad10233062c08cc2b302330ed408cc3350233046409cc139028f14dc0a3c149028f19dc0a3cacd028f17dc0a3c4ab028f2b4c0a3c039028f1ef40a3c911028f1f1c0a3cae7028f209c0a3c0f7028f0bf456e41398d9204e60478aca8233284c08cc7c91599025e0fe80979426025e15980979392025e3c38097958a025e570809782be025e08c80978272025e04b81478a6e051e0a3819f91da067e0cf81f98ec607e633f81f98d0607e63e181f98fd22a2a0cfc7e5033f1fbc0cfc7c3033f1a0454541478cf6051e33b81478cfa051e3b181478f86051e3fa8a8a812f1e1c04bc9c9012f084c04bca13012f07f404bcae1012f046404bc19f012f2b1404bc15f012f025404bc097028f023c0a3c763028f2b7c0a3cacb028f1ccc0a3c72d028f07e40a3c42f028f09740a3c3a1028f25fc0a3c35b028f29740a3c20f141904e6509813981aa1ee208ccac502332b8408cc1fd0233057c08cc2b302331e1c08cc25302330ab408cc147023304e408cc14902330464186c115061b2b34186c2e3061b2b84186ca13061b2724186c42d061b0d24186c357061b2b7c186c60b061b104c186c3e3061b14a4186c8c50f7d04e60fe813985c604e65098139856604e64e481398f0e04e65628139812a04e604b813982720c361f1830d95be0c364b88296828f2b840a3c253028f0ab40a3c1fd028f284c0a3c15f028f0acc0a3c9c9028f051c186c145061b0254186c097061b023c186c119061b0454186cacb061b2b34186cae1061b10b4186c26b061b0d24186c35b061b2b44186c61f061b2654186c35d12010ab62d781fc84a7284c129c0d50f7107f63c381fd939207f650981fd958a07f61da81fd866a07f60fe825384a60ab633d82ad8cee0ab63b182ad8fca1f0a129cac504a7084c129ca1304a71e1c129c33704a707f4129c9c904a70cd4129c253055b0acc156c537055b23bc156c095055b023c156cadf055b1d8c156cacb055b21e4156c6c5055b07e4156c72d055b1f94156c7ef055b106c156c42f055b) (ReplayFast.packedGroup 6 0x17c408bc26f022f1da419a40e58eaa039644983c480ef253c03bc48b00ef2b3403bc8d900ef2b7403bcae100ef16a403bc30100ef2b9c03bc2b300ef10f403bc07701cb039408bc26f12a9039657080e58b52039615980e5959a039621e80e580ee03961338ad281171dfc045c2fd011711dc045c26715a501de566807791b201de56e807780ee022e180808b95ce022e570808b95a2022e35d808b8efe022e4cc808b8de2022e215808b80e2022e569808b959a022e0ad808b8f92022e186881c80ef0c0403bcae700ef0acc03bc03100ef2b8403bc0770117022c072c11701cb1e3c072c5a901cb03940a4c48b029308d40a4cadd029310f40a4c529029325540a4c541029306340a4c45d029318840a4c4d50293127413b41178916045e04581178602045e573811780ee045e15981178062045e4888117822e05264ac8560822f2b9c08bcacd022f14a408bc541022f27f408bc26f022f181c08bc9590879022e180808b95ce022e03b808b9036022e512808b8566022e018808b95c2022e566808b82b6022e568808b8b52022e46c808b81ca022e245808b887a022e56e808b8a52022e186808b92aa022e4cc808b883a022e080807f87ea01fe52f807f92360f6a03bc48b00ef2b3403bcad300ef099c03bcae100ef16a403bcae100ef2b3403bc15b00ef0c2c03bc07700ff04b456e4077806201de5708077856601de3108077943201de566807795a201de045807782b601de1868077881e01de3a48077879201de2b0807795a601de180807795ce01de03b807f91b201fe366807f95be01fe19b807f851601fe144807f862a01fe3df807f8c3e01fe40e807f80e201fe378807f8dd601fe11d807f8ef601fe11f807f8bde01fe0c1807f8b6a01fe04a807f822e01fe03f81498686052656581498f5e052642b8149895205262e481498dbe05260a68149844a1be20a2c65f103901de2ba8077852201de0a28077829201de33b8076861b0e84186c39f061b0e7423e430b89160c2e159830b80620c2e570830b8b5215720c9cad103271aec0c9c77f03250c06018830195c20c06159830189160d62155c80d11e909de36783c0849f28643dc42218c7e0ed210dc5290bb507c650c81d883ab28f430941c983ba08820c6c5a5031b136c2ae417f8616130a08ccae102330d4c1cd41159a5204564a48d1081fb0b2407ec2bb0e3503463e38a5c807b177c01ec03d0e1102ee0c587b8812f23143df406380c602da045c0d50c5901e60c7891480ef023c03bc6090b8900f61808adc806301e4018ca1300632b0c018cacd00632364018cadd0063209c018c097006308ec018c2e7006300f4018c03100ef01dc045c8a701172b44045c24101170cd4045c7c70f7d01de11d807795c201de2d48077919e01de25b807790c601de11c8764806301e4018cac30063025c018ca1300632b34018c8d900632b74018cae1006316a4018c15b006300c403bc7c900ef2b4c03bc077011708d45684077847601de4538077933201de1d08077903a01de03880778392187201ec079007b2b0c01ec097007b0b9c01ec23b007b284c01ecacd007b236401ecadd007b209c01ec3c7007b2b8401ec5a9007b056c01ec031007b062c01ec6bb007b1b2401ec239007b2b4401ecacb007b019401ec2ab007b02ec01ecad3007b255401ec965007b1d9401ecae7007b0e5c01ec4b7007b12bc01ec40f007b233401ec569007b0e6401ec08b007b01dc01ec10d007902ee1338ad0812f0acc04bcacd012f236404bcadd012f2b8404bc5a9012f01e404bc15b012f00c404bc09701772b7c05dc0170177034405dca1301771f2405dcac30177209c05dc7bf01771ee405dc0bb01fb2b4c07ec95501fb1e7407eca2d01fb28ac07ecae701fb097407ec0f701fb027c07ec21901fb118c07ec28f0f2502ee05d80fd95a203f61338acc81772b3405dcae1017716a405dc0790177056c05dc0310177025c05dcadf01770acc05dc9d50177284c05dc7c90177236405dcadd01772b0c05dc8a701770e8405dc8cf0177246405dc365017709dc05dc53701770cc405dc93b017722c405dc463017707bc545409795c2025e566809782b6025e04b80bb8b5202ee24480bb81762112068cacd01a301e4068ca1301a3025c068cae101a316a4068c15b01a300c4068c7c901a32b0c068c8d901a32b74068c82701a3062c068c6bb01a31b24068cad101a32b2c068c06501a3034407ecad301fb255407eca2d01fb28ac07ecae701fb0f1407ec2ab01fb148407ec11501fb2b7c07ec09f01fb03f408cc46309f903f650980fd8f7a03f635280fc822b2b8408ac5a9022b122408ac6d9022b211c27c40fd942603f604f80fd87f603f62ec821881a30c3c068c81d017711841a4409f94ce1d2a03ccac300f30acc03ccae100f32b3403cc15b00f316a403cc39f00f3103c03cc09f00f312fc03cc23b00f3236403ccadd00f301e405dc235017708e405dc7ed01770cd405dc0bb01a3216c068c7c501a3251456940bb8ad202ee3b280bb84d22b4a04fcacd013f09bc04fcacd013f027c05dc0bb01a301e4068c85b01a31514068cae101a316a4068c15b01a31b1c068cadf01a32754068c2b301a31864068c39f01a32364068cadd01a32b44068c77f01a30d14068c7ed01a31b8c068c76301a30f8c068c17f01a3))) (q (q (ReplayFast.packedGroup 6 0x10e20a4c77f02932b440a4c83d029309bc19340e389061d9a045ca230117246452b406581c601963ab8065829201961d3806588c2019641f80658306019656780658d3a0196570806589fa01965738065907a01964188065822201963bf806595a201963bc80658f0a01963648065811601963d980659596019650c8065942e0196032816f92c605be0b781ab95a606ae3b781ab944a06ae52b81ab8e1e06ae0a781ab874206ae0d181ab835607a61e281e9842207a60f4822b8e2608ae1fd822b8c7a08ae0b4822b81ae25820d5cadf03572b840d5cae7035704440d5c2d3035706ac115c6d704570404115c61504570f6c115c859095105be3bf816f8bee2b42071c14901c70e9c071c4fd01c72b9c071c77f01c72b44071c0e302df11dc0b7c5f715a5038e3bf80e395a2038e0a480e395ce038e41e80e381c605be1d0816f911e05be512816f8bee2b4a071c83101c720fc071c18301c72b3c071c96301c70524071c3a701c71a74071c4fd01c72b9c071c83d01c70444071c77f01c72b44071c77901c71e14071c1a301c72b7c071c60b01c713fc071c0e302df28940b7c5f715a5038e56f80e3942e038e50c80e388c2038e56780e395ce038e08880e394ae038e48c80e38bee038e56980e382de038e25680e38842038e00280e383d6038e34380e381aa038e31980e38f6a038e08780e39596038e071822b829e08ae254822b90c208ae1b282a683d707ac115c1f70839068e4b186cc82931dfc0a4cad1029305240d1c5f715a50526570814992c6052627e81498292068e57381a3907a068e1cf81a38742068e23b81a3944a068e0b081a39432068e24581a38ace068e2ae8b3e829320fc0a4c18302932b3c0a4c69d02932b840a4c4fd02932b9c0a4c831029304440a4c77f02932b440a4c78702931de40a4c785029308ec0a4c50b029314440a4c963029312240a4cadf0293182c0a4c4ff029305240d1c0d5034718dc0d1c675034720740d1c10f03472b4c0d1c477034728940d1ca1903471edc0d1c7b50347053c0d1c22b034712b40d1c8610347177c0d1c48d034711140d1cb3f0ab905263bf814995a2052627e8149907e05260c18149959e05263c381498476052657081498912052656f814989fe05263058149802e05262858149906205264b1814995ce052641e81498bee0526569814988ee05265128149943205260a481a38316068e3ab81a38f66068e0e681a38e1e068e0d1822d905208b61e7822d833a08b647d822d845a14c643385318e0a10d20a4cad302932b9c0a4c4770293285c0a4ca2502931e1c0a4c23b029312240a4cadf0293005c0a4c8310293258c0a4c83d029304440a4c7c1029305bc0a4c79d029314c40a4cae70293120c0a4c4d50293143c0a4c713029114c62458531855214c626a85318b9e14c63bb821a8a23142c288c4fd0a232b9c288c77f0a232b44288ca130a2311dc288c5f715a5142e3bf850b84de2b420b7c16f15a513f63c384fd8efe13f656884fd95ba13f63c78ae089f32b7c27cc9bf0c8d030e061855489d71a84275414f8e1e053e0a7876e89d70254275c603042d0dde566837798be0dde07a8376860731bc181c65518d900e6181803981ae00e2271c36f09c71e8c271ccf709c7343c271cd290f41137e1c384df8c96137e3d0895c84ff394c13fce4b04ff39a413f44af85be12be1b784af8f4612be67b84af9a1e12be69784af86d612be6cd84af8cc212be1b484af9b2e12be32984af871212be34684af8b7e12be6c984af8c9612be1c384af877a23e2254c0d70dc90876599821c894b399c252ce65094b21bc725449d92ce1c92243c1110aa911f615483c088bb024c2a4444b87d6112e4b68ae6886f157421bcb3f0acd10be36487c082ff19240bfc7a302ff174c0bfcd2d02ff10340bfccf702ff343c0bfcd2902ff16fc0bfcd9902ff194c0bfc65702ff368c0bfcd9502ff0d2c0bfc0f502fd107e516841f9232296220dc41908372c8413a410b95c2042e1ab810b8f12042e21b810b8216106220ac453077d102e269840b88a6102e22583c082e305c4205c1750d0d1026321871087db124c12a41e183c216d21d1cdcd07471e844a6431d95c20c761ab888485ab0dd416ac37f0ba1083e570820f885a21da0b3c3a302cf3c540b3c167041f0b54107cf63041f1d1443a41a98352083e107827882bb2b3c0aec64f063904be55e87fa821b2b44086cadd021b17ac086c1df021b075c086c747021b0734086c325021b0574086c10d025f04bc1f642d985b22b3a1feca5507fb22ac20a43ed877e172a16cc2d90bd10f4e245845a85231e3414843bd8cd60ef63c183bd9b9a0ef64a58948876f2b3c1dbc93b11590ea656f83a9927622da1cdcadf073724ec342438383ee1a221a1c03106872b3c1a1c93b06872b7c1a1cae1068716c41a1c35706850e060b1838182ae2ba218ec5f90d1106c644081b1863a06c656981b1834a2b420cec19d036306c4568434395c20d0e088834390ca103a19bc59709d50c563c583158bce0c5647183158c02186a185c3510617127c268430187d21552159ce5512250a4e1f582939e22200a148cac507690a2656882898d6a0a2636083a884bf0a6412fcb33052508fe45a8ade844b0994112c54715a5060e03b8ad6829b19a412f414987da155208bc269022f) (ReplayFast.packedGroup 6 0xf5e50c83d6887314a437f4433914e10ce1d086cc88631654573441f95c2107e1ce854e8837066420dc25908372b4c20dc2dd02550fbe245855c857b033c15ecae7057b11b415ec0d705790f6e067828887af0e8428a43cd95ae0f3600b842a8647285419141c584ba071631486d2838311640e0c44f038307040e2c1c5078105ce309817382e60f361fd8a56833b33b40cec19d19dd080e10183cd840e06c21cace5109490c9e4488554832714e40c9c3270327285412e415383262b5a0a8c15102a50a261448ae0822f2afc08b41ed83da2b5a08dc1b502350a0e1338acc8367138c257416d8f6606ca047c08f0505054e0b681528513164c1ca41fd85121f720d4caa3035101e603c81fc822f09b408b43c591d22b9a1d5c8a315ad07a60f48ad6874f0e7c26c403980722b2a1c1c39f15990326064847a83db005c2324081810207b20b4c16915990bf62d682fc862b1a7c18a42e985920ba2089c2cb02250d9620d8ae08443088456b435b9432212a19dc3a10a19046e0db811a862310cc56b42f98ba60be617c887086030a941ac417d8f7205f60be87bc845f08bc398411b82360c061818ace829b0e240a642d9936a0b6217ec51905fb0e8452a42d99382097208ac653022b195c08acda5022b364c08ac5e5022b04542df42c58bea0b1673e82c586220b161d682c587562222092cdcd024b1e84092c029024b366c092c649024b1e8c092c5d3024b34b4092c40d024b365c092c663024b19bc092c68d024b317c092cacd024b12c4092c671024b19a4092cad3024b3694092c0f5024b0494162c653058b00ac162c66d058b0adc162c949058b19e4162c66b058b0e8c16242b785720ade4b4835a854f0474153c4cf054f0f04153c0f90ad1037649f8ade813b037404e41c981120722148c29115ad0a36570828d82ae0c02141c0950507024c141c2d915bd015656980559b4a015607a805586da015616d86ae80a701540294275889a0cea116c6bb05f908a6566822984d608a2115c553086108a600b8229876a119a108cadf0423182c108c62f04231cfc108c41f04232394108c46304231084108c9bf1209005e00b846680ef0ac403b4017959a005e3bf801795a2005e00b8211959e0846135818283ab0dd40eac2b703ab19746e64017959a005e3bf801795a2005e137801680cb2864032ca130acd005e0328017959a005e00b81d58efe075656881d584ce075613581d595a6075603b81d58e3e07560ea8211842208a650c822994b608a63e382298eb21efa0eaca1303ab05840eaca2d03ab1f1c0eac7bd03ab1efc0eac46303ab1d540eac75703ab24d40ea4211959a08463bf821195a20846135821184ce08465698211802e0846451821195ce0522032c06504230844114c35d15c1084600b8211959a08463bf821195a20846135821184ce0846569821183d208463c3821180ca084657382118b22084622f83cc80cb119c032cadd00cb1dfc032cad100cb2b34032c26f00cb099c032cad300cb09ac032c06504232864108c01704231c7c108c82704231f1c108c7590f7d01965708065802e01960f4806595ce01962d4806580ca084656182118a42084624582118552159204fc919013f0fec04fc4630505019600b806583d201960c18065959e019648c80658e3e0196032809f8eb2073a032c2dd00cb2b84032c5a900cb2b9c032cb7f00cb122c032c065013f0aa42b24065837e01962d48065959e019600b80659426019604f8065926a0196195806580ca084651582118f8e084614682118dee08463df82118eaa07520f4cabd12ad07561c18a8a8357286452c41a388f2068e242822880cb1dfc032cad100cb1e1c032c23b00cb019422040e595c203961eb827480cb1dfc032c1ab15a1005e56680178efe005e56880178bee005e3bf80178222005e41f80178306005e567801781ca005e108801795a2005e41880178742005e0d1801795be005e0f4801789fe005e48c801780ca005e24980178d3a005e5708017907a005e3bc80178f0a005e56980178456005e3ae8017802e075633a81d59266075621081d581ee07560e781d5800607563cf81d58d92075612a81d58f7a075656581d581ae075651e81d587de05a200bcacf002f182c00bc1d5002f005c458421184de2b420eac91903ab2b3c0eac3fb03ab118c0eac17103ab1a1c0eac7bd03ab05cc0ea401795a6005e00b8211959e08463058211913a08464308211842208b6102822d8f3a08b6376822d91ca08b651e870e84570394115c11104570e84115c06504572b84115c59d081d08465698211913a08460fa821190c2084612e82118d0e084651582118de6084641382118f6a1c3a0f4c78703d32b840f4c77f03d32b440f4c78f15b9027e509809f86ba027e1ab809f95ba027e56f809f904e027e1fd809f802e027e515809f813e2392072c77f01cb2b44072c5f701c906ae22a81ab89061912072c77f01cb2b84072c78701cb2b44072c0e503571e3c56e414985521902072cad301cb20fc072c18301cb2b3c072c78701cb2b84072c83d01cb08ec072c1ab01cb284c072c49701cb1224072c14901cb2b7c072c60b01cb005c072c93b01cb2754072c5df01cb2a2c072c24501cb03943f841ab80ca06aa0d9cadf03671e7c0d9c7b1036706cc0f4c4210e7106ae245816f8552)) (q (ReplayFast.packedGroup 6 0xee4115c43904571354115c595045714b410d41ff891607fe50c81ff84ca07fe56981ff944a10c20fdc84303f72b840fdc49b03f708940fdcacd03f702740fdc48b03f707ec0ffc26515a507ee57081fb944a07ee573830081b7147c56f405b85ca016e132805b8282016e02d80db95a6036e43180db944a036e51580db95ce036e3a980db8946283204dc99501350276413809d8d4e297204dc74909e901462d1805189161352026c26f159900ce1cf822a8043060c010cacb004318cc010c1d900430aa4010cae100431ef4010c61100430c1c010c4f300430e74010cae700431484010c59300430934010c25f00432314010c747004300cc010c1d100430734010c12b00430efc010c4cf00430bec010c21700430a34010c52100430084026c04d00a30a24028c0510137014c087402195c200862c980218a42008604d8021821e00860298021804202761a78288813700c404dcae10137014404dc4970137036c04dc09d013507160c181c58c6607160ff81c583f6071205bc08d016f0d7c05b4509957a14260a48ae689ff148427fc5930ac906660cc8ae689fb2b8427ec5a90d99136650c84d9892a10da1a6cae1069b07741a6c1d1069b0d3426cc89106c912c62d284b18b2612c623b8ae6895700c46434183959e00c60c18031959a00c613580318062060a158c3a312cd00c62d5803195a200c201ec5df0079057e56b815f802e0cd20acc61104c5020e00b84aa80ef03ac03bc083078100c60188077856201de03b8ad680ff1b043694031891600c65668031806201fe03f8ad2824b0494403407f84ca060a018c03100ff158403fc52100ff2b9c03fc15900ff2af403fcacd00ff14a403fc43d00ff0b7403fca2500ff107403fcae100ff060c03fc8d900ff057c03fc30d00ff0bb403fcadd00ff040403fc77500ff01fc23b415995ae0566258815982b22b32258cad7096312c426cc265159912c601884b18aba12c621e84b18ac212c629084b195ce12c656984b1944a12c656b84b18a5212c611c84b18a2e12c617084b185ea12c652e84b1864612c616084b18bba12c62d984af9046143a23dc47b077d12861368acc893709b456643f383be16d201ec5bb007b00f44b542a3877e01d20ccc199077500c601882a385462b5a178c90306d10bae1ab81a2855b1034156c369055b34e4156c7351a5108965098225895e08960188225959e0896570822585e208962d08225907e08961768225959a089608882259586089615d822585d60896132822584d60896569822595a20896186822589de08963d6822587e608965658225878e089611282ad86e60ab61dd82ad872e0ab61f282ad87d20ab623682ad89360ab625082ad8c1e0ab603c82ad83920ab604682ad95d20ab602c82ad821e0ab624582ad81c20ab600c82ad87820ab62cc82ad86121312112c05b044b0aec112c225055b0cc4156c6bb055b1bdc156c673055b1efc156c521055912be08884af959a12be57084af85e212be2d084af958612be13284af84d612be56984af95a212be51284af861a0fce41383f387e62b72178ca1305e312c4178cae705e32b34178c26505e32b4c178c2f1095d12c650984b195ce12c656684b195c212c61ce84b195ba12c623b84b184ca2b4a257c111095f11dc257cadd07e512b61838aca894b087410b449786a61c8a241c7fd09072d1c391447b95ce11ee276847b8b361166573845981d61166063845985761166290819085ab00a416ac64905ab1e8c16ac02b05ab0ae416ac09905ab34b416ac40d05ab367416ac2db05ab344416acd2905ab16fc16acd9905ab198c16ac66f05ab1a3416ac4b105ab19c416ac66905ab130c16ac34b05ab365416ac65705ab19b416ac67905ab395416ac68f05ab0acc16ac2b705ab0b541b6c2db06db130c1b6c34b06db0db422cc48108b317946d2444f95761cda0eac13303ab25240eac4c303ab0d2c0eac36d03a90a8e2d582a3959a0a8e11c82a380620a8e0ac82a385c60a8e15182f482b722cc52a413d802e04f611d813d88ba04f659988a08247048c09eca19086d048e088812385e6048e4688123959a048e227812388b2048e42a81238206048e0c58123876a048e00b81238f7e048e308812388f6048e1e3812384c6048e570812382b6048e567812389de048e5658123831e048e15481238b6a048e2b081238aba048e09e81238276048e29d8123824607e223dca5d08f7237c57044598316116638f845992ae1166573845988b211ee565847b8c1e11ee2c8847b8b6611ee23c847b829211ee16e847b943211ee4318a5c88f3284c23cc32b08f31f1c3df445988b2119601884658ffe2b3a22ccae702dd113e0c5844f8e3e113e137844f84d2113e568844f95a6113e42a844f901a113e4ab844f95ce113e22c844f9596113e232844f8292113e16e844f8552113e26d844f8106113a232cad108cb00c4232cacf08cb18cc232c4e508cb0edc232c7c508cb2b7c232cae108cb2b44232c45b08cb2b74232c6d508cb178c232c4610dd511660c28459831e113e573844f8b2e113e19b844f8a12113e3ad844f8a56064220dc685083709f420dc13f0f79066603a8598810b0664042cad3010b0b24042c2dd010b206c042c0850835111650c87bc88832b5c220c35708830bcc220c417088315f4220c89b1599) (ReplayFast.packedGroup 6 0x1521bbc4ab06ed130e32a818282e300c40b843a98752060a18ac31503050ede01883b6847f08fc0c141b3830606ce25581b2877b060c1dec4ab077905fe255817e895f12ac27143038606060a256c4ab12910ae625582b8894712ac3d1406d895601b224dc805030512062fc818288f7213c0c1446b8ffe060a231c031115d05460a8818288b3214c0c144398cba060a039c4ab00e510c6255848085b712ac16d436189560d8213ec03104f9104e2098182884313cc0c1441d89de060a1dcc4ef03050e962728182873700c4291437388c6060a1b3c03108d50d7e2fe818286b700c4345434f8842060a197c0310d0d0c1e49981828603182c0c142fb926a060a177c93b03050b963028182858318dc0c142ab8ce6060a153c675030509b634f818284a71a740c1422b8c5e060a112c63303050876332818283ff196c0c141fb806215ba0f5c0310d11073e01886848397060c0e5c187039718cc56541af830606be11181af843e06be04984ac82bb0fac570414f8b7e053e1b3814f9a72053e39a84c2828300c40a0c7bd02831ee40a0c27d02831d7c08f413f806204fe0c1813f812a04fe049839a823f025408fc18b023f0874395411d95c204762d4812c81372b3404dc05b013709ac568405b8136016e2d5805b8916016e157805b8282016e1ad805b827e016e08f805b95ce016e08e805b9082016e02d814f88c2053e24d814f829e057652b815d944a0576569815d84ca2b320a7c183029f00c40a7c2ef029f2b9c0a7c841029f1e2c0a7c77b029f20fc0a7c5ab029f0e840a7c62b029f28f40a7cacd029f175c0a7c41d029f09940a7c1af029f2b4c0a7c253029f073c0a7c1eb029f250c0a7c68b029f1b340a7c7b5029f2b7c0a7c14f02b9050608f814195ce050608e81419082050602d814188c2050624d814194ba05065668141944a0e9208fcacd023f060c08fc48b023f047408fc017023f0bb408fc2af023f050408fca19023f13bc08fcacb023f16d408fc05b023f03e408fc841023f16ac08fc461023f099408fcad3023f126c08fca5d023f289408fc11f077d0506245814180b605062308141893605060a081cb863e16520a0c49b028304740a0c5ab0283122c0a0c05b028311840a0c2af028305040e5ca3d039716540e5c3730ad10506420814186561652097c031025f1a14097c72b0f71047608e812f813604be097814190a205065618508825f16ac097c11d025f2b34097c26d025f0894097c2af025f122c2ae411d9432047602d811d88c20476097811d959a0476421811d82820476569811d823a072e35d81cb8f7e072e13681cb839623aa08ec183023b050408ecad3023b04bc08ec843023b2b3408eca19023b13bc08ecacb023b016c08ec0f9023b16ac08ec48b023b118408ec2af023b0bb408ec5b5023b0b9408ec26d023b297408ec3c7023b289408ec3bf023b2b9c08ec11d03f714841cb414184ca2b32097c09b025f2144097c48b025f0abc21d411f823e116204dc83b013503260b28acc8137026c064c05b01931184064c0c9025f126c097c479025f2b4c097c265159903262d580c98136032616080c98916032602d80c988c2032615780c9819204be569812f85ba04be406812f903604be2b2812f943204be07c812f8f7e04be3e3812f918a04be23d8a5c81930994566409d91aa060a04dc2af0137016c04dc4610137122c04dc2ed0137062c04dc6bb01372b3404dc21f01370b0404dc5ab0137099404dcad301370b7404dc0c90137075c04dc75b0137173c04dca5d0137218c153405b95c2016e24d805b80b6026e569809b84ca2b3202dc14100b707ec02dc05b01372b7404dc32f01371e3404dc8f501370aac04dc12f01372b9c04dc18301370b7404dc2c1013716bc04dc2af0137122c04dc35d0137173c04dc09d013713bc04dcacd0137069c04dcacb0137059404dc46d0137144c04dc0530511016e0a0805b8b5e016e0fd805b855e016e176805b8916016e02d809b85f6026e1328acc80b7026c02dc14100b7185c02dc09d00b716bc02dc1ff00b70abc02dc22b00b72b3402dc4f500b71b3402dc78d00b712d402dc05b15bd0bee50a82fb8b9e0bee16e82fb91ea0bee26a82fb84360bee29082fb895e2b9a115c18304570d5c115cadf04572014115c3c90457122c115c1410457026c115c2af04570bb4115ca5504571eb4115c09d045711dc115c7950457027c115cacd04572b9c115c933045708ac17dc83505f71f1c17dc7d305f71efc17dc26b05f71cac17dc7d705f71bf417dc883044d08ae0c1822b806208ae1ab822b95be08ae499822b891608ae2d7822b83f608ae157822b85da08ae47a822b89aa08ae307822b90a608ae344822b83ea08ae2ef822b92be0d620a0cac702830cbc0a0cadd0283122c0a0cac3028316bc0a0c2af02830504115cabd04572b9c115cac3045728640a44141828215820ffc2af03ff07fc115c5ad04572b1c115cac3045713d4115cae10457122c115c35d04572b74115c561045710f40a041ff95c207fe1d081ff813607fe24581ff83fe08ae24d8a5483ff16bc0ffc2af087907ee56681fb83f607fe1328ad283f7126c0fdc84303f72b840fdcacd03f720e40fdc22503f707ec0ffc1ff045716bc115c2af04572864115ca1504570bb4115c48b0457173c115c2650457))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8c003c03d000f1234003ca83000f2b34003ca89000f2a14003c04d000f001c074c4db01d3063c074c42501d3085c074cadd01d30254074c09301d32b7c074c9c701d326ec074c5a301d31144074c05101d3219c074c43501d32164074c70d01d303a4075cad301d71e54075c3f101d7257c075c0f301d714bc075c26f01d70c54075ca2b01d7297c075c70701d7027c075c87f01d706b4075c87301d707d4075c89f01d71bf4075c1eb01d71dec075c25315d503a61348acc809b2b84026c03d009b2a0c026cacd009b1694026ca85009b0a8c026c48d009b16d4026c09b009b0134074c3b501d30f14074cadf01d326ec074c9cf0231013601e804d959a0136151804d891a01362da804d809a03a625f8ade809b00f4026cacd009b2a14026c9bb009b273c08c403d854600f6116803d81d200f601e804d9432013626d804d96c601362ab804d8aa20136127804d844a0136566804d959601362da804d81d60136088804d84a60136136804d854e0136155804d809a045e570811795a2045e1cf8117881e045e1e48117822e05e622d81798d8605e656e817995be05e62dd8179868a05e60bc829f95160a7e41e829f8fda0a7e4a287cc82f32b340bcc24502330efc08cc29f0233097408cc795023309a4569411781d6045e01e811796c6045e07481179432045e5668117849e045e026811795a2045e15381178aa2045e2a281178aae045e26d8117845a045e04d81178546045e56281178f1a045e5458117866a045e0bc81178592045e03b8117822e0466283811995ce0466234839681d72b34075c09b01d70464075c29101d5046611681198546046601e81198aa204662ab811981d204661278119844a046656581198b6a0466566811989b6046604d811983ae04660ef81198eb6046619b811995ce046655c811992ae04661348ad2807b284c01ec0e9007b08b401ec09b007b0a8c01ec7bf007b1ee401ec225007b2b3401ecacb007b0f4c01ec111007b0aac01ec04d007b0a9c01ecae1007b2b4401ec39f007b0f8c01ecae7007b09a401ecad3007b1e7401ec3f9007b2b1401ec78d007b2a2c01ec335007b1f1401ec7ed007b1c0401ec6fb007b2b7401ec461007b1fdc01ec071007b046401ec24500790fe62d283f985520fe636183f989160fe656f83f98b6a0fe622d83f983ae0fe60ef83f995ba0fe63ad83f980a20fe643383f9866e0fe630783f98da20fe6426843487c70f4c1f1cae107c716941f1c0e907c71ee41f1c04d07c72b441f1c2a707c70aac1f1c26d07c7094c1f1c22507c72b2c1f1cacd07c71efc1f1c2a907c708b41f1c09b07c70a8c1f1cab907c72a2c1f1ca6107c7298c1f1c37307c709a41f1cad307c71e741f1c81b07c724441f1ca3307c722ec1f1c3c507c72b7c1f1c48b07c716d41f1c45b07c7075c1f1c1df07c72b741f1c75b07c703cc1f1c5df07c70d141f1c05107c71b6c1f1c25d07c7143c43643d3959a0f4e56183d381360f4e1e983e395ce0f8e4ab83e384d22b4a1e9c52107a70aa41e9c58f07a7122c2b443c585460f1624a83c588ba1b0a1adc71f06b71f9c1ad43438aae0d0e2a8821681d709bc56840e9959a03a611680e9854603a61a180e98aa203a607480eb8ada03ae56580eb8d7e03ae1378ad081d30a8c074c22d01d32b0c074cacd01d30aa4074c34301d32864074c4db01d32d8c074c55101d3062c074c3c101d303ac074cae101d30f8c074c0e9078b0a7c1e2c545078b026c1e2cadf078b104c1e2c3d3078b1e341e2c7d7078b0cd41e2ca61078b0b241e243e381d60f8e14f83e383160f8e10f83e387f20f8e22483e386ae0f8e19b83e395be0f8e57383e385de0f8e54583e394c20f8e3eb83e384de2b421e9c26f15a10d0e1a183d38a520f4e15483d38b460f4e245856886872b0c1a1cacd0687026c1a1c3d306872b9c1a1c3e306870d0c26ec95709bb09a456943e395860f8e5098a8a87a7122c1e9c52107a7163c1e9c2a90ad108b61e9822d845a2b321e9c01707a70f4c1f1cadd07c72b341f1c3e309bb2b7c26ec2ef09bb0c0426ec4f909bb09bc26ec01709bb2b3426ecad109bb1fb426ec34509bb0fc426ec26915a50f8e56183e3959a0f8e04d83e3802e0f8e25f83b487a70a8c1e9c3e307a72b141e9c3d315c10f8e15183e395c20f8e1e983e3802e0f8e04d83e3876a0f8e08883e382320f8e56f83e386020f8e1f184dd8ec6137619a84dd8592137650984dd8f7e137620984dd8fca137629484dd8552231225fc111097f13c427e42a395860a8e56682a385da0a8e11d82a3854612fe48884bf84d22b4a151cae105471694151c2f305472b34151c39f0547103c151c4bf054712dc151c2a905470bb4151c23b05470ed4151c48705470b9c151cae705471484151c4f3054715a4151c3970547136c151c4dd054713b4151c2a30b3108a611484f586622b42279cacd09e70bb4279c23b09e70c44279c26915a513be493814a89d72b9c275c19109d7141419b43e187c22ba2272c23b09cb0bb41da44ab959a12ae2ad84ab80b220720eacad703ab005c1da4125895604920c1c4ab030707540c144e389de060a241c7a903050b5625582d486db12ac1b6441b8906060a018c03108350ade25582b689ab13ac0c142118422060a08ac4ab022905b60b68182813f027c0c140558956) (ReplayFast.packedGroup 6 0x3c662280f181e2311a098c2ef02630de4098c1cf023d043604d810d80de0436215810d81a203260a48ae6807f032401fc235007f00fc56840c9821a032624780c9819204c62d6813186aa04c6568803f95c200fa086cac70193026c064c1310193123c064c10d01932b44064c235019303241aa410d807e2b82064c13101930134064cacd0193017c064c1d30193076c064c71f01930754064c1f70193255c064c8a901932b9c064cae101930aa4064c2c901932b34064c1db01931394064cad101930324086c495021b0d4c086c39d021b02f4086c423021b1114086c0d1021b0dec086c611021b15f408641f795a207de56681f784ce2b4a0edc111083d074e0e281d38222107a098c5a915c1032606a80c9844a03260e58332807f16a401fc03f0193107c566403f8b5200fe088803f891e00fe1ae803f83a600fe565803f85ee00fe049803f868200fe0ed803f85e600fe064803f90aa00fe2f6803f905a00fe419803f826200fe229803f807e09620edcabd03b72b9c09d41d38772074e50c81d3891e074e2358436807f07e401f41c78b2220b20e2cac70ed9070e0ad81c391be2b820c9c95f151504ee561813b891605ba095c14f09c5036e37380db8bc21bf2037c09b0e4100865638021804201be50c80bc80430894010c21300430714010c0db004325fc010c25d0043264c010cadd0043081c010cad100432b34010c283004301bc010c46100430734010cac7004304ec010c26d0043094c010c11100431ef4010c2a900431e7c010c4d500430084095c83102571df4095ca07025727f4095ca030257086c095c12b03272b9c0c9c77103270ffc0c9c54b032709140c9ca6f0327074c0c9c25703270a3c0c9c1c70327070c0c9c70d071d04ae3cf812b95c204ae2c9812b892e04ae56f812b8256064e1a781938836064e08281938766064e5168193879e076a095cadf02571e7c095c22502570cbc095c227025716ec095c85f025707d4095c2d30257095c095c21902571bd42044021844a0086154802183b200863de80218f7200861098021838a008612e8021801200865638021840e00865688021813600865708021959a008608880219222008619a80218eca00865738021859200862c980218512008624b8021849a008609580218042064e1e4819395be064e26781938b86064e04e81938ea61b4206dcac701b7089406dcacd01b704ec06dc09b01b7036c0c9c91103270cd40c9cae7032703440c9c1490327284c0c9c32b03271f1c3de40d194320346068844481b7089406dc21301b72b1c06dcacd01b704ec06dcae101b7044406dc83101b702f406dca1901b7111406dc3d701b71eec06dc60701b7297406dc15b01b70aa406dc7cf01b71f2c06dc79f01b72b9c06dc7d101b7135406dc69101b7164c06dc49301b703dc06dc8cb01b7095406dc3c901b70a3c06dc21901b7064c06dc34f01b70bec06d4193865e064e0fa819383ee064e0c9823f8a3e08fe16c8a8a83272b7c0c9c8db0b8105ce112817395be05ce1728173865e05ce11f8173896a05ce42b8173936e05ce3a981738e1a05ce0c98173945605ce0fa817387f605ce0b88172845b122c116c5a90ab9081e57082078b52081e20e82079432081e2358142827709bc09dc13b040f138c568414f9426053e50c8508828b12f40a740bd959a02f604d80bd835a02f60a280bd8f1a02f64ca80bd817a081e148820795ce081e088820795c2081e2c982078272081e1a484c082730aa409c4145809a05160d68145942605163dd8145959a05162458145828a081e103822d8a4208b61548568840f164c570414595a20516583814584ce05165098145884205165738145828a081e40d8207944a081e30382078476081e3b882078cb2081e230820794c2081a10bc4b115c1081e12e820787ee07320d6c48b0359081629082058b2612ca0d6cae1035b16a40c6c55d031b159c59f41798d9205e611287b8828b099c0a2cad3028b09ac215413b949a0132094c37302f9046656e811988be0c5a08bc79915ad03ce56680f3847603ce17980f395c203ce18680eb840e03ae10280eb959a03ae0be80eb8f2a03ae1dc80eb8fae03ae06a80eb95a603ae0a28aca81d31e3c57040e38556038e395824e80a30894565404d959a0136026805184d22b4a026c09b009b0134028c05101c72154071c5a301c7122c071c71f01c70b24071c1d501c71394071c00701c722a4071c95701c70b74071cae701c70aa4071c14901c7038c074c07709d50146566805184de2b42026c48b009b03ac026c04d00a32b34028cae100a30e7c028c5a500a30444028c09b00a3001c028c48700a3103c028c0e900a308ec028c01700a31e34028c45b00a312fc028c36300a32b74028cadf00a3126c028c2a900a30d64028c3f500a3230c028c18d00a3157c028c5b500a30efc028c52900a30774028c1d100a3075c028c44900a30144079c30501e704ec079c12901e716f4079c39101e70f9c079c0e101e70164079c00d00ad03ae56680eb84de2b42074c76501d30aa42af404d959a01361348ad2807b09a456640078136001e01e80079506001e5668007800e01364ea804d83aa013625f8ade800f0aa4003c03d000f2b34003ca85000f001c026cacb009b0ee4026c26f15a1001e5668007800e01361378ad0800f)) (q (ReplayFast.packedGroup 6 0x3fe00780ff95ba03fe08880e881fb08ec01040e995c203a656380e9959a03a64c980e9817a03a650c80e98c0e03a610b80e995ce03a62368554811f010c047c00f011f2b74047c993011f1f8c047c31f011f28640d64085958e0216007808595ba02164c9808587ae02f2040c26715990186566806184ce2b4a02fcacd00bf017c030c26715a5017e021805f801e017e56e8057958e015e4c980578136015e38f805781a202f2021cacd0087010c02bc90700af09bc02bc1c515a1010e566804384de010e5688043920e010e45c8043906e0132007cacd001f003c021c111023900760c18582801f026c007c2a9001f003c00ecae7003b2af400ec1e9003b088400ec4e5003b07dc00ec1c5003b0074021c5ef00872b8401fc48b007f16a401fc781007f1054419401d81360076007801d95ce007655e801d83d200760fb801d89160076566801d807e007656f801d803a010e1778043823a010e57080438b52048a00ec09b003b003c00ecae7003b2af400ec4e5003b07a400ec1f7003b071400ec48b003b075400ec2a9003b00fc00ecadf003b118c00ecacb003b16d400ec18f003b0efc00ec50315c1003e570800f803a003e565800e803b164c00ec043003b148400ec2a9003b026c00ec03f003b2b7c00ec04b003b011c00ec037003b00d400ec049003b089400ec3b7003b081400ec621003b119c00ec105003b286400ec4e7003b111400ec71f003b139400ec41d003b0b2400e400f95c2003e566800f873a003e02f800f801e015e02b806182560186144806181c2043a02bc35d15c1003e1ae800f8b26003e021800f8a42003e154800f807e003e56f800f8096003e023800f806e003e01a800f8092003e040800f801e015e1128057876e015e2338057840a015e08280578c42015e272805791a2015e50c8057888a015e20e801d849a00760cb8ad0801f010c007c593001f0204007cacd001f040c007c107001f0aa4007c09b001f017c007c04b001f011c007c037001f00d4007c049001f023c007cac7001f0714007c427001f1c7c007c4e5001f2b44007c01d001f1244007c47f001f0214007c061001f1d1c007c00f00af131402bc32100ad0076568801d80960076023801d806e007601a801d809200762da801d838200760ef801d839a0076030801d803a03a617f84c4812f026c04bcac7012f0ed404bc791012f1c7c04bc195012f139404bc04d012f2b7c04bca05012f122c04bca0b012f282404bc09d012f173c04bc459012f16ec04bc15b012f04bc04bc86106e5023e021808f8b26023e040808f8a42023e154808f8f1e023e245808f95a2023e2e7808f811e025e46b80979066025e205809788a6025e00b80978d76025e234809781fa025e12687be811f0bcc23340818a4202061548081813602060c58081830e02060c7808195a202060e280818102023e245808f8c1e023e2e7808f838e023e29f809680872b34021c09b008703a4021cad100871b74021c043011f2864047c41d011f0984047c037011f00d4047c047011f0124047c313011f00fc047cadf011f3a1c047c0f1011f362c047cd05011f0714047c517011f012c047c011011f3e04047c08f01ff3e4407fc3af01ff17ec07fc72701ff03fc233412b820e0f6a07fce0301ff10e407fc64901ff128c07fc5d301ff0e1407fc2b901ff343c07fcd2f01ff0dac07fc2ad01ff367407fc02301ff365c07fc66301ff0e2c07fc66901ff1b7407fcae701ff071407fc3b501ff075407fc71f01ff22a407fc19f01ff317c07fc78b01ff34e407fc81101ff369407fc2db01ff129c07fc65301ff051407fc38901ff137c07fcd9301ff1a3407fc67901ff192c07fce5301ff0acc07fc78301ff1a3c07fc91f01ff392c07fc39501ff03fc095ce6102573974095c29315c1023e50c808f883a023e565808f8136023e0e2808f8916023e36e808f95ce023e2c8808f9586023e0ea808f89ca023e46b808f8262023e307808f8582023e115808f8686023e047812b904a056a021c09b00872b34021c0e900872b44021c1c50087122c021c6dd00872b9c021c5910087017c021c12b00870354021c22500870b04021c22b00872b2c021c21b0087089c021c0070087284c021cac300871efc021c3b500871394021c18b00871c5c021c85d0087056c021c00f0087023c02142278136089e36e822795ce052210dc09b04372b3410dc0e904372b4410dc1c5043704ac10dc22504372b2c10dc6510437035410dc6dd04372b9c10dc05f0437052410dcacb0437164410dc09b043700fc10dcadf04370bbc10dcac304371c7c10dc4e504371f9c10dc8d7043707ac10dc60f043711a410dc095125904ae04d812b959a04ae074812b95a204ae36e812b95ce04ae0e2812b887204ae01f812b95be04ae1cd812b844e04ae3fc812b8fce04ae3f9812b8f3604ae38d812b8e3e04ae690812b95a604ae570812b802e04ae561812b8256086e134821b87d6086e69c821b9f22086e7c0821b84360eba113c09b044f1b74113cae7044f1ef4113ca13029103a604d80e984ce03a656980e9915203a656380e88437026c10dc1c50437380c10dcacd04371e3c10dcd050437012c10dc0470437012410dc0350437004410dcd8b043703c410dcf110437317c16a41d39432074e509814882bb05740e9c74f15cd) (ReplayFast.packedGroup 6 0x18656e806180c202165638085959a02163c680859326021618f808595c2021646e80858742021650980858656021603780859036021657380858592021616e8085842e021643180858972105a030cac700c31e34030c06f00c3206c030cae700c3122c030c2a900c32b841ac405f8086017e563805f959a017e007805f95ba017e4c9805f80be018656880618f1a0186037806185920186042806180c2025e06a8097812e03263f180c994ae032618f80c9943203263db80c9878e032606480d18fda034604d80d195a603460dc80d1838a034613180d182d2034657080d181a2034e57380d38116034e1b980d3800a090a068cae101a32864068cacd01a311cc068c42d048d032640d80c8812f10a404bc8dd15c1021602f8085959a0216007808595ba021602c808581a62b2a030c05f00c32b44030cac700c31e34030c061010b026c1da40618096018602380618092018601a806180be0186007806195ba01860698061802201866c5806195a201860218061958e01863c6806180de018616480619a0a0186566806181e201864c980619cb6018657080618102018656980619b4a0186030808582d202160198085873202161a48085874e021650b80859f2202161e3808588960216042809795ce025e3a2809781a2025e0dc809799da025e1318097811e025e04b857e81a32b44068c06f01a33414068ccef01a31fb4068c08f012f1aec69c4085801e021602f808595a202160218085958e0216566808595ba02164c9808581020216570808580c202160b48085869202161eb814881032b1c040c78d010301bc040c0d1017901860258061808e01860248061806a018602f8061801e018656e806181a60186008806180860186568806180fe0186566806181e2018672d806180c202060848081958e020656880818f1a02060378081859202060428081942e020650c80819326020604080979f22025e67680979b4a025e569809795c2025e06980979596025e566809781ae025e06780978dde025e088809780fe025e6c580979a0a025e04b80ff878e03fe52b80ff81d203fe57380ff8e8a03fe04780ff9a7203fe15480ff8d7603fe30e80ff91ee03fe44380ff8a3603fe50680ff8b521cf2074c4f707d9025e56380978f1a025e03780978592025e0428097942e025e50c80979326025e04080979f22025e6c580979b4a025e676809795c2025e377809780fe025e13180978c22025e3e080978d6a025e35d8097867e025e69c80978292023e41c808f9c06023e62f808f86de023e251808f8ba6023e099808f8572023e687808f9a5e023e1b5808f9b36023e330808f895e023e1b4808f9b2e023e329808f8712023e346808f89be023e33c808f8566023e2df808f9b26023e325808f877a023e48f808f872a023e740808f895a023e788808f9f02023e573808f8d52023e045808f9026023e393808f8606023e6e6808f8746023e3d0808f85aa023e11b808f80e6023e1628724810b1ef4042c55902b102061958081942602061e3808182b21ef2030c05f00c32b44030c04300c32b1c030c78d00c301bc030c83900c3380c030cd8b00c3317c030cacd00c303c4030c36f00c3128c030cd0500c3174c030c04b00c3011c030c04900c300d4030c00f00c32b74030c0d300c30044030c13300c30ae4030cd0f00c334bc030c36b00c3366c030c02300c33694030c66100c30e2c030c66900c32b4c030cae100c32b2c030c0d700c3033c030c6ef00c33c44030c11100c3264c030cf8100c3396c030c26100c30094030c1b900c3390c030ccef00c31fb4030c6b100c312bc030c4ad00c31ad4030c6bb00c30da4030c33f00c334e4030cd9700c316fc030c65300c3364c030c38900c3137c030c64b00c31a34030c67900c30ef4030c2b300c3393c030c91f00c33994030ce4b00c33a04030c27f00c33984030ce7d00c30eb4030c10900c30184040c32b0103284c040c081010b13f4042cae7010b2b7c042ca99082501866d2806195a6018657080618dde018608880619f220186040806189fa0182040cae10103110c1f640619d0e018656f80619072018670180619e220186136806184a6018657380618d5201864098061903e0186393806187460186253849c80bf2b3402fc06100bf099c02fcad300bf020402fc05f010b072c042cac7010b2b34042c225010b2b2c042c95b010b125409e4081958e020602f80818396020613080818136020657080818756020638f808195ce020640c808185ba02062c980818552025a030c05f00c30354030c04300c32b1c030cacd00c30174030c00f00c32b74030c99300c30444030c16900c310a4030cae100c30f5c030ca5700c3099c030cad300c30d24030ca2500c32b9c0a4405f80c2017e02f808195c202060888081808602065638081959a020602e8081801e020656e8081932602060408085810a023e0b4808f811e03a607f80e9892a03a605e80e981d2040e50c8103849e040e56581038c0e040e04f81038552040e0be81038f76040e314810395ce040e1ac810394ce040e16c810385f62a2a07fc08501ff010c07fcac701ff003c07fcadd01ff264c07fc11101ff2b7c07fc0ff02072b2c081c3a90207084c081c10d020720c4081c0bd02072864081c2170207027c081c30702e503fe04280ff8086))) (q (q (ReplayFast.packedGroup 6 0x522012c025010b0134042cacd010b0034042c0ef010b003c042cadd010b209c042c3c7010b02bc042c0ad010b2b84042c4e9071901861b780618946018667b8061895e018668780619a5e018626f806186d223fa02ec96700bb12b41d140399c8a00e618d8e42801b013400640199e2200667b180198d5200661d8801988ea006618e8019853a006656f80199d0e00661258019894e1a4a006c00d003300e400c4057944a015e5738057891605ba01cc00d0073003c01ccadd00732b8401cc5a90073209c01cca1902850086007802195ba008641380219432008624580218b52063200cca2500310076011801d897a00761b4801d9b2e0076331801d871600762df801d9b26007632b814c80332b9c00cc48b02dd003600c800d959a0036009800d801e003656e800d94260036413800d945a0036010800d95a2003602e800d803a003656f800d80ae003606a800d844a00361b9800d898e0036565800d800a00360068039812600e601c825480af284c02bc48b00af008402bcad100af08d402bc82700af11dc02bcae700af2b3402bc7bd00af076402bc7c700af01bc02bc52100af005c02bcae100af167402bc35700af134402bc36500af068c02bc48500af15ec02bc2a900ed0076007801d95ba0076009801d94260076245801d80420076568801d846a007623b801d95ce007600e80578b22015e1548057835e015e570805783ae0baa00ec00f003b2b7400ec013003b284c00ec48b003b008400ecad1003b08d400ec057003b2b3400ecd07003b209c00eca2d003b28ac00ec477003b17ec00ecae7003b362c00ec023003b3e0400ecc5f003b03c400ec36f003b128c00ec2f9003b396c00ec04b003b011c00ec035003b012400ece87003b017c00ec761003b082c00ec9bb003b257c00ecd39003b06c400ec629003b05f400ec17b003b223400eccf7003b12bc00ec011003b0b0400ec22b003b0dcc00ecd21003b366c00ecd0f003b16fc00ec303003b34b400ec17f003b10c400ec361003b0bc400ecd99003b364c00ec501003b198c00ec387003b0dfc00ec38b003b0e2400ec2d1003b0b3c00ec00b003b1acc00ec73b003b0acc00ece7f003b1a5c00ec15d003b11d400ecc5f003b2b3400ecf63003b026c00ece03003b099c00ecf11003b247c00ecda3003b021c00ece510039017e177805f80ae017e509805f904e017e516805f9516017e030805f8bbe017e0f7805f8252017a030c09500c30c04252405f9426017e0f7805f848a017e04f820880af284c02bc82700af28b402bca2b00af0de402bc7bf00af089402bc37300af1e7402bc7c700af2b2c02bc2fb00af01bc02bc01700af129402bc09500af024c02bcadf00af257c02bc91d151500865098021904e00865158021891600864cc8021840e008645380218f2a00865658021813e008617d802180be008623c80218042015e0378057846a015e00b8057894a015e049805780ae2b7a02fca1300bf266402fcae100bf183402fc8a700bf027c02fc2fb00bf081c02fcacb00bf209c02fca2b00bf122c02fc6bb00bf1f5c02fca6700bf2a2c02fc9bb00bf2b7c02fc43300bf0bcc2b640219426008604f8021837e00864138021945a008651580218f7e008623c80218f96008603780218dd6008611d8021802e00864418021910e00862528021812a0086049802183c600864af8ade8033004c00cc00f00332b7400cc18b00330064010cadf0043008402fca1300bf0de402fc2ef00bf209c02fc42100bf1efc02fc2c100bf28ac02fc21900bf2b4402fc79d00af0d1402bc95f00af097402bca67151500860098021855200867c080219f22008624580218042015e5738057875e015e2c8805780ae017e568805f846a017e210805f8302017e0c4805f943209d202bc09b00af380c02bc00f00af2b7402bc01300af006402bcadf00af062c02bcd8b00af2b3402bc0f100af317c02bc04b00af011c02bc03500af012402bc99900af081c02bc49b00af004402bc18700af341402bc04300af229c02bc09f00af104402bc61f00af054c02bcf1100af246c02bc11b00af373402bc15d00af34e402bc7a105a9010e50c81488043003c010cadd00430aa4010c47700432864010cae10459006600c802195a200862108021942600864b184d88033123c00cc18b0033266400cc20700332b2c00cc1850033063c00cc0190043284c010c479004311dc010c06f00432b84010cae7004308ec010c3570043183441740199332006604d8019803200865738021944a00861d5802194ae00860888021874213f200cc09b0033164400cc0190043209c010c43300431efc010c7c70043044438f401994320522009c00f00272b74009c04300272b34009c05f002703b4009c0190027004c010c0ef00430384010cad300430184010cad100430214010c4210043025c010c99300432b84010c60700432b9c010cac7004314e4010c09b0043085c010c0bd0043027c010c00500430954010c0b9004302d4010c4c500430894010c3a90043015c010c4410041025e4c98097958e025e29c8097817a025e04f8097800a025e12a80978172025e05a8097898a025e1128097821a025e07e8056810b2b1c042cacd010b017c042c0ed010b2b4c042ca19017901860218061959a018602f806181da01865698061801e) (ReplayFast.packedGroup 6 0x1ce48b807280872864021ca13008722fc021c1490d5100e67ac803988ea00e655180398d5200e645f882680032b84000c00f0003396c000c00d00032b4c000cacd00030994000ce030003362c000cc5f000303c4000c36f0003128c000c26700033414000c5d300030054000c1d5000334e4000c88d0003366c000c02300033694000c66100030e2c000c66900032b44000c6dd00033734000c66f00031a34000c6b300031e84000cd2d00031034000cd970003194c000c66d000319e4000c2b30003000401cc26900732b7401cc9990073022c01cc71f0073208401cc3b500731e2c01cc77b0073004c01ccf63007300e4021c91b00870c0c021c02b00870adc021c66b0087247c021c39500873944021ce810087010c042c6ad010b3d64042cf57010b2a8c042c499010b209c042c323010b0cac042c125010b2864042c491010b16a421b404398be010e566804381e2010e1b780438946010e6c580438056010e15b80438cd6010e48f8043801e010e0258043808e010e01a80438092010e16a80438e86010e0088043844a010e1d2804386be09f201ccae10073003401ccad300732b3401cc26700732b4401cc2690073003c01ccadd0073266401cc40700730c7c01cca1900730aa41164015801e0056006801595a60056566801584ce0056568801595c2005600a803995ba00e64cc8039869200e62d48039891600e61eb8436804b202c012c2a903c100565668015801a0056569801584ce00565688015840e0056565801580b2005600a802595c200960888025801e009656e8025933200961348025806e00960248025806a0096025802581ce00962558025821e0096002802581aa009624580258b52009627e80258186009656f80258aaa00960328025818a009652a80258f7200963de8025866200961fd80258c2200960ba80258f4a009612f802585ce009608f80258552009604e832e802b2b8400ac111002b2b3400ac0a7002b02bc00ac393002b0054012cae7004b1664080401595c200565668015872600560888015801a0056569801584ce0056007801595ba00565688015933200561348015806e00560248015806a0056025801581ce005600a80259426009623280258a9a0096565802580b20096087802581aa00961bc802582fa00963eb802594c20086570802189fa00862d4802195be00862418192802b02bc00acae1002b029c00ac6ef002b2b3400ac393002b00e400ac295002b3c4400ac26d002b094c00ac111002b317c00ac0f1002b0dbc00ac4a3002b003400acad3002b099c00acd05002b174c00ac00f002b2b7400acad1002b266400acd8b002b008c00ac265002b380c00ac269002b3e0400ac037002b012400ac035002b012c00ac0e7002b369400ac013002b3d8c00ace5b002b098400ac047002b3e4400ac207002b13f400acacb002b004400acadf002b3a1c00ac059002b04cc00ac10f002b0ae400ac0d5002b343c00ac07f002b34bc00ac36b002b366c00ac661002b0e2c00ac669002b1ac400ac015004320c4010c8130043207c010cdcd0043129c010c2f1004319bc010c6bd0043365c010c68d0043194c010ce53004319b4010ce69004319e4010ce7f0043393c010c69700433994010ce7b00431a54010c6ab00433c5c010c44700430064010c74d00431ab4010c72700431aa4010c14900432aa449c4019828e2b4200acacd002b099400ace03002b362c00acc5f002b0dbc00ac4a3002b099c00acd05002b174c00ac133002b0ae400acd0f002b34bc00ac36b002b366c00ac023002b198400ac38b002b19a400ac6b1002b2b4400ac07f002b3c4400ac26d002b094c00ac111002b266400ac269002b3e0400acf63002b01bc00ac8c9002b1dec00acd39002b129c00ac40d002b1af400acd97002b194c00ac389002b137c00ac68d002b19e400ace4f002b0acc00ace65002b39fc00ace7b002b1a5c00ac695002b1aac00acf17002b111c00ac0150033295400cc7b9003305f400cc91b00331c0c00cc74d00330c0c00cccef00331ab400cc2db003312bc00cc37700331c9c00cc5bf00330d2c00cc0190043364c010c50100433984010c783124900561b78015894600562e980158266005615c80159a1e0056697801586d600566cd80158046005633080158716005633480158d62005635e8015881a00566cb80158ca6005626f80158cf2005672780159cca005673d80158d2a00561c480158d1a005615980159cfe005634b80158d56005678880159e2e005622380159f02005650b80158606005616d8015897a00562df80159b26005632580158f06005648f80159c96005673080159cee005600c8015925200560b388be801b003c006cadd001b0134006c00d002b11dc00aca25002b284c00acae100410036573800d809a00360068015815e00560538015959a0056007801595ba005604d8015891600562c88015802a00961d0802595c200962cc802581ee0096243802591a2009638f802585ba009603288f0802b009400ac04d002b003c00acadd002b2b3400ac00d002b03bc00ac0af002b02b400acae1002b13a400ac043002b11bc00ac015010b0214043c8a7010f2954043cad1010f108422b408594320216509814880870134021c00f00872b74021c827008705840214025804a021650c80859426)) (q (ReplayFast.packedGroup 6 0x2b2c017c087005f2b34017c111005f08ec017cae1005f10ac017cae7005f0124017c009005f2864017c039005f08d4017c085005f13bc017c089005f0774017c3df005f11b4017c075005f0a5c017c043005f0954017c02f0077062c01d408795ae021e2728466810b2b5c042c231010b08f4042c23b010b2b84042c42b010b2b9c042c049010b0004042c891010b1614042c4ef010b127c1c040498012012650c80498092021656b8073891601ce154843a80d319b4034c38700d33734034c64b00d305146c9401d9a0a0076568801d9c060076378801d8dfa007630e801d842a007669c801d8fae007628e801c80932b34024c04915c1016656680598cbe2122027cacd009f019c027c55b10390026025800995ae002611d800995c20026027800995a600260348009958600265098009959a0026037800985e600261738009809200262458009846a0026118800989fa0026568800995be0026232800981e60026565800980e60026042800980b200261e38009865600261918009904e002623080098e9200261e8800995ba002626b80098296002600480878ca20302042cad7010b012c042c235010b2b44042c465010b2b2c042ca13010b2b0c042c0f3010b08ec042cae1010b2b34042c049010b0bcc042c4fd010b2b7c042c483010b0b9c042c039010b14a4042c11d010b2a2c042c021010b103c042cadd010b273c042c9bb010b2614042c4b7010b209c042c731010b0af431d405980d2016656b8059809e016611a805995a201665098059958601665708059959a0166024805985e6016600180598e92103a001cad70007012c001cad3000708d4001cad100071194001cacb0007284c001cac3000703cc001c23b00072b84001cacd00070124001c2e700070bcc001c32b0007000c02cc02100b3153402cc21500b32b9c02cc4ef00b321a402cc46d1039000e025800395ae000e56180039426000e0ad8003863e000e5698003846a000e56880038656000e23280039596000e11d8003876a000e129800395c2000e56680038092000e173800385e6000e03780038072000e45280039532000e5738003872e000e2368003896e000e40e800380b2000e107800380ce000e43480038006021656e80858342021610a808587f60216535827880e712ec039c99500e71564039c41300e70cac039c529121501a6154806989161572032cae100cb0d44032c3dd0295016605588ca80ab2af402ac81300dd013e11d804f8856013e573804f891604e2025cad70097012c027c04d009f145c284404b800e2b5a023cc6f008f31b409340438476010e3df80438c22010e3e28043918a010e12f80438df6010e3f680438402010e0348adc807308ec01ccad70073149c01ccae1007300e4021c22100870444021cacd0087010c023c335008f204c023c2a9008f011c025c48700970124025ca190097284c2594049861a2432023c2e7008f2b84023c005008f0004023c0c5008f0f54023c3d9008f0a64023c297008f1844023c091008f07cc023c1dd008f0194023cae9008f1ef4023c233008f013c023c373008f2b44023c40f008f288c1d3404395ae010e55e803995c200e656b80398a4e00e60588039815200e657380398b3200e601c80438a7e010e2c28043959a010e57080438162010e05480438b32010e25b836480732b8401cc0b1007302a401ccae70073166401ccad70073149c01cc1110073039401cc46700732b5c01cc2e7007312dc2c2403799de00de6768037833a15ca01acacd006b075401ac999006b2b7401ac111023900564cc801595ba005657080158916005646f8015959a005611c801595ae00562d48015825a005623382f2802704cc009c02b00272004008400f84ce3412006c0d5021d0006233800180020036573800d801a003e569800f959a003e132800f802a003e0ea800f8e3e003e272800f801e004e56e801384ce004e56880139332004e1348013806e004e0248013806a004e025801381ce004e0e98013904e004e245801394aa004e20e801382b6004e03580138282004e57080139596004e06a80138b3a004e02c80138852004e09c8013802600e61648039891600e601c804395ce010e2ce804389ca010e2a28043872e010e1618043867a010e30780438806010e269804381f211f201ccae702dd0006006800195a60006566800184ca000600a80018e3e0006007800195ba0006133800195a200064cc800184d2000657080019e22000600080399e0200e65528039904e00e61958039943200e6154822c80030034000cad300032b34000c26700032b44000c26500030054000c6dd00031e84000cdcd000309a4000c00f00032b74000c9990003022c000c1d5000334e4000c71f00033414000ce0300033e04000cd8b0003317c000c01300033d8c000ce5b0003012c000c047000300d4000c0490003000401cc0390087010c02ac82700ab107402acaa900ab004402ac6a900ab193402ac29d00ab092c02ac05500e72954039c91b060501566d2805581e201561b78055894601562e98055911a01566cd80558cc2015633780558d1a01566968055881a01566cb80558ca6015633680558cf2015615980558056015615b80558cd6015648f8055872a0156740805580aa01ce1ba8073846e01ce73e8073875a01ce19480738a66) (ReplayFast.packedGroup 6 0x12e132804b802e012e0258069843a01a61da846680970cc4032403595ae00d61328acc805f00d4017cacd005f00bc025c26b00972b44025cb3b00972b4c025c5470097284c025ca1900970a142b1402f959a00be01a802f95ae00be00b802f859200be174802f8e4200be570802f805e012e569804b84b6012e133804b95a2012e103804b8d76012e0258069959601a632f8069829e01a600687b8805f2b5c017c017005f00d4017c2c9005f1c84017cabd005f2b9c017cae1005f2b1c017cac3005f122c017c30b005f0004017c79b005f13fc017c069005f2864017cacb005f1014017c18b005f0a04017c2cd005f0b2c017c02f044500d601a806f822e2b3201ac017006b00d4037cac300df2af4037cac700df2b9c037cae100df026c037c48b00df01bc039c80d00e71e6c039cacd00e713fc039c71b00e7042c039ca1900e7145c039c1f100e7038c039c21d00e70a9c039c40500e7151c039c75100e71d84039c6b700e71b2c039cad100e7202c039c78f00e72b74039c5df00e707bc039c24500e7027c039c76b042101be569806f80de01ce35d807395a201ce1338acc80df2b4c037c01700df00d4037c09b00df2b84037c14f00df05e4037c7bf00df1ee4037cacb00df2b34037c0d500df020c037c26700df2c6c037cad100df012c037c16900df1c6c3f54035959a00d600b8035826e00d65688035813600d61da8035862200d60f68035806a01be088806f840e01be569806f95ce01be570806f8c3a01be565806f963601be025806f80e201be249806f82d201be2ad80f680d3089421740659426019650c8065828601962d48ae080b7005430e40599a1e34ba024c1e503f501160238045809201161718045808a0166509805985fa016602d8059847201661508059822e2b32025cacd0097011c025c04b00b31e6c02cc26515a5012e024804b9426012e35d87be8093011c024c2390093012c024c04700930abc024c5af00930e84024c38300930114024c05b0093012402cc2bb00b3148402cc2f500b3100402cc3bb00b3081402cc3c70355012e57380498916012602380498b5e01261c18049874201260228049880e0126157843c808f2b5c023c383008f0114023c3a1008f0c7c023c48b008f16a4023c0470093286421b4047808a011e1c180478742011e56b804794aa01ca022c999008b2b74022c39d1599010615480788073194c01cc6570073368c01ccd93007303d401cc4af0b7d00be046856a803b1a3c00ec6b3003b21bc729401384720022008c84d0dc1000e11a8002801308d4001cad70007119c001c23100072b44001c23d00072b5c001c00900072864001c04b000700e4001c049000700bc001cad3000708ec001c20700072b2c001c2f3000700ec001ca5d00073414001cacd000703d4001cc5f00070dbc001c4a30007174c001c3b5000709b4001c25300070b9c001c06f0007362c001c02300073c44001cae100073694001cf810007380c001c01300070104001c0450007011c001c01100070364001c2db0007343c001c4bd000734bc001c36900070dac001cd9d0007365c001c6610007194c001c38b00070e24001c069000719a4001c68d000719e4001ce5500071a3c001c003003b151400ec729003b3e4400ec40f003b13f400ec12d003b12dc00ec4cb003b2b7c00ece87003b396c00ecf57003b3d8c00ec01d00b3015402ccaa900b32a9402ccdcd00b31aa402ccf0100b324f402cc72700b3364c02cc6ad00b3192c02cc9210ee50076682801d959a007607a801d98be00761b7801d894600762e9801d9a5e00761b5801d897a00761b4801d9b3a0076573801d857a00761d7801d87d6007600e881c80072b5c001cad100070024001ca190007012c001c03900070124001c02f00072b4c001c20700072b2c001c2f3000700ec001ca5d00070f1c001c00300b3122c02cc56105510076038801c80272b5c009c049002708ec009c3b500272b84009c0010027004c02cc05500b32b9c02cc891090d004e56b80138476004e025801395a2004e57080138002004e06680138012004e50c80138072004e0248013805e004e5698013840e004e565801385e6004e01d801382b6004e52e80139a0a004e566801381ea004e62f801386de004e25180138ba6004e1da801384a6004e173801380de004e6c580139e22004e6d280139f02004e70180138f42004e44a80139a5a004e6cd80138352004e7ac801380ca004e2a280138a4a004e29080139f22004e2438013881e004e57380138d52004e050801386ae004e393801395d2004e009805981ce016656f80599d0e0166096805980860166265805980f6016615c80599cb601662ad80599ec6016663680599a1e0166087805980b201d6356807580e201d604180758d8201d600e80759a7201d616d8075824a01d600d807589c20952032cad700cb00e4032c04b00cb0124032c02f00cb2b4c032cad100cb081c032cacb00cb0bcc032c03b00cb0024032ca1900cb2974032c48b00cb0aa4032c3c700cb000c2b0404395c2010e03283e080772b8401dc46100771d2401dc9990077052c01dc32d00772b7401dc0bf009d00be11a802f95a200be103802f95ae00be11d802f805e00ee3908466805f08ec017c42b005f2b9c017c521005f0aa4017cad7005f2034017c2c9005f)))) (q (q (q (ReplayFast.packedGroup 6 0x1567c080559e2201560888055801601562d48055801e015674380558e7601560df8055836a01560ae8055800a01560068055903a015604080559b4a015603080558c96015633c8055877a01561598055923e015673f80559ca2015634b805580d6015657380558d52015602a80918e4e02461d1849c80d72b34035c0cf00d7035c035c11100d711b4035c0e900d7083c035c4b900d71634290405b84ca2b3200ac47f07e5003e2d4800f802a003e56b800f801e016e164805b8116016e012871e801f0054007c05b001f003c035c0911595016e00a805b892a016e001805b836e016e0df805b869e016e0da805b8552016e566805b8122016e565805b887a016e112805b8106016e231805b8f72016e3de805b8986016e088805b83b6016e0c5805b8492016e12f805b95ba016e252805b8a42016e19c805b95ce016e207805b8afa22f200ac2651599002e570800b80d6002e005801580b60056048801595960056103801481232b34048cad70123022c048c4950123000c048c2a9012310f4048c091012f117404bc8dd012f006c04bcad1012f237c04bc89b0d99024615480918126024624a809180060246244809186ae024601280918bda02460ea80fa81172af4045cae70275009608880258036009601286cc80d70994566405b8b522b8200ac01b15a1002e0db800b837e002e1a7800b802a002e088800b8016016e2318aca80172b34005c00b00b7099c568400b80b6002e00a800b8222002e570800b801601ae573806b80d6022e566808b82ca022e56b808b8052022e000808b838a022e245808b8616022e154808b8b6a021e0e8808783ba0e02035c59315c100a600180298b5a1392012c04715a100565708015802a00961418ad08037099c5664015804a005604d80158016005657380158b220056001801580b6005624580159c0600566c580158046005600a801b9d0e006e39d801b8236006e324801b8946006e0df801b836a006e0ae801b91be006e022801b8552006e788801b8116006e007801b9596006e566801b98be006e133801b8b6a006e07a801b8f42006e163801b8a42006e0e9801b9a0a006e0eb801b8056006e014801b80ea006e2e9801b8572006e034801b9b36006e696801b85e2006e6cb801b8cc6006e08a801b8716006e1c4801b870e006e334801b8d1a006e33c801b803a006e1b8801b923e006e1bf801b86da006e00d806b810e01ae035843a810f2b9c043c591010d022e012808b9e22022e04d808b9c06022e6c5808b8046022e00a808b9d0e022e39d808b837e022e08d808b8c92022e251808b836a022e0ae808b9b9a022e3d0808b8052022e6cd808b959a022e62f808b8ce2022e07a808b80ea022e133808b8cd2022e015808b8cd6022e682808b8572022e034808b923e022e2e9808b9a5e022e178808b9b2e022e331808b822a022e337808b8cda022e346808b8cf21e5a043c3bb010f0644043c599010f0c24043c4e109510216566808590aa02161338ad080db000c036c59315c10096005802595ce009656b8025855e009615f859e801f06dc007c1bf001f0d3c007c1ff0105002e62f800b8016003e568800f84ce2b32005c00b001f2b5c007c2651599002e007800b9b9a002e6c5800b8046002e00a800b8f42002e014800b9b36002e338800b8236002e324800b8946002e036800b8132002e696800b881a002e6cb800b8cc6002e337800b8016009674380258e7600960df8025836a00960ae80258136009670180258d1a009600e8025804a021668280859a1e021669480858b7e02166c980858cae021633680858cf20216566808581ea0216015808580de02163358085923e02167888370804b099c566400f810a003e566800f98be003e0078024810b2b5c042c2651599009608d802580da00966878025836e00960df8025869e00960ff802581060096565802594e6009602d80258916009604d80259026009655e80259c06009636e8025866a00965668025833e0096088802584a6009613680258476009657080259e22009607a8025963600960228025810a00966d280258f360092042c05b010b362c042c015010b046c042c649010b128c042c5d3010b2234042cd9b010b008c042cd2f010b0ab4042cd97010b198c042c38b010b19a4042c1b7010b06fc042c34f010b07fc042c083010b2b2c042ca73010b3a1c042c73b010b06d4042c15d010b194c042c389010b1a34042c01d010b06cc042c897010b33bc042cced010b0b6c042c1bb010b1ba4042c347010b2184042c70b010b2504042c481010b0cbc042c00d010b0aa4042c01f00f1020e1728083844a0cba03ac11b00eb192403ac4a300eb317c03ac0f500eb00ac03ac26700dd016e02d807580e601d60258ad680e70994566405b80b62b82037cad100df341415b40699a1e01a668880699a0a01a60d284ac80b70c0402dc1b700b706fc02dc34f00b707ac02dc32f00b7044402dc0d500b72b3402dc26700b72b4402dc04500b7207402dc07100b700d402dc26515ad00d65688035802e016a00ac1b7002b06fc00ac34f002b34e400ac301002b00d400ac017002b2b3400ac04b002b07ac00ac32f002b044400ac0d5002b089400acae1002b2b2c00ac267002b2b4400ac6bb002b011400ac81d002b00542bc404b959a012e133804b95a2) (ReplayFast.packedGroup 6 0x2e00d800b802a002e4158034800b0064002c05b000b2b5c002c00f000b002c002c013000b2b2c002c005003f2b0c00fcabd003f3e4400fc3af003f00f47c040138b52004e009801f8916007e0db801f837e007e1a7801f85ca007e112801f8106007e103801f83ea007e568801f8552007e3c7801f95ba007e42b801f8e1a007e1e4801f90ce007e2f6801f88aa007e1e0801f84ee007e05d801f8a4a173a00ac047002b006c568400580b6001656b8005959a001600c80058b5200160098005891600160008005800a005615480158b6a00560ee801583a2005601c80158222005600d801595a2005602380159636005602a8015802a007e266801f8bda007e268801f81f6007e052801f811a007e574801f8086007e03d801f8ab6007e00f881c802b015400ac00f002b3a1c00ac73b002b016c00ace03002b2b5c00acd8b002b34e400ac11b002b192400ac4a3002b317c00acacd002b03d400ac02b002b0ae400ac099002b223400acd9b002b01a400acd2f002b103400acd97002b198c00ac7a1002b34a400ac5bf002b364c00ac657002b0e2400ac68d002b006400ac039002b044400ac075002b0e1c00ac679002b0acc00ace7f002b1a5c00ac005002b122c00ac5a9002b004c00ac2a9002b16d400ac1dd002b074400ac01b002b2b4400ac047002b2c6c00acd05002b3c4400ac03f002b2b7400ac1d7002b0054016c04d005b3e04016cf63005b0004016c00b005b06dc016c1bf005b0d3c016c1b5005b0574016c363005b0d44016c043005b2244016cae9005b10f4016c55b005b2b9c016c6a9005b01ec016c81d005b11dc016cda5005b007c016c0c7005b00dc016c4fb005b12b4016c3bd005b1ab4016c91f005b1c9c016c64d005b3944016cf91005b0a74016ca63005b2a2c016c9cf005b26ec016c24b005b08bc158401f8552007e00a801f8916007e0fc801f8082007e1e0801f803e00b6016805d80d6017602e825480d713841be405580b6015601c80558b52015600d805595a2015602384868073006401cc5a90073016c01ccad70073004c01cc48b00730aa401cc5b50073074401cc1dd00732b3401cc0010073099c01ccad10073011c01cc03900ab0e0402ac35100ab134402ac0a5083100e600c80398b5200e602d8039802600e62458039855200e62da8039807e00e656e8039959a00e6133803995a200e600780399d0e00e639d80399c0600e66c580399a7200e608d80398c9200e6251803998be00e607a8039805600e615c8039813200e644680399b3600e603480399a5e00e620680399b2e00e633180398f4200e669480398b7e00e66c980398cae00e61c480398d1a00e60378039870e00e633c8039856600e673f80398d2e00e602380399a0a00e60e8803983ba00e67b18039801600e601c805580aa103a02ec24701950156788805595ae015618a8055808e01561da80558e3e01560ca80558592015602680559f0201562d48055891601566c580558002015670180558e7601560df8055836a01560ae8055836e01561b1805586a20156448805595d2015621e805595ce0156354805584f6015641380558aea01564ab8055953201565108055835201566e680559b4a01560a880559eb20156335805582d601563568055923e015672780558e4e015632680559f22015614e80558042015612580558406017201cc019007316a401cc05b00732b5c01cc0130073122c01cc2a9007316d401cc03f00732b7401ccacd0073099c01ccad100731dd401cc04700732c6c01cc71f00730b2401cc1d10073077401cc04d0073000401cc14b00730d8c01cc35100732ba401cc1550073048401cc28b00730a1c01cc36700730e6c01cc5cf0073025401cc72b0073003401cc827007301e401cc07100730f1c01cc7d500731bac01cc1bb04c5006602d801995ae006600c8039958e021200cc2a90033016c00ccad700332b1c00ccacd003309b400cc2530033044400cc5a90033000c00cc0010033003c00cc0050033099c00ccb1b00332b4400cc78d0033081c00cc0470033265400cc8b900332b2c00cc2c90033122c00cc5b5003300e400cc0550033003400cc81d003301fc00cc01900d7156c035c06b01032b9c040c51b01032834040c1d101030774040c3c901032384040c14b01032b74040c0b7008501565688055836e01560df8055869e015603380558af20156434805595ba01563958055834201562ef805581ba015644e805581b61f5a01cc48b0073016c01ccad700730b2401ccacb00732b3401cc5a90073099c01ccad100731e3401ccd0500732c6c01cc04d007303d401cc0030073362c01ccd39007306fc01cc1b50073057401cc9c70073270c01cc9b7007327ec01ccf91007306c401ccf59007300e402ac07100ab019c02ac57900ab21a402ac1fd00ab2b7402ace5b00ab0f0c02ac7d700ab085402acda500ab007c02aca5d00ab0d1c02aca1900ab023c0a4403980b600e656b80399b1600e669c803998be00e6566803981ea00e64e18039936e00e60d88039895e00e62df80399b2600e67018039823600e63248039894600e60158039857200e604c8039911a00e66cd803980d200e66978039881a00e66cb80398cc600e601c8055871201563468055895a01564fd80559eb201564e380559f22015602380558f1a)) (q (ReplayFast.packedGroup 6 0x5e0af80179a72005e78880179b16005e01180179f02005e007801798be005e57380178d52005e51280179442005e56980179b4a005e002801781ea005e1b9801786de005e03f80178f7a005e0be80178f72005e25180178e06005e38c801799de005e682801785be005e67b8017895e005e0308017802e0076687801d8b7e007633c801d8cce0076697801d9b260076334801d881a0076325801d9b2e00761de801d8cae007648f801d87120076346801d803a007e0c5801f8016007e022801f8b52007e7b1801f8476007e000801f8552007e0e4801f823e007e2f7801f83a2007e01f801f819a007e56e801f9116007e1fd801f8e4e007e0b8801f89063e4200cc09b00330cd400cc78d0021004e570801395ce004e2c980138002004e15480138392004e2528013843e004e046801383a2004e44880138776004e0a580138b16004e16680138146009a008cad10023002c008cad7002309ac566400b8022002e00580139432004e5098142802316a4570400b95c2002e566800b8022002e003800b8016004e0be80138916004e00c801395a2004e2108013846a004e2338013803e004e0098025804a00ae1338ad2804b2b7c012c827004b0aa4012c477004b28ac012cae7004b0d64012c95f00bd007e2d4801f825a2b72009c5a90d9900462338011800e004600580118f720046245801195a2004611a8011855200463958011874200461ce801195ba00463f180118f7a00460be8011913600460098011841a004652d801188c20046244801195be0046008801f945a007e02b801f92be05b2008cad10023099c569400b88ce002e003800b844a002e565800b95a2002e23d800b81aa002e245800b8032002e04d800b8842002e2d4800b846a002e00f800b95a6002e005801180222b9a00fc30f003f207400fc4611135002e003800b844a002e565800b95a2002e23d800b8136002e245800b8b52002e11a800b801600460f480118a96004623b8011885600461538011855600461d0801182320042005c00700171484005cad10017122c005c019001716a4005c00b003f0fa400fc01f004b0cec012c3bb0599007e23d801f81aa007e2d4801f821e007e03e801f834e007e413801f95ba007e1ae814a80172b44005c2350017001c005c48b00170064005c22500172b2c005c4210015004656f801195ba0046397801186ba004622f8011941600465028011864a004600886d08027226c009c39d0f55002e00a800b8916002e2d4800b8002002e154800b8a42002e009800b8016007e366801f95be007e0b7801f887e007e096801f80be2b72009c1c90027087c009c1d100272ba4009c89100270d44009c013003f0cec0a5401982c600660ab801982ca0066088801995a2006621080198b52006611a80198002006600c801f844a007e565801f803e0096561802583aa009646880258e3e0096133802595a600960f4802585ba00965738025855200960e48025843e00960e8802595d200964488025893e161200fcad1003f059400fc111003f099c00fcad3003f07a400fcae702dd00660b28019822200662d4801995a2006600f8019959600660128019803200ae1338ad2804b0444012c229004b2b44012c13f004b150c154401f82c6007e0ab801f82ca007e088801f95a2007e11a801f8002007e2d4801f8452007e210801f803e00960f480258552009600c802595ce009610f8025876e00961a68ade803f2b4400fc26715a500660f48019855200661bd8ae6802f174c00bc88d002f366c00bc661002f198c00bcda5002f365c00bc5e5002f103400bccf700b100561b18015811a018a003c4a1000f001c00acad7002b013400ac5170a11001e003801589422b5a009c3e50fbd003e701800f81363812001c2ed0005002e005800f808a2b42005cacd0017066c005c3a100170054005c00f00172b34005c23500170e7c005ca19001705e4005cacb0017002c009c52100270aa4009c5930027122c009c39d00272b74009c7e300270c2c009c44d00271084009c09b00270004009c0b300270f34009c013002f0f2c00bcadf002f10ec00bc561002f275402f4013846a004e50c801388c2004e07c8013837a004e52c8013877e004e0898013878e004e11180138332004e04680138112004e1668ae8801f004c007c593001f2b5c007c241001d00562c98015891604e2009cb211599003e56b800f854a11c2005c00b001f2b84007c5a9001f00bc154400b8016003e11a8ad0801708e4005c003001716b4005cad700172324005c813001701b457340058b0e0016002800b95be002e570800b8016003e2d480248017161c005cad70017004c005cacd00170ed4005c0050017003c005cadf0017002c00ac015002f1e3400bc26715a1005656b80158052005656f801595c200561548015892a0056244801586ae00562d4881480170254005c0930017014400540138116004e56b801384ca2b32007c00f00272b5c009c0170027004c00ac111002b0ed40454013801e004e56b801395c2004e56680138506004e58d801395a2004e01a8013808e004e0388013801a004e1988064801f0994566400b8092073a002cae1000b0014005c07315ad00160db8005837e00161a78005800a002e180800b959a002e04d800b8096002e0f5800b865e002e088800b81aa) (ReplayFast.packedGroup 5 0x2b34009c0290027004c00ac373002b079c00ac48b0385004e57080138f72004e04d801383aa004e0268013876a004e01480138552004e00580138916004e2d480138e2e004e08f801387fa004e0ad8030801b0044006c017001b004c006c111001b003400ac80d002b2b4c00ac005002b2b8400ac593002b013400ac045002b138c00ac493002b2b2c00ac03b002b295400ac15b002b0dcc00ac01d0f79004e006801395c2004e2c980138136004e03680138022004e00b8013901a004e5698013800a004e02680138136004e245801391be004e1fe801382b6004e1b980138f7a004e40b80138a7a0d6a006cae1001b0034009c0110027026c009c11100270754009c2a90027164c009c06d00272b34009c0010027138c009c85500272b2c009c48b002716d4009c30b010d0036570800d8b26003600b800d809a003600a800d8f7a0036112800d95960036008800d808a0036249800d801a004e40d80139552004e569801380762972006c015001b1efc006c18b001b1ef4006c225001b2b2c006c2a9001b026c006c06d001b0044006c6bb001b0724006cae1001b0114006c521001b164c006c017001b0b24006cacd001b0004006c019001b004c006cadd001b019c006c0b7001b003400fc29b003f0744193401395c2004e0228013809a004e41380138916004e1e38012801b2b84006c011001b0114006c015001b1efc006c6bb001b1ef4006c0d5001b1484006c2a9001b026c006c06d001b005c006c2c9001b0134006c81d001b003400fc271003f014c00fc273003f04d400fc251003f122c00fc0df00ed00665708019802200660228019802a00663df80198d7600663de8019844a00665658019831600662908019813600660368019809a006638e801994ba00661e380198916004a00ac011002b005c00ac2c9002b0aa400ac521002b231400ac1dd002b074400acae1002b138c00acacb002b164c00ac09b002b01b400ac017002b013400acacd002b000400ac48b002b005400cc8df0033224400cca5d00330f1c49540178136005e56680178002005e19a801782be005e38f80178476005e57080178222005e00c80178016005e24580178b52005e022801789c6005e5658017802a005e00b801f8616007e154801f8b6a007e0e8801f83ba007e574828c803b2b8400ec79b003b1e9400ecad3003b001400ec3fb003b2b7400ec35d003b0c6402740178136005e38f80178222005e00c8017959a005e0268017866a005e11d801795c2005e005801789c6005e5658017802a005e022801789fa005e743801795be005e245801791be005e0ad801794ba005e2d4801787fa))) (q (q (ReplayFast.packedGroup 4 0x4001ca1300072b84001c5a900070004001ca1900070aa41f7400181360006001800180020016264800880030044000c01300032b84000cacd0003000c000c03300030134000c00d00032b9c000c44f0003005c000c83100030444000c2a90003206c000cad300030014000c0010017138c005c99500172b2c005ca5d0017056c005caa300172a64005c3730017122c005c33100171ee4005c5b5001715b4005c3c300171f5c005c1d100170774005cadf00170234005c9b70017104c005ca0d001716a4005c8c300170f24005c4b50017052c005cadd0017010c02740038026000e788800395c2000e00b80039062000e0888003801a000e57380039026000e15480038f42000e56680039036000e569800381ea000e00280039b9a000e3548003809a000e7c080039b16000e007800398be000e7b180038016000e24580038b52000e2718003808a000e001801587fa00563ba801595960056075801594ba00560ad80159546005655280159442005654c801586e600567ac80159e0200560108015866200563de80159f22005669c80158b6a005639380158036005601f80158d5a0056682801595ba005648d801587f60056181801582ee005616b82d48027005c009c00d00272b9c009c81b00272b4c009c00500270134009c09b0027) (ReplayFast.packedGroup 2 0x2664008400d95c20036006812c80070ad400140018002045a00ac2e10005004e11c8002801f0a84001400d82ca000a005c2e3000500262d58002800f001c52e4005800600165098005855e00162d5800594320016245855c80072b5c000c0030003122c000c001000b2b9c0b74001957a0002001cac30003)) (q (ReplayFast.packedGroup 1 0x2b34000c00100072b740064001800a00060048001959a000600780018026000600080038016000e00180078916001e0088007800e005600a85608023) (ReplayFast.packedGroup 0 0x90003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000100000000112000000100000020020000100000000a10200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000100000000112000000100000020020000100000000a10200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000100000000112000000100000020020000100000000a10200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 59, 92, 113, 125, 152, 181, 184, 188, 224, 249] 0x200000100000000112000000100000020020000100000000a10200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
