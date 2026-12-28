import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5602c)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61cc29833) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda13425845) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023c4778b1)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdbdb024a)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x106a0b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcbd9031e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x102145) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11018f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10915f) (leaf 0xe6dc6250)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2744681d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc4581300)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1da1b42682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13a2344580d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe0dba372)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b23544c859)) (.fork (leaf 0xf61b43584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844e891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239462865)) (.fork (leaf 0x1e61d439833) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11a804)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2744c895) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xed5d3254)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b634c49853)) (.fork (leaf 0xee1a433827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x79072)) (.fork (leaf 0x17a2844e88d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1e638c69873)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdedb624c)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x122814)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac738e3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe95cb252)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2844f897) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239464869)) (.fork (leaf 0x1ea1d432855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc7d8830e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2444788b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc037e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xea1942a845)) (.fork (leaf 0x1662ac51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2022043c861) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x124898)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61cc31833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb7d68236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f470881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf0dda256)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x6a054)) (.fork (leaf 0x1b22844c889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b846))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x11d88a)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdcdb224a)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021e42c839) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcdd94242)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021c43786d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc8250)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce19c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c64869)) (.fork (leaf 0xf21d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc658523e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023846e8a1)) (.fork (leaf 0xe21bc2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2744680d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe2dbe24e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1722dc1c837)) (.fork (leaf 0x14e29451883) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da394668ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x101153) (leaf 0xd5da4246)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1da39462865)) (.fork (leaf 0xee1cc31853) (leaf 0x139842))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb5d64234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2644b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xeedd63aa)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 10 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235462895)) (.fork (leaf 0xee19c31847) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d439855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3345688d)) (.fork (leaf 0x1722a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2444688b) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdfdb836e)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xde19c17827)) (.fork (leaf 0x1822844e899) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021f43d86d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd1d9c244)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x109147) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2644a893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeb5cf252)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1dc39837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc9d8c240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1288a0)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x133836))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd95ab248)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12c828)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69853)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x5b036)) (.fork (leaf 0x1422644a889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xbdd742e6)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10b13f) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdc5b124a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e434859) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x121892)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d639c718c3)) (.fork (leaf 0x10716f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11518f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe75c7250)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ce1dc33847) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x18620c21803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11f80e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023846f8d9)) (.fork (leaf 0xe21bc3582f) (leaf 0x13583a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2744888d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12789e)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844e821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd4da2246)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf61dc39853) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb4d62234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee5d5254)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ce1a433847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d439835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b85f)) (.fork (leaf 0xe21b43284d) (leaf 0x110619268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1101a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e634c59873)) (.fork (leaf 0x1962ac45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdf5b736c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21e434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xea1941a825)) (.fork (leaf 0x1822844f891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x104a07) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x105147) (leaf 0xb0d5a2b2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xea5cd252)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21dc39837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x120810)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe45c1380)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ec35863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd85a9248)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61cc29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8d6a236)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x20238460881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf1ddc256)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 14 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1a433827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x72064)) (.fork (leaf 0x1ba2844e895) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x128649276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac3282d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdd5b324a)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21a432829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xced96242)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c436851) (leaf 0x13783e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1822c456831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x129822)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x19222424809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc758723e)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe35bf24e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba15426845)) (.fork (leaf 0x16629451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2022043e879) (leaf 0x13be70280))) (.fork (.fork (leaf 0x108153) (leaf 0xd65a5348)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61dc39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6d66234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e27c4c897) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12b8a6)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35462895)) (.fork (leaf 0x1ce19c31847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc32855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1da1b43284d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe05b9370)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744c821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021f42e83d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61d439863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb2d5e2ba)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12a8a4)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c63897)) (.fork (leaf 0xd219c32849) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e27c4781f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ee1dc39837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcad8e240)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d639471863)) (.fork (leaf 0x1de1bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1be36c678cb)) (.fork (leaf 0x1da2c45688d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe65c5250)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1161ef)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12589a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x87)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf3de0258)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5702e)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbd5732e4)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb035e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43b869) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x121812)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x11318f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe6dc638a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a855)) (.fork (leaf 0xee19c23827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a473869)) (.fork (leaf 0xea1cc2a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc4d82302)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x116a2b)) (.fork (leaf 0xe21bc3584f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x109159) (leaf 0x12781e)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61b43582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x720dc1a833)) (.fork (leaf 0x14227448821) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d239452865)) (.fork (leaf 0xf61dc39863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb4561234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xeddd4254)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xd219c23827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1da1b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023fc4087f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e638c59873)) (.fork (leaf 0x19623c45883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdf5b724c)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21a432829) (leaf 0x131832))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x102a03) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x122894)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e63ac71863)) (.fork (leaf 0xee1d439863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc738e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16625449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe9dcc252)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c698c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2844f88f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239454869)) (.fork (leaf 0x1ea1d432835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19e2444788b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe45c124e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10a13d) (leaf 0xde19c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba15429815) (leaf 0xd7da8248)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61ec39863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb8569236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c460881)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf15db256)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x6b056)) (.fork (leaf 0x17a2844e895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbf57723a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239434865)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xce595242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c437831) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d239c728e3)) (.fork (leaf 0x1622b454831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224447889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc838e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x15222414809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1d432855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc6d8623e)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023846c8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2744680d) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe2dbe37a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20230440841)) (.fork (leaf 0x15629451883) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043f879) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x103153) (leaf 0xd5da4346)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea39452865)) (.fork (leaf 0x1e61dc39863) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb6565234)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2644b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x10a163) (leaf 0x12b826)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xce18c23827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f44e895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d439835) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1942682d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2444688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe05b924c)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3686b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844e899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021f43d83d) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd259d338)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc31833) (leaf 0x138840))) (.fork (.fork (leaf 0x10c147) (leaf 0xb255d2b8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2744a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12a824)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21a433865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac5586b)) (.fork (leaf 0xee1cc33837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1da2b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd9dac248)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de3a4738c7)) (.fork (leaf 0xe618c29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba56d236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12c8a8)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x5d03a)) (.fork (leaf 0x1b22644a889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x11d80a)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b1360)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e434839) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcd593242)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d639c718a3)) (.fork (leaf 0x108a0f) (leaf 0x118629450))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x12223c46889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe75c738c)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ce1dc33827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11f88e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023846e8d9)) (.fork (leaf 0xe21bc3384f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe25bd24e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61b43582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd55a3246)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb5563234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2844e81d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b42682d) (leaf 0x110619430))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdfdb824c)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10c17b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd159b244)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61d439853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x107147) (leaf 0xb155b2b4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0xeadce252)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfe1dc39867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x120890)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c678c7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148689510))) (.fork (.fork (leaf 0x10815d) (leaf 0x128820)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd8daa248)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb956b236)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148860))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf25dd256)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xee1a433847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x73066)) (.fork (leaf 0x1422744a81d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12681c)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21c434865) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcf597242)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1378be))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1622b448831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1298a2)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23a472869)) (.fork (leaf 0xea1942a835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc758730c)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f18d) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe35bf37c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xda19426845)) (.fork (leaf 0x16629c51883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2022043c871) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215429845) (leaf 0x124818)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc31853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11b806)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf05d9256)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba35462855)) (.fork (leaf 0x1ce19c31827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c72869)) (.fork (leaf 0xea1cc32835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2744688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe0dba24c)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61b435863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844e891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x123816)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61d439853) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb355f2bc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xecdd2254)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xd219c32829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcb58f240)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10d18f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xe65c5388)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023c4778e9)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdb5af24a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3a473867)) (.fork (leaf 0x1e61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbc5712e0)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x4f01e)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21221b4c5d705cd0d9e50181dd14b20b421afc90d156e24421aece7702ee39e2174ce411c8624a449581688357282c3d089cb05d1028e05181ab13fd0d6e6bf8d9482eb37dc0ba8df8869b3a641a6435994fa142a1aac3d10a090d4e39a8a06869f12cc19b42f185e23a8a1a6c2f11d410cfe48c891714390cc64508a0a8657271c4e18a1c865314742864323921e283a190c60b0c890c463068644861f12cc19c42e985d22102185c52304061422184ca0309660b42182ce410882390a181ce8d0a623a3a178ce9d02f23a7a177c6f30de20542174c80905d10bb64ff86150c890bae37786ed02a10ba6403815083bb077450141ed83da283a092c12502d10b9e40786ef0ba90b96406815085c71ba450842e182f2152a051c0a3140a17f450542df8a0e284216ec2f705e6053a16dca0d08021024054843d02a90b665018163095a073a15ec2fb057904b6420812d108d0b5e50289cf0e190b560b1842a85a7282c3ce884085a3075c50142cf93660e12162c8cb119a0542160c88d1122287215fc53d13ba281215ec2f9029d0aa6502853b014208c207fc0ff02020552152c36506c6053a151c341068e0552150cebf1d9d07460e88cf4853f0744679429d83a233c214dc1d119dd0a660e88cec8327064c60242978326300a149c19318010a460c98bfe851f064c5fe416782ce2fda146c16717e90a2e0b38bf28513059c5f8427582ce2fba0cfc19f17b109ce0cf8bd684e3067c5ea426d833e2f4a135c19f17a109860058bc8839307245bc424983922dda11ec1c916e908be0e48b72835b06b45ac41b383662d22116c1b3168d06d60da8b3a834f06d459c419b9656066c0d38b1c8453066c58c422393f21e3a109c9fd0b7908464fc85ac83fb219c55e886a83f71e8448441f99002223c43240f781ee27fa0f9cd091a1607b63d18a0a83a333a40008cea839f074c50141cd80ba280a0e2c08b010506c646788d102a100b618a802d063906be5a88b530133026450441ab8bf6282a0cfcbcd02de2f3a0b3cbeb17da0596501816502ce28143488a0e83272fe40b98bfa83232ee45db8a4b171d002e5be800b038e07245d9819116d22de45c4800b039206b45d98191176a2e6c5ce8b8f170a2ddc0e68b6683232e945d18b5f148e2d82005c1cf03a207245bd81c716da07145ae81b3169e06c40c9819f035606bc0c8800b1d9a3b2c56f400b80162bb20c8c19115f506be0d78b04835706ac589419f833e2c8a0c9c193166506c60d88b4083a32df45c641cf8392071c0d68b9f17422e3c5be8b8916f22dac0e6cb5916a229045a9419b83362c1c0b58b088337066c58541c996de05c45b841c7835a07145ad41ad838e07240d681a703362cb45978b2716362c7458b8b0b02162c220e4c1b51679071e0d98b4a838b07140da81b1167d07160d98b4c836b2cd40018b3683672d0c0b68b448363064c0d68b308327067c0c98b20833f06ac0cf8b10835706bc0d58b02835f06bc0d88ecb1d922b720d8c00b15d506be0c88af8835b064c0d38b1e8327067c0c98b0e833f06ac0cf8b00835706ac0d68ec91d8e2b6a0d6c00b15d106ae0c88af6834f064c0cd8b0c8327067c0c98afe833f067c0d38ec71d8a2b620d3c00b15cd067e0c88af48337064c57e819b033e3b0c7608ad4833f002c571419b83222bc20c9c19303363b147618ad68337002c572419395e606464fd8aee801727dc570400980122a4c005417b80122a44005417980122a3c005417780122a340054175801229fc0054007801229ac0054005800a28b40034173800a28ac0034171800a28a40034003800a289c003400180022894001416f8002288c001416d80022884001416b8002287c001416993fa27e450c415593f627dc50b415193f227f450a414f93ee27ec509414d801627d4004414b801627c4004414993da002a09dc9e1001504d63d78006825b1e9c003412b8d46001a094c699000d049e3388002824b182400341238b92001a08dc5c7000d04662ca8002822f164400141158b1a000a085c58b0005041e00385870009041600385850009040e0038583000903f6003857f000903e6001857d000103c6001857b000103be0018579000103ae00185770001039600185750001038600185730001036e2b3800881b3159400440d78a92002206ac5430011034e1e3800881a30bbc00240cf85da0012066c2eb0009032e174800481930b9c00240c785ca0012062c2e30009030e170800481830b7c00240bf85ba001205bc29f000102d614b800081670a4c00440b185160022057c17b000902b60bc8004815705dc00240a982ea0012053c173000902960b88004812f05bc002408182da001203fc16b000901f60b4800480f704ac00040798246000203bc0b7000901ce05a800480e302cc002406f81620012036c0af000901ae056800480d302ac002406781520012032c0a70009018e052800480a70204000404b80fa0002024c0790001011e03b8000808701cc002402f80e20012016c06d000900ae0358004805301a4002402780ca0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x12546914293891e34c2148c291052607cc6894293892a3482148c48f1a5d0a2e145829103e63442148c4951a3d0a2e2478d2c85130a2414581f31a1d0a2e24a8d1c8513123c69541d183a20a2426a8cd88513128c673426d853e09b426a8cd684db128c672422f853a08bc26a8cd4845f128c671422d853608b426a8cd2845b128c670422984520a4c0da8be3051508a62428c0e835f06bc148828904da2f820d7c4851819069e117846d035e08b40d3822909690cc65048dd9075e376a0cbc331077a27fa0cac195032e02ac1f9412f82de062c0ae812e810705b405d80a101050fc63978a06879f090409f842f081d0f2e502815707e10c8648b8919079e0f2a188c32113fd0b9e18889fe850705b417341bd85020a0a0ddca010376293c0de412d825a282a05cc1710171140e2818a108a1b1434508442b8856283a2c7c715140916363888a048b171c4c50245898e1e28121c2c3851411161e000877c82ef05dc4c1458591e228322c1c90b141d16064898a0e8aff2434507457d82f2278a2bdc909141d157e4888a0e82f705ec2af45798e6a281a2bbc731140d15d64218a0a8ae7212c50542a780020a9a200c401141915c60b7812e87070e0c5044387870e28221c4c38914110e361c68a0887170e2c504456f82e61a922b6c16d010515ae0b5803083b307645014409881228321ffc3ff141910162028a0c8807100c506442d885a283a219c433141d10c62188a0e82fb05cc0be41d583aa280a0e0c1c1140115a60dd8a0080eb000c03a41b7836e28022b3c1bd140106fe0df8a008acb05bc3394235846a281211bc237140908ce1198a04852b001c14a4239847228122b1c8f31419158647b8a0c8abb05ec4f4455b908e282a2acc841141515564ce8a10801300244f74553932e28422a5c99f142115264cd8a108a8f266450840f581ea27fa079c0f313fd14162828a108a8b19144ff454382da17522a0c64113fd14f632389fe8a4f190c4ff45258e66281a138c72f140d08f60048568836b09c411e8bc103222edc5dc8bc30ca62e945d48b9316fa06d211ec23d0a4a08f45be81b5172a2dfc117846d035e08b40d384b504522c545198b168a4b2e3c5c98b7d0369148665d84371971146e6d7838f1b6106e60dc8a008a2f0bf417f814e8a2b280c0c5815d039d14464328abb10d5142e501815703c207721eac3d5029d12d625a8b2886070c0c749450986063a4211ec23d175d06be0d78b5488db11b45b144f192da253a25dce6d1cde13c425d8a0e8a0f0b3425c83f4894f12dc2538a1a89e339b44ba8e6e8287050c057821e89db356c1a48d5c89d3323c3908c9089c7323c3918c90872f0a041cb863f01e9137e44989fe8767220c1d988670f82054226ec00502a9135666782811999133e64e8c9f191e32446418a6918f513363868a048997058c21944c985720e120edc1db1405131e140875f140627fc25c805d039d13160af8a028987283415c852f080112f650682b90a3a10021a8c4b30306120a140ca0706a20a0450143518eca27fa130c5f90c81071e1cc8a08835b1acc35a8150833f28341e8848b0801064e0b58596828f051c50041679ab60d446ae400b897a130c0c9816703662fa40cf800b16fa06b45c2826103222e5a005c2610322071c5cd8bb100162f2a261c485182512f66128c1684e7121460841b384e612f411e8bb10366071c5ce44bd978e08f45d68ba3174a2f145dc8a4d176d08f60d98b9916fa06d60cd8b808367066c0d68b86833708f425e84c3036606d425a819a898706bc5ab44bd88da2d9225aca03164e018459244a399b6001c66e44959a2e001468c448f9a4a1f4c69344899bd60e5c6f444879402398c2508e6486070c0c747844f1d190c0e506830284933abc0bd8eb083933adc0048eb8838f06b45c581c908da071c5b441ad8492121c0d781ac890f11b45b34485980e281c35b8c0883e7342c68481f3059a283a240c243043a11ee0498a08846308c4502447785ca05443e2886488e705640f081da88e3280c0f2805105a111b65af80a316c1075e5db8bb90cc619740b441d39406074c03f81d688d705c40aa436182ca028c385823086af0d841ab8154847708ec502446780c6019c10d446380ee01bc10d4461889e283222ec5091421116e50889cb1186265a22ac8b911760542227c9ad0a4a2842100c64d02d107fe0ff8201029d10f618e802d141a102420080cf0152055221bc269140110d63d0884a885f290c10f44259402060c20cca01027e07840df440f848204fc110440d8a52091410e44078f8e1f340a843fd887a10fc0aa43fb87ce0f940a743f586720cf451c833113fd0fce151831687e3090411c43ef848605521e7c65f0cc228721e5c91d1232245c48d81690cb2196c50e43c99c82247c72143c792920f1c1e483cf12910f264a488c9141d0f1e45e8a0c878b086c51e821e878319943338a1c877f280c1a784b306120ccc0e980c100fe0552172c80f05c90ede4e589cf141e0b6450243b58f7605421d9c80d0f76219a181c30314110ea6503875f0dd21cd21cbc89514150e464008a0a871f217c42d81688703295c0ec437f9242249450e437d908a282a1bbc8c7118a05421bacc4318b10dc6647824719210dbe4258a9f108903ee07d89fe86db0ee450d4329879a0ca21b5c84b1542) (ReplayFast.packedGroup 6 0x247c2248a0e8a0f12cc26087bf12b62542114c3f50a0e07b2005c2490b7608a461487130e1a002a114c22900151c4e35d8c148e2338141f18e0684932f6c0a38bdc834f28041248045034d1c3e75681c88e1b06d40d9470b8be6150a383c4ab09051c16255842a8deb24cc4988168874f0e9c1d88a1a8ddb273446189a08dc7016401a46e1916e26822b5c9cf13ba143201ac0350ad517b62a281230a8101364ff864b0bda1512019c033009a15aa299ca0d1402126c5008a0d028a193420080390a651b4625684828d9f1e8448a46cd85920a9a365c3af14111b262fc87168d8f17e42ac46c59c76181434c86ad9c9a393c1828e2b1c6914ae04a86ac83ef30f40fb8c3e8933323c3928c90835f30ac2ca419b893214ac0bd4191833606440d746c3985608a45018c4b189a1aec6198c1503691b066b286bf9a76353a35ece411266390a35dcc3d03d230fa1b7c36f14151ae670f8e348d6f261c4a546b184e60a5a357cc6518d91ab60a282188d57323c3938c908253162c09484cc8d53027c05c46a5939614fc5074439887610e2090c7190d49047608e812102a91a9e2b281508d4b1c7c50e46a39b4e36f2042c0850ad91a866de8dd08d3f33dc15d8cf885970b2c153469d9c461a6e71c8e4c838f071c0aa46998c0e122417885ab04e60d3414b44398872286a2adcc6d1905049650589ff0bf2156c09681250a891a5e2ed85428d2b27fc32585ef0a891a4e29185048d2312341a845f58bea150a299c2af029d1186299846085770aec504468b90ee221419f46878922010418a4685846a295c11b468192ee002233fca010922051433f8189037119fe5008491028a0abc33c81b88b3f167c0c9467b886e15e233cc187029d0d7e1af8a0e87c7234c50883e31192283a33ac1370ce7057c2b84671916622d40a8466f923624740b4466d83062802335c2810af1113e50081e5007e06ea1c0ca0307020b421eac523089e151a1e9c3d307a919a650789cd1409199e506814509360ae42618a8107fd199615682a686530ca450846619422148c104845c8cbf2824291808d07090c2e1858a108cbb1d7c502465b841a082c0a74659807214c2158c2b1054d195e14082708cab0614138465182ba15c2327c3e107be053a326ca01093605140db8a5d0371191e0e0864583c207940aa4643812a0e12298c2b909360c52227c44f0a622832320c269075118fe500803f03ca159a31cc037031a15aa31ac8bf11820542318c7d110c918be1d78a088c57386c71b460d9c3638c214dce0b1bbe0a6a305cdb51b91135626a8da48c1336246d245e99b12367a2eacd611aed170669b8d4a894734dc6a8448f8946123a2dccc951951169e64a8cae8b4b11b463f45a398d231fa2cecc6919090f0e1e18c5884d709ac61a459b983630d22cbc26b185d165660d8c2e8b2716442d38db68b2313542d28da089ab0a642d18d8a85330a242ce8d78851308b42cd8d62845b07cc26a8d4c83e707cc1168289053233fa0f9c1f31a7108b625a822d0b2e330225ac4870b2a32aa243c4850b26325a242c46d0b223202236c46d096a31aa236c3c3090e316a1e1c28f090a3112147c26b051e30c20e2c16d00260a940e2426b84ea09ac60e4031801e00340b5805905ba00c21d1c8090bb605b437185f50ba90da60b685e906d10d764f385c0850f27943c84285850e0a12150c3c30745066e0cd85b8835f066c5d481af08da2efa13ac19b04ea0a845d5430386ba0c0a2d4c5a9060516b61ae85ac8c0f16a42d646059c7e394a301ce3d1ca5180671f8e508bff38f472845fd9c2638a22fdce131c4d179e6ea829e8bcb36b46e145e39b56370a2f0cdad1b81177e6d58dc08bbb35fc6cb45d39b02365a2e8cd571ad9173e6ac8d6c8b9b35646b745cb8526350a24ac4951a89074665a81d08b9332dc0e845c7991a32822e2cc8b1941170e6468ca28b7b318463a400b801631422ddc00b189d16e65d48274833716e40cd8b828b732dfc5ca41c99d4e072214bcea503910a367538eaa84e73a9475541b3836630e2114c1b3186d002e0d9800b187506d61148c1e836716e41398297051a06d40d98be68b7308a461145b1845230820e4cea903910bc674d82f086073a2c18145ad9d120c0a284ce870a1116ae742850886bb39841ae45a99cbe0d72217ce5d085d122672d842e877b395c1de429f9bce0a7a14ecde5053905d66f18175091237c20bac1751bfd169e6ce85a59b0e168e6ba859d9abe166e6a484d583e634d2149cd050525125668382928523340c148428b9a020a2a247ccfd051107ce14c848f092a33ec0f98d0c892b125468d448f891e34a20e8ccc903a109b6662826c845f330c11744a3997e08b214cc5970532128c65e84d519a1128e2518cde8b2f329c2cacc930b2731f42c8cc67096b315c243cc41090b30b4147c26b183109d65de81ae84d711b4242828f04ea2f7c5dd826a890b1214605446d974e0a865bf8b90834f2c5c0d34249962a069a0e4c2a10392092475a41c983923af2150c2a108da0924759446d83923aea1aec35d1cea121c735435d86ba39fa217c42f1ce6121c734442f86ba39f21dec3bd1ce2121c73343bd86ba39ea14fc29f091237d214fc1751c050a7614e84891be50a760ba8e0085370a6c2448dee853705d46fe429385260a6c0f98d148537))) (q (ReplayFast.packedGroup 6 0x29b41c441158f4e0454506819f0572282208ac1150c5e0e345048789030d04563d3816f022a1e9c3dd8a070f5615c43da87410e9e04ec2628801141504ee3d5857102ca05bc1388a03025e19a42c789a102760b94339811910d104562bb83af05ca0454504862501320e2453683868f77281c3d585711312269c3dd8a090c5e0e343c481868f77219c1d78741098a251c13846738ce6283c48b82c11415131643584c50292283c19f888d14150ebe0fe88670fa621ac0cb87ab0af2280c140812f075e0efc502805d075227fa1d7c86b10ce07f40cb83ae8f6f283c256842a888f111c48f8a0e8f6b1ed43d3413189b213cc27c81310f4e1ed63da8a0d033e0ae450447b58f5622c450784c50ae11eb60798a4901e919ce0c586728767223c2ac42298dd205864e789a0826308a400984d909e613e427b816109e613e45008131030e28220b0c7ab0f4e0ecc0b08a0a876715c450383b302ca05bc17284c51406283c2bf812f140a282c3ce87ad02a10ece37483b28f5b17dc2a18099070d0ece3da8a04830f28040c38491056605542278a02875f1f4c021435f94120e3451f8386845313cc27c87ad1312261450480e102de0ecc50081370f5615c40b287b706be28042488137030e15c40b282f51406113c259815f02a605542bf82a30ede1f4411483af10d11ece50483ad012a0e223d6c4f909e61ecc50384f309f2280409b87ac8f6728040c381370f66200450544cd8ebe13323dbc15f14051ed60978a028f6726840b08a0a8f6301741a747af8c5e219a3d6c6e9140a04bc5014013802628223d5c18b1405010e501805509660cdc02183088f4f04dc50047a38dea000c0aa44778dd227344d043f3808206e21bcc2f507e50bbe00181688027004c2598a02859f1e742c341f983f2223c3e5847680271e9c1bc84d909e6139c27c84f705ea004a03fc79d00fd08d65028239148a08d20ecc05d13fd01e650181d9146e076a02fc1370057099410c40139416200400987bf0f3d004e50081871416200450380790f56282c03c8a01030e281c00987d1128e0bbc0158576802728040c382b9141a29b45058079140e004c50588010de61b7c177807b035a07e40cb8893026e27fc2b8821b00be0204151401380260acc50087ad057228345368801059e1e8c3708ab9141e0b3421547ad826e15c410d808102aa113c5014013916e28040c38137005615c40b0801302ca15ec4a085768f571eac3e8894705de00ac2bb479f9106219a015ca01026e10dc2b8802b043101e650081871002233c3e787ab0576161c3ce879f141e10ac03c80128f57219c31783848f530eb434347a5827a100203fc79f085501ee43286310f9e0bba015c07b00f200ac0df807f0f491e9e2488a00886b223c21a47a580f2055450580c901a21e8c201466980f204bc0af86688f4701e44d58a070dbe20040b089a11162283c0af8a028f3711c44ff437988ca0de23ccc89314151e4e13c81ce86f30de44418a0b10021efc4334161939e272c0b0479191621e3e4e589a08f1b15e414081dc82c3283c0b08a0486f313cc27c82f506f11e2e0a3856686f70d4c14082d086f30de41bd831d005a03340aa8789940204c60c381310ae2054c5014787828210fc205478587120e340468781855a053a3bec09307111dee07b806501e5004e00780130ef6193c2b8477b82be280a325ca110eae282c40085488403192c10042cf93560b3c15c8a0c8ef30ae424583148eef06e405285688eeb27fc2938a9d0a791dce3db8771910621a2053c219014e08723b7c2b306391db606881548d8b1f243624355942214741aa47118a460e12362c89710c91a66501815903c2076225dc69909761b1234cca0d097638ec30287370d311c36124870c836b09246158a031402305c35d81b51866311a361c2490d85179e25d86988b5312ec2d443318662179a14dc71106620a6a1dec4bb077905d619881748b6309242d8448f8d3e123a0f9c2490d3e069c0f98d5085171a7c14544878492069c2438cae85231a7c14845cb8d3e172a3b5c249036909ae0d3824904d506ce12481b2845b092434f81a704590a66124869f034e0a622d2c249034e1692242c249034e12122c8c1a70d3e09242c84289834e092434f82891aed165e0d382490b2d12d612481a709691da60d38249090e32a21e1c249034e0f0a147c249034e0a3a13ac249034e09d20c8c249034e0642236c249034e11b464245bd801616f226ac2490d3e069c26a46078976181a181c4bb060516b625d85ac885f12ec2174489897612222fec7110bf917ee38885fa853b0cc414e429f8662375c14f47658e22383a3acc7111c2105860b08570805706e401581be8eaf1a945054755941e1d4e0b182388ea30dc464e474d92aa256450e474b94020104132864c8e9325142bb4747991e0974648474394221ba44e785528e7f1ba450247399772194c5db47379c9a393c1e48e2d1c691cce7208e43125a24bc16045a1834e092461583c280bf0c5c19b85a100be064a398c343068a286a393c2a3058e0cf2391c16303b514ae297852a8e3f13b46b4471d8e220cc470b8a0d1a8e34f46a78d6b1afa36446d38dbd1ba20a747088e230e2e387c70781751b9a36e46d18d8d1af61c662768d648e2f12ec71d86ad0c0a16b4244871585e216ac1a6870e8b77) (q (ReplayFast.packedGroup 6 0x6b43af873a8ff3087c3c780ab05451e6602281928f2b07340e7477f812a08623b2c80b14151d66724842e8eab087c52182208e1b200444988648bfb323c12c8c908b8f28241c58a4307190bae3e787d105d515f64db857c8b87171c2e18c8f1922321c63d8a6918f117ee419883510c91616506833f143a26dc2c24331866217f214fc29f0bf90a2e14f85fa845f08bc14541b3836631322fec7590bf90a4e3ac8e2482eb05d46da8dce85230a4434f82931a891b8e1488d408a7f0a4469f417582ea1d9214ecdd3053913062608a02877f282c4ee853f140909a61348a008087010c1df46718f2a19c2219c021086507ee0fd8a0e8c87282429786428c9714ec32546c389222802352c9cf140a272c35287548cfb02f4371467582fe19d231cc2fb0c71132e507853b0995071600681c4806b015c01a466987be19a22e9c8030be9061e22c818683370eac0cd42238576088a2cdc5b10b350a0e2fb82828a431f4427ac7cf02a113964e5854a89af273c2a4449594220fec282447b842e0514500436b86d6282a1ebcdd105390ac624f817a85330ac40a740fb8cfa159205bc8c3142101fe507891b0f2e15fa02cc3d707b2053a029c3310bf5009650187e908f621ac0cb88670fa6208c27a84d700fe2804527881d1022051409b8d7309ca3a546298dc509ee3a0c02987e908f621ac0cb84f509ae01fc5008a4f103a204402d80590fd211ec4358025017a27fc4498a0a804b2e3c01240598f3203ea029c2a5141636646c1889313fe017407d80f5194a014c13c814f18f202dc19984b31caa1efc69986c2804b208c2768521194a1d1c63284f518a61cdc5008c1700fe04dc3f4847b10ce1f4c02c86bb188e31746368c2b16fa09d42ca83750b3a3264656822f0516351c3868c5f18e232242648cb104da0a446a08d530e3e16f42e385c9092a17346b98d7d0ba600940c0886b00b6065c26b8a4f103a20440a28dc509ee3a0c27287bf1a6634ec6a78d651af60a6472a854f0a9a0d3c2328345068615a450481e30126286c12d821c853338543fb8d930bc20cc42fd81970e6e1d1c2908c651d2a20843bf89ff174a03d414c827918f101663b58b7d1866166c614819104ea2e8c5c7881f00b200d605e818100691c3660b870d0ed628046258c4d0d7630a461944818792283a23dc4f518a6135c03f8a01149e120423d821d04aa096c4118145026e1fa427284f71d06220c6998a091b0a0d941528d9905ba00e43fc854f0a9a20923fcce5518f235cc74a8dc5194a1b0e70a87f71a8e13b463285bd0e8e171429081d10b9617441ad85df066217ec36181b518be31746388c6d190e13246418cb1193209b46568291045e34fc1458d530ff1209624887310881208e505888f0f921faa3fbc7f714111dfe70a877e80c30184501477f9b1e36a46de8dd10efd20864498a0a903f0a94504481d80c6019c10e481b9b7220663b28dcd02e91dfe14e87591c461c3c3b281750efe37323fccd3b0ff11a160108019140a0fbc04f8684902f24b4721410d821a194c4ff48158d0a2812409c06f00ee0872408c06b00e208723e6c7cd072d1ff63178a0905720e0a3fdc6e70dca05423fcce151a8e1c7c2768d4f1afa35946c88d7b1b4e36346de8da31ba236e414e8dcd0eb205d471187650e1d1fde6d7839f1b611cde5dc8bb7021a1ce44ff470f941a385470f8e3b0c0a181c178870f069a16ac39b84888feb1fa4432889314151f1e03587c68fe71d7c4ff407f80fe280221bca07086e1fc62928ab10aed1a866d386a105391fbe3e488648fdb0aec2c3477f9b7236646d146718ce21dfc2c347dd9ab629ec6ae460b8c160a6a03fc4d709ea1fb427a84d700fe1fac3f7846708f6086410d826704be09a4121807104b6281450386e70aee280c0c285790ebe27fc14087dd00ba0eec1dc81188fdf090c0368a05043209a423147ed88f6086a3f5c8650fd320145054463940e1f3c3e887db02a21b942bb4119943612a40f382d080ff01fc5638a0a80ff11ec27a84d70432086c0388243140a09a4503825d032e119c23184e509de282450587d515621b9c292807f0dce1b9408c87cf02a101fe433862f07060aec15c8a0d140606b407584550b0e20ec41e879d0b12283c0b284b900fd1f7650386e70fa91f6e3e781ac8f83281c292857705022ac411b43b58f820ed23ecc3c91c6a385c70f47d5940e15e4140875f140627fc02e80f48f9b017450147c780e2086a3dec0cd08c605523ddca070eb61d042bc47b58d66231c4a441c19402070451a81be8f671ca40a887cf10c91b5e36b85f70d2d07ee4b981fa8f57176c36b86728f4f03340aa478f843201b410f4789940a31e427486a99906326234ec7590d3911ce2398a02886703fc35443ef84820fba215c42b018a10ca16bca050bee1bbc16b47298ffe200c0a846ab8f9e1ffc4334673900617dc2a144e3991e32442718729143919a61b182ad05e61b32267c0370629132664f84cf18f2320a262c80111261442166c4990d5605a20f6c2cd03d9110618c8a6d062d0b16162878e875f18bc2648a0885df02ec05e814e830f110422b8a0f02aa24a417741318c5e21aa097cdbd1c9a374471c829d022b1d64711401389ee136400987b3022a04dc500411589e6136409884f709f2004c08a8a070dd228140978a028277) (ReplayFast.packedGroup 6 0x9640be46f592721bd24b1ccb110dd111e72084471c85258636987450af1257e0d687fb0ebe09c24aec3cd07fa23ba4abcc4711e524e64a68acd129124ce1a0876e9263126c477492d9aca23da3d7c7af062924a62ca8374924f081c104814e924b18bc45e468394c608ca328c6511c8515be346891d0d061c6c2b749238436293c10e492186ea31ba24ec49d129924561ba85a28d631ac4489c3bd122314241a6490f9a7a353a486cd65121723dc6c6434b9ab60d2c6ae47198e3223da484c0390375240e41980050599236e63788da920300140eb48ed822a3a0c47648ff845e31bc65688db98f21e2464188da91fb32b4117456d86ea31bc6414087810e15b247dc03f068e0c6247ccb8f13fe2e8c39c85a491db38e4471ce4d118f122438a48c18d8223da45ec31d146a0c6a44fca0d0a3e051424d8059080112d625a848e8d3717fc08a869b0bcd1bd625082888ca3115c22c81548ad3390437a8e4284c7098c2b440fb8d1e03ea31cc057017a18e22d7c1510b6a064a1aec20b0ca100de1ae85ae806300dc01847a5941a147c3d24289851228322eac5c10ba91eb63d689fe84a3123c2dc8c8f04a23242436c2050aed1b066a38d3309da1b02390c721141d214612881548f73256c3dc89528e33351c69e8d4f0e31002644f8008909f0cfc2c047599c9a38d43ac8714815709a40554833991e22f4648472193b207ea314c72111c618a23a8ca0f11da0542014cbb70e6e00a40aa469f941e38ac71a884e8b5716ac1a64593912621b225dc2690aed0a6e46384ba8493231c4608850834f23045be875110660a6c34f81a70492164c6e441d19182231c0e8470f918e1c3a38bc8c70e2d1c7646388c10e3916863a88b7d0b41179e46385e68bab23042ea41f38ea22df441981f2890f2df43a884868bbb23042ee435b91820d6a135cb7d04d516965be87510b4912165be875109091646460875116fa20cc2c8459796fa165a25acb7d0ea212d23b4cb7d0ea21da21e1cb7d0ea20f0a147cb7d051d06465be819086eb1d441ba446d8ea22df423645bd8ea216f2005c7510016318463b44d591821d445be883309a90bc646382f0869b231c1a648f7918235ea47ac75118bd23ce3a88c5c91e323046be48ef828a147c20548ed86ee1a3c2bd48eb94221434533850491cf027c07a48e38d960c52144c1450a3e1002116c75111822df411685d511920a2238ac8c70b5a1c5246ec37118f102ae500813f038202ac10f465d8406197413846f5888e05c437a48db993631942d143f389420fcc50048d9812a282244bc89711ab1f2443445a78b4e08ba469c315062729d418948d192b622dc4a548cf81a223360578154805f01cc01787a69197126c18945bb828a16ea464c7dd1a8d231e50588c7141e3a544ed8e96918f3a541df8e96918335c43f48d728993322426448bf9422230c2aa47218c522a5c31642518e42094450248bd84ba09640aa48ad830a280a328c1390ca11d46629820518a91bae5028c7b190e1d42102ca070dd6081450248239c6a36e441148ab807e0d1c2204379807e0de23e5c1151c711f163e287cb02a1133e1d684ce91530b7432c4679941a0ae40cf4189831219e2453c5b9091d229650682b9114901160228a00914b147420448a385720c72450c5e90c1515d6505837d158e15d244ac1510e52161a445c3ef047509d65be827490a731bc64188529113026431448878a7e354a440c6db0dba054243fc2a304aa1cc213ac27503221ce45d2487d8d66159243dc3231572157a014c029005e0c6243cca0d02aa0adc16d43579ab60d5c6ae4875845e3264656487381560552411c8191c3d09b609c840081a7034c1c6406f870a01bc1c6422f906608ba0e8c8330b8632240e88c9d0b9632c42e8826d06b614fc2ef8d5300a635a42ff8d7d1046179a247c833091d21be419826c8b9320cc2e4486390660742116c83304590a26419828890c30eb450444bb9c56283c1498e390976181470f85e71c2e0f2472642bf94160afc0fd45198a261464414417b8a3205ea0b0c80102c1217e50888010aa5215e3a2873a90ab22ec07d46af993a132427486ae8b7714bc10c4447888e16ec0aa449d893a23541f1840090a70dc464c47a38b761e8a428c8331c56283c2ce8c99195a08bc69d8d4f1aca35ec6c68da31b7220641498e390c0a168c2dc848f0b8217542f4860b1c4238d4727848906060bc4358834d0a120ef4427ce491c960f2470b860c830f3904721892b030d213613486248f47111c3d1484b941a067c24588469093087c10d826901321892423c0a908111c163828a0e861f0a8c18747b7941e058c3db423582ca08d2122c245047e286a422c49b1419210e3e8870c82b72814120815b0469210619e8a39067120fe1b18a08907b12e402e833290771a3c2b24839941e12e416a483794221d942a944a189422802419ccbb04d232e20d9c1b3185630ca0c3ce41030e390a353c973141d18d631a86a6906311841c440b1843202c410d482f812a099410c8a63042d20b62fc85ec905702fc061838a81970344065838a85ab283c29d82d48d27284415286928cfb062433e482983ce078c50d482782aa0fbc04988259022204c40e80b8904736447268da71c7236f41eb81149043305c2cd8a01188e312435d8c290b29207e4ea80089017)))) (q (q (ReplayFast.packedGroup 6 0x1f363e68578944313040e68333143f29d419a4a1995a2252a09dca0902760e1a50bca0900ee04ec50a41af8b62280c6158c33035d1abe63686eb19121aba3b8c7bf0ee1018e0318069070d285603b806d070d1b0613482050aed0226500848d028a19140c180888b5f101c2d7467781ca19da236c2750b6230cc4ab8c6f08da1b04117426384c62802509ce4d0e2b122438a49ef835a1fc24bec6dd0a851da650281ff07de27ba235c48508d5159e63d876883ef27fc050897c8113159c500402b811200aa0f7cc3d187e280c0fb81ee88f71d14297809304d211ea0dcca0104d205140dc49fd8dd2154a4fdc2a308812606508880108b5237644188011301231e50889cb10bd18160f2805507010dd67168605141d08be13a85b11866255c2ca8375118e3194242822f11ba169a0c4c1890922120a423c53b05bd00ae0a2802a8803211c2004087829e249c177808693f30cdc06083328d4b1a9450547e183da1f84199425b8502096a4fbc16314090496449812493eb0d6c2ef49f3840a15da4f8c3b510cd094e1a0834704a517b64938692824b17b409249ef813a205226fc183069719140ef42578cfa053a129c25704a50a5e02e84de82cf24b414b834b02ce20cc45349ed84f214524f5c539077608f2089c16510f5023e1f7808f02a904364ff810d0225135e50886e909ad27a61f7811f0489279e412814f00b60b620f7c1ef02a9111602a8336888711142218a1a93cb065c43541eb83d6286a4f1c243043502a605482168b0f07b42c349dd91261442412c18d13b9096e0b281ce84af096c12b81548ceb281413c87528b1b081c33a41af835e1c4c4ab45898b1216345588a04902f205c720408f811e20924f0c11f00e91506030805d0a81277e0f687a106711d4e502853b02c608c2354ca050a761d4a1a8cc6d0d5223f2130c49106a106be2cd81af11e5031e3af8260817f02fc063884093bb062c0a749d7916e08a24eac7450aed26a664c886e930f261c506497f8942126c4bf89508d1306441ae8ba4864716045538322842714fc4d44037806e084a33bc6890cee18d2089c11302a927460d6897a8b1717e42c548b5941e22d4347855e917f284437489cd117d27266b485dc809b01344ff48f9971e27fc5d188f90e72271e45384e910fd270e0c88928938321fc2d284e9114d1bd60f081c0893b12744a443c78a4225341e386f491c70bdc47149bf8036111a4b4cd4709da25a24ddc2cd051b000c41941c9851a07224dcc7450e75013644e804c88d7169c235822e936b36e414e44998932075a4d9c6e31aa509be6dd829c81070834041417b84de05ea1e0cbb907822eda34dc0530d350a5e6a38d3d1a9e13b4496427384e60a5a4d8c03907f51e263c488fc935f2a1c282469d9c2a1a724d6c1910b2926a66a989a59ad223d24cfcd990bd126762918095043921f645d86e50cee1a2443e48578da6215a4b3ce211c6a393c2448303051a072448883bd1c92392c1828e150c1923c64588476918f3194636859d12cd21fe6328485114e23743b442a9841a0aa2340c9d70d01208e449886a84a721fc12987308553281413c82a88f47208c72446719c821e8c721432d865a27fa32ec9cf0dc10cb619680a105b91816149870f1c720c147268605118d058617581608b93081432e40f181d603c433842918b920a42431c8630521172e2e485ca85e3218c2e5428d85e20a32139c2f104e5177647885dc933723c46c948f591e236420d9c1b311e921be659886e91e73124479496192c2281a4ccc2050aed242e4b08a068e5f1cbc50348db92c2281a15fc53b057d076644781971126076419b4433803e10ca1f4c3e307d10d764858a0681f70f641ae40bd916a03ea018c0bd006121ee43d8a0e8b6f01844fe85b68d831b0446d48cf80ee233a2dcc03b020304040f2805100e9123e2dc848e880b101450646a19b321a82266ca050bf213324cbcdbd1b32369a161c2c3054d265613485769327283c3478720810f026c0434991830205fc0a747698ed2123a4c7c74f0e820cfa328c6511c8104364ff810d11cd26363e48948931708c4033823890a732642d346c18d82214a243cd991b4508be243822e9313224c435412b941e28144ec868d10f604ac2c6404d93fe17e450789d9009a15142f6866f10f61604346879704011fbe1e78523104d0cbe44787ee865b0cb419780f28d370f5c7158a0f141a38541e4869a930f0164144498586ea16722dcc5a506e216e24c1c059126126063df889310e10d36244834c92ff22bc5064567837e28bc2b341b5836a23ca410c82111e523de6b388f692171d7c4b046c188d63262116ca0318561aec11646b18d82242a284ce1f091238d41818e4905e21ac2204cbb902262eda1a6c303077a0bc4284828d069a0722201ca0d0812294420146d583ca01d2235c4e918f5115e36a848e85d3390472182e908b2115c2354851807e232a126cc8f19220934428435d82fe0d724bec27901e5238e01c83188e2f38e438b86051c3e385c1e488e292f71f2449c472f8ebe1cba131c1e304c525e61498e3892ef0114312421380c2084a36ac9150b7103ee36a80fa880b101454283fe92eb34cc6a384ed0ba925ae5018c2b0d761212494cc171402280c61586bb125125a66a7892c92cf236c1b88c9892cb13e426c821884b3) (q (ReplayFast.packedGroup 6 0x18d607c80ef028e051431a8a0c8e47280c256872293cf011431642fb85f61962295c2650a5500ce019814e8da3060c368477d8a5e1df24edc5770af2280c140805d039e061450043bf877e283c4ed8a0a93ab06cc3b58c1684230114108497f8e8a27ea325c64b14211da600a876888d711ac117410d8ca60432405c9e7140516be374880a88db06b42d743c3878611b2055c745015510d61e18434916727bc503465d90021972302c60514050b3e45982ce92cf25cc51040c7818e27fa42bc9d5140d098617a8260876312444bf417b876205ea1a6c9670699140e3af885686b328441ac8502947328442aa8ac90a8d1fc64a18a0681070d940414085817602122b9c80f0ae51f860cb87e08cfb1fc450342ff85fe19f20e3c1c71b5d28de4098093027513962728a10946b007400c81ee9467008c00f81ee94630a043af82308f7325cc3dc4a2f88c226ac46c805e898728340a2849b098500b6245802c945b0a746dd8d850bd128ae1a48176938327045044a29916213924fec9fd14211b1e50589d90d8d28960b9851a8eaf13044a7464b8eae192c567855290e7076c0138872867b0cec51d833c943f1f4c1304a19941202541c28389014e0324047469180260f443484759941a22dc3774233941a38543ac406980ee01a41194241856e100a0bec24103c205f20e3cdb10fee071a128c7f70bbe014c2ff8dbd07ae045471c8e4d0b5a09cc2d5842f1c9238d470f88191b72368c6c682510e311d6670f8758942f27fc10081690bde14f24fdc0ab06dd1dbe02283168b8f2824159876f019a171a321ca090572190a3acca0f1c560f243ac49c1855a0e124b2c05505a11e6e50381ad04e20a043af879a8efb024c10d4295941214a41cd877c84ef1244220410984ee042414a494d940e1d1444085768f231e44507402783b6009c0e749438a4a2ab413848a394322532445c25b10b329740ea4851840a1ba436f840f140921360208a00909712e402e8a1f10791f56386805d13fd1d0e4458a0489af284440084d7159e1d0a041c08b01051ec624588a28f230b1c41c42538546094c3c1c09312451dfe401832e8e7f36a42f280530bfe181c0e485ab09121c2e7268e39022a0f5c37bc4871b7d1bbe23085230aa90fd60cb83f514760cea1c8c19707222192370c28104f2281c39f82708d9b216442e8a1c8d3f0d1c42842cf8f060b3a24cc9c10932229a2b9c6ef0e150306060876e887b22c450641a7834e361221ac46d11f90dae505888f06d5004e0098a0086c336ec40c431f85660c7a0d5c3610355109650682b910950fc621a8a0a8353224c169409b8f7e1e7a009c2f509f2136404d8013124615cc1f884f70a9a153c1c2862f0352200450541a983fa21ac0cb82530f62280a009ca090ae610f424881a9011a024c009814f0072110418a862f068210922b9c47f035215cc34f82b314111a7e504808d0126004c0a784910072024c5018645037515ce04d84d909f215342a7892304a615cc01f84f909b2026c491847f07e213dc34f84b314051a7e50b858f019204ea2c7ca0302aa191404080788ae710f42488441141115960ad815505460b1c42044f58126285c49143f193fe0fc42598a0287e3159421e8a09140e0fc437986f10a410fc624887d31156026c0d484f91406060c4a3894307e212ec3978281140a1a7c3f78341056615cc471814f02da02344b281a309ea076a2b9c02100461efc4fd45658e1a282a1bcc4910032006c1bc44f58fa2051c0b2856509e902fe05f835f019a030c4204517812a017c12b443d8f7e1e7c4008a0a886709943bf43b7940619140aa815900f10dbe227815486a701b450b42578a2e095a192c15709bd026e04d83251002282a192ca09140e1b7c3a283530502280c0c189d5057228344a389ab0dc2219419289ff00ba0edc50543259126282a04dc2f51416280c2598183013618bc50386df09ee13645448745110601bc1a988bd050212441518473087a0a9c507409b81362004505409b90ce281c36f894713a9021604d808485972834246826d84da2832162c06f087906a627b84d909ce13e454481a9064a005c00a85170d9a0b0c165836f141620045078a070dbe280c0c186450866280c25989cb140e1b7c03c805d02ca0e0418482810af20b5c2c786f7058910ce4ff870d128e2752153c9ab054d0dbe50386df0d6a2752165ca0b002a005c28b86cd141e272c40082cb140e1b7c504806308660e7c039857306de27fc50387450f9910ce037862f00c6285450386df070e01ac3a2886b1406065c3ea8814864b0ab4504424b8866092c1278a1a854f20043c8421f940e1cf43ad8578835328241568a071412289404980170002005427b84d909ce13e42a6854f1512145c36682cb054e0b0c5058a0f1396109431788830b8e22f41518327064a094c248813f062a087c511826903520674398837b073a1bcc0d6857501461f02212c093012a026450186450306124422781bb02aa01144268424944b13dc26c84f90a9a153c51282ad141128961c2862f1246005c00a8517141620041298a24944f280c0c184b30c09289643581fd032e282c44989ff0f62280a511c25f043d278e13283ef011e04fc1e2469f89b213e400981370126278a1a6ce2b1c4238d434f8e4f0699211e4238a1093db280c259805d13d9) (ReplayFast.packedGroup 6 0x205c1818e1511be126c15c81770692238a553ca07134e280450187bb1b8a15dc21b86e10c3619344b2886b1c2a071c5514aa58aee09c43b084f095471ccc1814aa1901e13e427f8a03140e08145008a1f144a22b40c086550aee249c5098761153e283c3348a08953f22dc37689a309e222345054a9d944a281c3a284630f56282a512c20314092886501805d0972191a188c9ff0622270e50387db13850c464ff82050406281c502875f0af20c444498a0a9387281c10282710ebe270a41cca0f059220e2157ca0d002a0aba509ca0d0412249c157c2af113d22364468a20871f0e3c505472580ba0c2227dc1830046007c00d84ad076d103e132840e881b025420644f18e8213c451242478e4a091c50242e19a8e0b8226dc4fb09b604ea427c4c1095a24e220ec859039d105e20b841c8e3f0f6c1ac44d19a8e13b42e842e18dc60b8220ec41d06650e2e0f6884e85c3354c38f4237822a284a119c2e110f506de71585ff046501de037806d09a208da036c07700da0e2a0cac195036d28fe09f8a3e95370eb4537403b807603722c5c9cf0b1529de357896294b7296c5074805900a282429180ea88bb281450783db05a903ae22e8a8905bd038607580e114ed22fe2308523117d2a6600c8021104d01f6500807d0de9076e0ed8a02952f06b44a44a258e821d3c50e48b18f3a2252410ca25038d0b565018a0f09960b5406280668d9b1b346d743b394161e841d947938936280232fc19710c9173e50483650cbd16361f0858c84b3078409f82588b9b17342e788c91aa5187630e8ba30322208449488b08c3b18745d28191104224a4458461d836a22c44948275171e2a5c503875f040a15e439787930c3a2a640008031124d2a660d685d314152a5e1018a048b2b09d42ca49c3840628123c9ca01040a22b439781b5174a270c458474782c629c2323ca0302c61e4a107ca01191e1d1c107864691ff30cc4ab45618ac22832458c203194a23fa221c8b1118d09060108023003a283428e824085c3286c170891f0886283a2c1ca0f0afe2b442c14a95940e1d7c2bc416f8a4205bc334814e952722144344a9185ba04c432c4a8f990e3272481c409120529266c68a48951b21a443588030a411e7e3cf8ac70ee12a2e3df88688e771af451c46c992b61b22343c75b0e750fee1fd82608be731941b884b48ae70ab4343431193fe15cc2f9831094af30ac5018a01182e295a542c46111b20e12195c32b143a268c4d04a7d87c6130420b8580883f0f8c0b2841f0afd296e33783228a7b25cc3e489508a4f27fc293853d014628c2510c87710d524463e982f5127121ce53e8a0e83b7055c0f081da8d93213425086c880cf28140b180270d521d4c0338872877b288450843039a8e1b8c6a985cd0e3e0d6c47a8da70bca014c2ff8dbd07ae045471c8e4d09120c0c1398911077a392471a8e1f103236e452d8da295070f3c248837912660552540c2c9107929c65388a02824b27fc3af85f9024904b62fc8893025929fe502875f0bf204a253ec68d141e2474457857e94e312e40e746c9862629c2296c75f0d910d66508853b06b10ac629682b0858729f429042ab85560b0a53ec88114a129ee337887a859f05441da82ce94d336bc1ca8db08f7b0594534469b8f7a22f2222c2a30972111434d433985460b1c19c4a79897e08f253bc1ad131902e6504881301260d4c05c4a738942113a18dc341063513c63a684f094e31284426831494df282404a85231381269e4ac874f110a269c2ae4a6d94221bc44634a6b94221bcc4c04a6980c213040e745618ac22a942b14a5b9a76296a434c869158e219a533c7bf12b6228a532c89314a21eca531c729065d169e2d283710b4d02f635980bc94c31acc52fc6b50f6508ee11d84d306a5274e3098a4a8ec70acc45e400993a61d8c4b880088fcf1f9c508479589821e5252dc9691b19296602483848d9b1b346d84a578d7608ba4c6c9731319295604c813a8f3f1efc3cf4a538fd20cbc50541f183e2286a4c4c5db0c4918a61d680410a61120e24584b309050296400898880fb029403e81da815b279c3144097815a025c0ed4965940607944b24a518bb6174a41dc3771075293e28e84bd0572247c2054a4d940609845004a4b8fa2064a383c3db0e0d29266d18dbd148f36e41bac3d710320a7c1ba4a4589220bd44554a4385721a7a468c7bf11a11a2634489289483280424881e10375284e71c860114250c6e159831a846738e4119413d827a005c493851f0f1d28ee4ff889d018d12ae010802305ea0a8c16384ab1081076e50181db1476077251fc203078906a650585f913b206a2462c8c50f9e254251ec9ff0bf2224c3af854486470c8c50747e7916e1f9a51cc51b0006071a439c87302b20552383c4910e0d1a863508114859f1ca4167470785ea1c1a3f3c9ab147112c624882bd0da1129625284b114351c9e45684c10c091c2e508851d079a211a34dc72702a91a0e70a8da90bca1bdc34d45e79b1a36a42f280530bfe1c2c2f3406580ca2052118c68304611dbe3f3819306921dba1fec20507f928864e584e5155e154a4d7c819133f267c6dd43fd89fe154a12aca11135e1172120ca0d079a28340aa83fd0481049e09385788213095408449fb819203441ff49ef80c21a620efc27900ba077a325c53b0c95))) (q (ReplayFast.packedGroup 6 0x1d60f2805500e929de38f8c650d5d218e69d886289070f442414a6f8106053a52ecd3d094528de103813302a90a2624682888faf1f5c1114a2b941e10b454384309453058c0af8a05054a135c5054a2593fe224c3af882c815302bc054481f92e2207a0c7c18f1405113e50081830922113a497ce41125e390a4f0c9c9119217724bbc66d14051e0e121878291eb269447a88c99192353a1e9c48b0f62110431789768597053c1e982ca8f331f443cc431986820ad418c45939106164a41dc7d1107614824c9c205050209c2479c3e3079a264a13ac27511e630ac2ca482b8c8a27840aa441d883a280a065c0cb105610b24eac3bf0a7616024e3c74b1405270e29a85390e61267e4c2887510b2266e1b8876c92d3369c2f280530dee368c39f83d71c82390c2d1892b0e2f206451c8db88e1f27fc5d187390b2d1c164ab87130321168e14987170e1d0f7648a87130b450b261ee82c90e090ed61da85c0852f0a5c2a047f393b61fcc2bc49438b621baa107c53b0406083a49ec59512290ece5058803076524de447880310c91db663c891488032294200876c925319443008607039216ac2448e4d1c7238ac1e682da920f281463d837111fb320c4d44191832223cc61589ac85af166c49082d718291e5e2de87968f4b16842d885c30dd61e9247bca0904e214944a1820504d228da135c74f04d523d66b588f4911735ac4cd45dd9ad61772371cd691335173637185cc90df1b8c6aa453f8a7e1732431c53f1aa9218664d886e90b3326c47e483593aa31c2402c9d518e5002e4ea800a836706cc63845b1836631ca2d0c1b3001516762d0859c8b4716842d1459b8b4231ba13ac2750b35169e13a85b0832306442cd42d585aa2812092c1251415019e0338a0287870f0c2d347b9900a2842241c2f5090518d607286348ed300643b4446b878611aa099c18b02650cae1958a0a8e4b1c9450147959452284239ec01f1531110e2218a10825b04b450544fb915e1ee21fec4fb140503ae0758a10855f0044157413d87c60ff2007c00f02791bee449872910e11bb60da89d50f2a1bec39e89288d1327540da86ed194a218c4b187950d121bea3eec8090dad1e5e2e187968f4b258c431479794ee218a3cacc730dd51d3e0c885b08e7b06442818ba48df731cc63784c88da30f6c36841af994a0bc44ea800b0dda1bec2e18c7118ca06bc503875f11b506be5d28191035d1cae5028c7b06e22a3a38fca0518f213a454746fb98f6281400583710b891bb60058c730b851a1e0958a0c8d0b224c3d9467781fe0372321ca070ebe236a307c9d518ca002c63885c289bb123c4ba4485890a13722e0c88310d107560e684c11406075452e87948ae3280c140816511150ade15b89fb070d15ae34284448acf05c43284533812a148c02f450f84fe0eec53c405f840e017a270c3d90f4913764e38566899f0ae426744b793fe01740fb402b802a0034493802a807710cc132813f02aa03fc01d437d8e6e102426e81d682a7280c25c8163144209e402e8858826704cc0a983e70ae10da638f8a10865717e4449855886233614304899e85c31b4c39e868685af1aec501424992d21f74496423d9422147c1e68203108d083e29180eb00260f6c287416f925a23dc46485c082d30eec25b823c82c32a6c504412b94120eb4321412994122a6c493407d90c2270201aca03140e01f43e98a010252282c1018a050a020a0c504860f075a28f45378035124d04a610284ff09f21f241018a0500fa1d2c5068a01143e1f3c3e989c311661f6c4ff862304e200d43b08927141620044f28a9f1502283a03ecdc509f213fc2708205171e09d42d881b300160c445128a9d18ca081c1048c71140e32942e187bb140606bc357896305221efc3e48d331402187450f8e5500fa13fc500816114162e3c13a85b10366002c54e8c6518e2170c0d786af194a258c148820509fe13e45038a030f92134430e82e10bba1efc460899b0252283c4618a251b0a36346d485e514121bdc6e283d7053e203c37689a3134e273455083691402287c72a84ed1252351c6998c6d062201743dd820318f21f4c44682830bee05bc49e812b02d213fc27c8a07111a269c50788c309da28046a3820318f232946e2850104d2186c4358891067e16040f688350cca0fd46cc8db1124e0d04107824882d315e43b0833f0b0221ec3cb81650df605a43c68c91000607846cc81c7049105be4618aa5140d05862618a0880fb1f443e78521036222cc3ed82690e9e09c437085330ec219dc5058801111a05845048d85134628742788817141e38b40b78d99030200e403e864d14723854181420f8072083a094caa1101e13e427f8a03153a281c1028a01143e395430e8b8f04ea16c40d9800b18ca31c42e181af0d5e32944b18291062201741018a250a02138425c8a0b1b321a6444682830ad617dc5048d85013219a4261813b124e22dc32e89a3025238b45528a07134e22dc5058a090bee0a0c4078a010f921f4c49e893706561cac30d82d713ca241c222839f06f90cae25c805d140e1eec2bc837b13b61d840f48429067e0cac5158840825319744d18a0714021efc01c89a7111a34cc3e48a0300ba1eec6e28aa7127a24dc5548dc504d21cac30d864d025221ac70a8a3915452aa62bc837b0ec207940f48a1d038e) (q (ReplayFast.packedGroup 6 0x28040fd871f0b96174463c8a9d0d7613a472a82a7017a3a0c60b89ad1242320c4d4888713920b4c3d580bd0a42276415388af0ebe27fc14080610a3a215c08b81ad0f3a22c447488e112a213040ea8571083e160c213850c85a7215c08b8ca50f12361446087151b1a0b4c120817685a7371434141d1941e38b425c84c70d3225940e38857022e1acc652810b182e3a0c4d689210482212c2118413065239046c28e1503a10a760e38db88537283c4ec833f0f3a1604136c58302ca07520e8cdc503a109060cb87b283f71d7c4ff87ab0ec21d6c38186fd0e12054c50780bd0a42283c4578869152621dc345887b0b0625b42fd857d1439066e0a480290336282c3f2897b022e1acc394832e83430ae428e806e8337282c0a48e5500c20a045008a05100e38ac0148a0f07920a9c7418c7b0d76275c615874f18661c1460b89ad1242320c42b8aa31182351c00588050b8634cc4a185cb09da17446528963136634ec4f086e3022e1acc3948d991b4e17940cd8e151b8a179a0cdc0610502282c0148a051412280454e8807141e0a9c741850b029239546cc82b909362a3c6c281c71b1a36f46d18db9053a0a7c14d8dc5103100a60148a0d0292282c0cd83e3079a283c0d0888f11e61c8407087a10e521bfa0d0ca0d03360f64500802914161eac50487450606282c0148a0d03360f3450789d907c6280454e849b0f561d843ad875f1412147415c828100c2215c08b86b30fb606b42db872910d22a4c3ce88b10b7e2a3c44686cb050e01bc3eb800506fe055453e81d283372834504851d0572280424d826d0052282c3d587450606280454e80290ebe282c03081fb1412283424d84bd0a3a0ae4201875f13fe0a041208367098e078c32281a1082201bc0cd850f05a507ee0fd8a0e86070d9415282dd0cb2118c365886885a70e9421c41fb9412283424d84bd028e1eac28e82b9006e01c40d586cb10d21f6c41d41ab941a126c504851d05721a7c03784008053283423a83d91856002c4eb874f18661c1440285c31a66250c2e58c7b140a282415c8d851c2e052472a8d990502018450086bb09362a7428581ab14a61fa427e8365054a351c7418dc505ba00e426784ed151e0c645c785d1038e3294014835b0bbe305c4b1843500a6123c443871c83570a045008a0500c22a742858a0d0d7611d41e68c2b0016275c3a78c330e0a20142e18d331286172c63d8d85029239545058857022e1acc6528c170e52258c4d6853f12420d6c6418aa31a7623d431388571856275c60b89ad140a31ec50086bb0e9e30cc382892119062a8c4a18ca512c6045c50586b30e522a745068475079a283c1f18a090a3a0ae470b81491caa0a0427584ff13960b4c01b80710606223c0d581fa86070a0450280610a16126c1e68e2b1856002c4eb874f18661c1440285c31a66250c2e58a090a3a0ae46c28d99151e071c6e283031c82194446780631029189e741832f1b3238ac5078d851c2e282c4608d8d1b8a25a2091c1230c5a189c04c83ae88eb2814500828100c218dc3a28a0d1412126c07d8a0b10ae045c35987290ef60d9415282dd0cb2133c3658869104611d23bdca0b141a282424d88570d66045c394851d057223ac4e582d313fe2a3c2144637900e283a23ac7db006e2622169c6b31416045c394863b0c6e294416981ac88532834504851d0572018431e803700e21004037809f00e60e5c098434993661c5212dcdaf073a36c20bccd3b11e905de3af89ff098e10a4425414994160a04030814908fa11d4237847f08ca15342a781cf04b60b440e98857022e1acc4a2893b128e25043948a0110d22a4c504886503c607a40f386cb0fc20764398834906860a8c0bc851307361de40bb82d90a6a093c1194177940a1d6c3d582c1112a05dc15d891700de0c54507803914511de650684bd03461de2128c25b0af505263368aa70906385403084b304b60bd42768d471b0a1ec46998d99141630ac4eb874f18661c1440282811b8a29341f183db07ca0f9c5078e2b07920a9c7418857022e1acc4a389410e5232943448a01182e2a4c43d888d10ca174435d89ad1236245c48e8919032e18ec0a4835b1242075c50e804313fe1dec264875b05de258c5028c7b171e221c1e185a5134a369c1284aa794161dfc19787ff035a215a3d8c48314191e9e3ff81ac83e336bc6d88821073a0e540f8402d94120ae410887b1005a01bc3d34a8792422a1a552c92113091c061cc81ee8dff1bfc38085588947128c0b749e798da23f2316c1230c59275e5d2863d174522ce02089e6900f058c25c841c82171d144d587dd13ae201c4594037821600da47ac86f11e92a8e6528710954312b42b8412f8bfe04ba2f3cd850bcd1ed639b8154842713b410942cb92e61ed208dca0d05720bec1654037823600da54fc3d904d918b608d862c953b061442b4a9b85ba0c6a108ca09057214741c64037806e084254cc18306110e1650482b90a3a0e12210c4210852107215bc2b714111a9650283ef0d492a3e47d81e50d3d115e5028c7b06e2115a38bc7171c3d1c5627689a486a30dc41a8412f825e1c52543cc830e230dc443a423787ae08da1c3cc65133d0c46188881886bf02543884071871a0d7c1c380990d961d14312406580e20192540c6b3129529e63e9819710c907963e9862f10cd) (ReplayFast.packedGroup 6 0x1fac43286cb0e5216cc50481390966283c1408a01153215c43228171034228344578a7a805b13b46998029194a275c3a78c2b18661c14369894312c6351c4438d85134a1e9429f89c91b32369c2f28a0b1412283c01683c90502018409a8a050966145417a86df1d06284463d86dd0db6371429088690d96280435d818309222a6451381db1266071c322824d1b7a0f5c14f811b1c2a04540db88191b72368c6c688c110ea320c49089ad182d04e617a89330d85046e50482fb054a0682016c13500521b7c36e86db1422282c50683d11412147421282f50a4221a4365802d06ca0d8c08d8a00826b282c01486d3026a28141408061100e280209ac13500521b74507872d0db6101c4b9894912720f8c45184a10dbe2834508886914a6282436584bd042a0e1209aca0f00521b7c508872d0dba1b6c06c8521114621a425086cb1412280409a83e3115e0ddc25e88a5141a05ac09c83f707f20a940e8413594021aec01480d909da351c65289d70e9e30ac61987050da6250c4b18d33110e1b6c36e852110d236144d28a090f4a13444e486cb1b8a38ac5078e550dbe3a0c63d8a050e5a0a040308949098210740ab81350792305c4d6892119062a8c4608d8d1b521bdc39f85e507ae385414f85a3148620640e38db91b32368a09ac6d3140a0a04030872d0db61b742908949098210740ae81570ae213b46a38ca513ae1d3c6158c330e0a250c4b18d33110e36144d28a090f4a13444e48a0f114612846e28e550dbe3a0c5088a0d1c2e0ae4521851d038e1784029813502d60a940d086a1125104d636d86dd0a4221a450786d3140a081403087b3110218ec3ce88b113fe16dc2df82870fae001409a81550b06027c1df8065072d07460d5838c836336144d241a3925a222a014c02901b2282a0a4c8830f7e1bea097c421107903663df85c0806f11fc16c40298052282c5088037139e1d143d5885f0362045c2bb40378052282c0308a05050226045078807140100a60148a0b065e1dfc3ff81ad10ad00a62768d47006e1d7c4ff81491caa34cc6cc8a0b1856002c4eb874f18661c1440285c3050201846e280290216280474186bb153a04bc01b8a0b0f5600a45008a9d017a14844348a9310ee036442b412f941e054c53884b902b21c7c23881c70b9617446528c1712c626b46c2888712420d6c4d287890bbe369c4608a4881b322bc3af89ff0ec21d6c1408117035a09040bb829a805300dc3af89ff0052282c140806114022a7406c8a01153a00dc50587ab0ebe1d843ad828113b2215c08b86b3035a1f6c2db83770e5209043ce88b1152616fc4468177050e088c1bf83230f7a15fa06cca0f14e212e41b384711412056450683cd09361eac4ff87450a3a229443c843b0826212c0cb80d9077220a41d581a108c61faa038c413109500de0a48a0b05020184502803700e204bc507816302262804260841c825f01c401b8149141625cc0894123830a0f2440380771c5604ba089c32f0efe1ffc4e84071940a0a040308071141e201c50040778a16201c4578daf1b621fdc51c81c70732191448e872702260772038c4ed1a8e30ac00589d70e9e30cc38288050b8634cc4a185cb0ba2280435d8c17135a24844838887139231ec6418061050228144038e2b006e01c470a81491caa36645058dc5054e2a746c28e830a1626944b48d8d15462302038c0610502281403b8a0101f600dc0a48e55141637141538a9d14123a0c15c80710fa60b7443486cb0b9d01c62768d471a66275c3a78c2b18661c144a18a010d76305c4d68921120e221c6c289a5001620142e185cb0ba227246cc8da70bca28241408a0500c2142c63d8c83100e38ac24d88ab038e36f41eb829f0b4620646dc8da31b1a2a8c4604037940a0a04030807700e200da03bca0f100e2802038ca0b0f921d1419789370ffe06b42bb4037941228141408061006e38ac4038a00806f00a4500803709de130a01bc281140228140308029153a142c35d8d471856002c4eb874f18661c1440285c31a66250c2e584ed0ba236141ad8a0d0a3a0ae40a48e551b32282c3a28c17135a24844838887134a369c2f281fb05022814030850b141a03ec24d851d0572385c31e803700e2371402981230fa60bcc53a82f705ba21a432d80a10d960ebc03b8a43119601240aa832d13f6068c16841238c7a00dc506849b0a3a385c3a286291156048c0e381d109e6200421441d185d236f40e841fb93fe18cc11b87d314ea21a436583af03f6232a11bc739141a126c28e82b91c2e31ec5028d99141618a45c780ad1b8a0f0c04c88c1075e36340528e8312d107ee04c88b283a33a0c11b419b9b4e1bdc6d185df148d00a65058a090052215c08b86b30e520cba085c9ab0cb900a60a4802903361d8450587ab14022a7435d84ed1a8e1d7c4ff875b1caa34cc6cc8c2b0016275c3a78c330e0a20142e1828100c207ec38f85cb0ba207443f48dc5111a215c08b86b30fb606b422a8241194a042c60b8a931b0a258c74189ad06b6221c49089a50f12369c46085e51b1a1bdc6d1829b02ee12e434c837512ca0a720e8c1490052066c50587ab14022a7435d84ed1a8e1d7c4ff84e91caa34cc6cc8c2b13ae1d3c6198705100a002c140806103a2351c2768c2b0016275c3a78c330e0a20142e18d33141600a40cd81490f56))))) (q (q (q (ReplayFast.packedGroup 6 0x25cc7418d471402305c0da86ed09da1aec2e88139006e280449c88a301fe2814505832904f207540ae82fb10d218bc3648121141104e65d189ad00ee24845048d85110e320c169835b134a385439f8d8d15462302090c0830f0103fe50086d31416048401b80ff182e1dac0da85b10d6a1acc500818518561aec50586d302163a0c69981af027208dc4ff8ba51b0a351c51089ad09da174438f892106b60fdc652878913fe34cc72a8a0b00ba12e46e2837f10ae2a743d5890b0d6a1a646c28281046e09040bc847102ee23040e38d991b1a066a090c13913fe283c05e88af10ae1eac48585210f7606b4140876110d22a4c43b829a81ff280436980371416057c50086d3006e282c3a287ab13722a741708995026a1d8407f8521024221520afca0f017a1d1401687ab13722a7417089950a421d8407f412182ca131a07fc7ab152621a431088770c3e292c22a894b12aa0fcc3a68121028e26dc37c403794160ca407f8639006e283c25683db1402060c02e817b140203fc02e82f5006e283c2488041095a282c0af8947128a1acc35a87290dae21943d781ad0fc21fb20bdca0502c614ec13c87911072196c126415f8da6215a07fca0b065227fc01b8a0f095a282c1ed8a010306100c3f882810ebe0b54502820d041620e440540f7940a1d1c033805b0cb50246140845c806f282c0918a11012200dc50080f7012228040a9803681ef281405e8a090da6010402e82f50966282c1d686690e8a0c6c54a867d0fe615e41fe89470d6a057c14080ff0e520bbc32f80f6806f282c0918a1101220bd425989ff1402060c02082a708061fc4140875f140a00dc02d8a09140a0eb4334831b0cb6019a048ca01012228140bd818304a102460bd8a0b0246284450082630a9e1534504827900ba18e402082f509660eb43d4831b04ee0ed41568345068605740ee84df105202441cd824a84c728040bd8a0b024628441728083141105ee50589ff083e282c0918a11140205ec2a7854d15121d14208417b8e8a282c4ff84031412282c0918a11140205ec0c184910082098c17a8277138627fc44985770db61b7429087eb0615107e09c8a04882327fc50581231422100c44984910082060c17a85771332282436d86dd04ee14843f5826313861cc428982de8807224c35989470d6a1ca443244018bee15621fdc09d0e8509465058a0f13b21b4c3a2885712c21eac3a48941035a12cc02e879d04a104e6449875f0a061eac09c8a5e87f32a7c50643f7940a31e427488fc8197281429d81630cb61d4c16a80670c9e011c06541f7897201543028807050207da1ecc05b100d0b0e3e782c283bf14e428741dd8966060c0ee815d03bd0ed604183ad057a15cc0a743b38dc6232444543979772198c5db438d902e24bc50e437f8db61acc42b43778b9e227a1bac3cd0572126c28e878686cf0a8c03a8154849334f46a782488697061413842479922091c647433f804600841ab432d8032006c1ab432994221b7c3f341299412081c1528128864b17ac2ec897c82f7127c0bd430387b612c217dc18100610ba628d881a85cb18e41fd42d380820eb415c862914ea232a153c3db04c106de0db8c82853b27642fb83b2850f0184260841c849b262c1a542378e520cba111c2e510cd08560b78d8c83f730cc38241f7830a1fc2016ca0b01b200b20eec08304ad074663d8a87140906de2cd8713124106ae3a7894300ee1aec60a859b120d063e07d81f7029d045e1028578805b282c08b802d10061ffc0d6402d805a0cbc50541238dbe0a9a08bc0290fe100b6014802d11b62812016c02d05ea282c2598a0f00521d14030813911b615e43f881fb040a1b7408b818f128a25040d681cf0f661e740b28197112615ec02189ff077e0194473411b864a0552016ca0f024600b408d8a0a8247284436f89811415046e0148139111e1dfc3d981170fe101de4908906805b00a40918745005204e450581fb09da351c6998a0f00c228246c2802d14023a0c08d8a0d1c2a01dc5078a0b1402046c5068e15005a3a0c6c28a09005204e42768d471a6606ac44987b3022e1fc2091c90b140901de35d8d99141639546e286dd0bb61eac40185f5137219545d28077182e06d43a78c2b0b62250c2d089ad0b86172c49085d1120e0d6c44385df134a014c6d381228357283c01481391856002c60b876b036a16c42e18a0b0d761d140fd8d991caa37140308ba5135a248426485cb0ba20d6c3f8818500ee177c02981231b4e26944438ca512c5046e5048745005204e40fd80fb02361d141b282a505ba05ac32c86cb0d56077208dc0290e8a046c36e85788237046c50482b90a3a00a409c852110d21b2c521806f042222bc29080610fe206dc08b8185035a065c449850b116227fc0aa88e90186259c462411b805204e408d889303a21ecc08b87f0823700a43a2811b0dba15e208dca0905721474014813900c2148443486cb148601bc10881ab07c6046c3f841fb84f219ac3f889ff0dba045c34241dd910215e20e8c6dd14a106de3d981170fe104e636d86b31371046e08b8185035a16dc28588b10b7e055414380050fad00b601487450dbe15e2014c061050200a43698a05026a00b416c8183140100b6014802d0dba1b6c1da8a0a805b282c09a802d0fc61f7c3f280290dbe284436d806110d2) (q (ReplayFast.packedGroup 6 0x2e3c2d38c65036637146cc84ed1412361415c8ca51402305c0a286bb0322067c06c8c6d0d5e1e5c72a8d3312c61744443835b134a0fdc6c688c1133e30ac2ca413d98ca26141f640f3840a080c22d402f94122e3c2d38c65036603cc3958573194a258c14884d1005e395450189ff140a09e41b88c7b00ba2e947158d47141a14bc09e87d305ee0bcc1c881ff185636140fd835b18da320c43a8349140205142338a0b141a126c6c282f70572371470b80d91002230454781e51b1a19441bb8426827b282c506852f0572281c50788c3140603cc50289cb01b2200450081450d76126c2618a8f07fe04f41218187182e06e40cb859b00f6231a0dcc02f141e272c400813d01b2329472a8a0313fe03cc50282791c56385c6cc81cb079613ac0dc8d8483970a8c0aa80c5067906e65c785a718ca06cc395857312c60a442688d47140a0dc463d8ba5032231b46418875136614346998d3b11820ecc1da89ff1b1a368c1f9828b0bfe0c2c0e482fb091239343e589b504de0dfc2f4828f0ab100be0798a03141e28044618a07141a160401781970722282c3e88a6d14d61eca017ca07141a12cc17a89ff140a09e402e834f13f20d1c08d801f013e03d4017806b141214bc0dc87fd0d6a1acc4a38222837305141f7811b08f6090c102857681e7280c5078a01140e03cc50586e9130103ce506814513fe017428f82af0b06166c0798181030a264450986e1086e011c10c40f3941a147c24d86e9028a27fc02e80f3050215e433d81bf0372072c01c8a130f1e1fe44bf8335056a031420240f38b06283428f849b028a27fc02e8a090572130c20284fd09fe119c04b863f0546055447182a7011a227a023c047009203ca2cdc2af141a147c24d8197141620045048a79057204c41fc86590b9e053a2c1c0d91415160617a8690873b36bc6d88a69038e0e740e984bf0231119e23387c701e915fe50d84a903b115ce0d9831e837f09a40df4567974a15cc4ff41878ace061a2bec205040613322b9c1030ad313b42ea455988ae25d22a0cb8f0e1d14de506852f0ccd143627689c8820731945c78595122a040a1f6c9a9133621820c3ce41030e0fb4121c2430ef91266204848482071264081850c880f1b9c20344499c4210421bfc409072e2082146ce4d07921122124cd991b0a2824351837f1b5e36c46d183991b1a0924096c8a7051a04b2212c2930849145608a8603079238b2240c3050901122e5068a090572122c12083d10a5e21a43f586cb058a173c15e450f90020cba166c99f10ea165c2048832825b229c28682cd025a2e921a6c6030699143663288a71206121201bc037140d108e71a81c91c9e108a1deca111002230c1de44019416273c20044f185f60722277c2810a811386449882c89bf1d9c44c881e88eb11d413a44cf9caa12220f8cd3302f207c20d4ca0b0ffe06a2263c56910421e8a25ece150d71116650781630a76132c21588cc83eb25144a0857a83d7071c0fa81ea889338b45078e4d1c9e390472186bd1c6a112438b4037806e1d2c50644358ec21a020f8c8c103e10fde21a8e411c8611641da80531b460fcc1eb87cb0c0610d41728e43039224ac16d8a3907ed12c625c8698884f366421344258616109223ac71311fd117616d81c883e3363421a41eb83e2000c0f54435876a368c02983f3086910ee339852082f70644389817a886b17fc1eb88ec8853180c08a83051c550fde40d84891c3e1ab21cace1f07ed07ae6d78db1038e0e741ca81ea884f0ed46d1805306fe17fc1eb830b0f9610960e48e4d0847122417d41759b7205d220fc60d1c950a4e149860088230a4c71d4115822a18021fbc1151c750fce6d48dbe876b369c2f1437f9b4e36fa1afc5a10b890d162de85c4863f16842e1400b8016170a185ce810c0d0bee74085aa85cb3a0c30342e19d0616b216dce830b550b4e04c85428197032c507429b91720a6a08cc11914050b2645784f081ef12e407b42b791ee281a0fbc1f714050546458815085531fcc50342a7856e2832144c5ed142102e640e8811017106860d08a0882171b64085427f85122832135c35f1411098e4038a0284a320043dc424d801a1da2125c37f140d08c61188a048483138450642378592283a099c207026507762ce82750b35066e03782da82f709ac4ab4177915e25544b6895082d30d6c2f0415f941e0f7c41c415d85021fc209cc341063d00de01b80d91415048629b827f02d10406201872e81ff28140b182a8806f048435a8a0b0d6600dc44987b30dba294201bca0b006e03fc09086b30d6a28045048139141e048c74183c91c56361460b876b036a16c437586bb185631ec5028e55174a26b449080771906040469981af0a7e0d6c50082d31c2a13b46e287c91a8e221c4d2815f0e7d040601b81211402061407f8a0513fe09e40ed8a0914160ca404182fb00ba1acc35a8139141e22bc1d680410e52219443481970f5a028c04f861f054625f408081ad02aa0004159814f0d9205740ea895082bf2a8c3584139941628140a989ff11261ecc36e8a50826b283c3278839029d048609087cf0fa22532090cc2b01fe31ec50280371416395469981af1b8a24e4090803701fe2814505832902c614ec3a2886910da1864500813502a6281209ac9ff1126149c09a85248243283c71583c90246) (ReplayFast.packedGroup 6 0x2e3c2d38c65036606d453b8c6d182e30ac2ca813d0c3a32943cb85cd140a1eec71687c9141610d46c2835b0cd212e402e8927132205ac34c879f14c6371449b8869152634cc07c887d0d9621dc0bc879b14720e341bb899700a107c65058d9902cd056e36e87b280af34cc46080570fee11ea02bcd33118207c423d8e1506ea071a028c3d7053e0a542ff81a10a25010e5c785a7140630ac23a85b100ae281c5058745194a009c5048e2d141e280460b86890d76165449084c912c6010c02b8a0b1412283c529815b140a0b345038a0b00a21acc35a8a62859b2834385820501d1010e6a384d109da054c25c805d1b3228143c486d3136627246e280d90f56092c4858857153a1f6c154886905021ad423884730d961ecc0e38197109607b4209841b059a280c25c82d11b0a2304699845508f6395423e854f08ca010c44a833705760d0c18a8519007228a403742cd908a2292028ca0f1406056c502816304f2009c29d80ff1402015c505832f01d21f241258729040a213c0b586a913161074327805108b1056e02b8a0714161b4c074ca070efe0cbc3d388568067281429d80ff0cea12e40ad858d132215940748032852b111c2ff82e503920b6c2448e4d0f96385415c849b12b907c614a89bf03e10ade4418a8a852b34cc46081f10e7611ea087c10f092e286a146c025056d015e5008a031416009c50485231c5a283c1fe8a031416009c5048523005e38b45078a530efe0cbc3e487ff00ae12e40a98c79140e0a3406c81ad089e0bd42a7854d08ca11fc43486cb12660edc04982b7052a04ec140839310521c92146ce5518ca280c5c785a7185611d46368c83065e1ffc6c287c90efe371435d81b30d5e00bc5038ca50652036421a81ad13a21e5c4b182cd182e2e946998869152619f44b7853f02f2040c69d88770e821854271835b06ee128c3668bb91b1a08b414640579406148c50280ff0406211c10783df0c9e264402b86470982274450343fd8cd2054c6cc8a0518f2059c72a84ab0a9e1534232847f07fa024c012813b06a60e6c1c9892310522424493416798ca280c5c785a7185611d46368c8309da351c6e286bb03661abc0178ca501b21e5c4b18c171a6617442ca84eb02ce221c1c386e313920ddc6c2847b1b1a36bc6d8840710b60e641eb89bb053e229c25e841192ea109a146c4070c120a32169c16d0bee200c373814f05a62702194ca07035a22743af85f912be149407285b508da184432442d9804e283c2868706804f2e3c2d3832918ca15cc0d9802f140e282c5088e2d1b8a135c4008a0518f61cac1b8855913fe2e8c39c84c5112605ec6998d85026231b42e58c83120e14fc1ad850910a605e41bb856b065e23046c684070822283c5018a11100212e426b8a050c96130c0b18a090e1a1f4c262840312ee08dc32b802705b2016c0ff86a50856117c49944119caa10442138975194a229a2b5ca11100201ea2acca0b065200bc50384d7140a283c0a98a008a9728444d189c50a95056e0ad856a885b10b406883828a930b0443b887086530ca45078a010a6e2822194ca0b0652281a277ca0309721a6427784728857283c50281631422130c325842b0d4905ee0bd8a0287fb280450183fd089e0552296c8b711a2256c3df888308b61acc1114435913610d208bc281022d13ae5018c2b09d50f663fb881a826b280c50783d9026914360c18a02897b25e430184bd0a19144e34e850d85ca122422e45099856280c4ff873907f512f67268e4f0903120425e44eb8d7624f223dc17906ee363423d44c3942213ac2a9426d84da0c8a212c22d084d10461eb84c3053e120470a841088472e9408144119c3e1044212851507920c2c716842282fb055c0be450384f2046a275cacf0a91130e1eb829f12f2109224ccba513fe28d424c449d9b0a109a245c6d30e361a3429643a394161b7c40483a30fba1a5c4ff80a30ce903ae289853501d5121e0d6850288f71a8c6d1828d87ae0a7c14643598c9e0d62146c81b12f2180c17281c905b61224726828d08cf120470a445b8d6a1f0c4a544278c1226ba203c48707e50dde6cc83b482fb04fc0be404d941e22bc4b9804c859b2e944ff8c65171e0b344cf837710e90ffe4ff88930d290fde39d860a8397368c1f9826f039500be01783f714220ffa202c6e5080d0ffe5038a01141628340a2851f01b20cbc44787c90ffe200c504848b035a0ae429b86a709390fee5c78ba30a820f721fbc02f0a1e282a1d9c58b14090dde1bb85968213078c12f810886ef091c48043618032006c222434f940a0fec0aa402f805e282429b8a0080670b7401943398672055219aca070c821ba43af82418caa0702017ca07048228040178a0f1412130c50583e314222004449807b118d0ad609889328483280c50086bb141a051428f84ed005e38ac5078d471c2e2e3c2d38c65036628246c286791caa32941208a0b1b32305c13a8c6d0d5e1e5c4b185d106b637141478d33110e26941fb8d8d1182267c6158594848300bc5008a09141a126c15c82411416131440088930262173c4548986855f08fc51142a78dd21cba147c8930ee1072e3e58e4d06c214220b3cd4710b21afc0b3402f805e282a0dcc03f00e9067e24d8145007e18fc3268187830a10da017ca0d005e284428f8ba51c56283c6a38a031c2e))) (q (ReplayFast.packedGroup 6 0x69a0a4c95b029109ce0968c7b008627fc39c8ba31c5a2e3c6e280d907ae34cc2128392834f371406c8d3312ea361410a8427059a101c1eb829f072505be505816f1402281c01384f31002010c4ff8893025a28145078a0302be1e4403d834b141105be02189ff11ba13b40968a0506e22e3c0218ba313fe1ce45018c7b185615040db8c650336214c6998ca5114e29742d3817b0b621bac4d4886302de0c7c14885cd005e38b46e2850f1a8e25d46c28249084e0b345008c17080e1aec1eb829f12f2180c1398d99034d0d2e50184b9140a080c0b1853b07ba0d2c4c882810796107402a834e87bb280c25c8a05040603dc30282810cf61fba0dbc17b036d0f661698e4905ca07221dac2e505a60722096c12d008627fc50386e914160ed451e427386520d6c169827305ca3924233841e86b339241ac42cd9b320b321e2c5210fd50ed65038893152a1cbc30a86b3151904b6096804313fe281c3af8a0b0bf2100c44985250e5e0bb43728a8c870f05e46c240578936068402b435d80a60f5c1c3412d89da2e3c2d3804313fe1ce45d1817b0b6238b45038ca506ba1d7c632802f0d5e1e5c5008c1712c6295c2e68a0b1b32371406c812d147a3614699865314060e340bc8a5d054e24342038da307ae0a7c1c9881b0a3605cc0dc43a387ae109c1c9414988b61efc540814883731fdc41082a303710e365018c2b07190e4e4bc860305b2072416d834d09020d6a1c6c6bb10fd0e1e3e5811506ef0b841a6845c83e7368c1f983d70f96145416c827305b60d341ad867107b21ae20a6c46b090a34f40f9414b829605342a442b18756099c15843758b4e11d450141fb94061d3c0fd435b9c9e133a1acce4f085d0b8672682e0869b393426743299c4238d2185ce1f0c550c0e69e886e85cb395448942d99caa0b9216bce5506150b4e72a85a885a327241da42cd8bba0ed2153c35b07690a764e485e0852b2484264416f82de222a126c16f1b1d09264968d8e848f0a0439a40cb8196280a081c10311f107e64af8a06833f067c50040f781ee280a0f8c3c5109106ae0bd81aa83972764245419b87f6280a0b3c4b1140504b627089fe82430f74501410b853a282a07fc021049901c60bd8c2b0b2e0b5c50189850e260772021c043140a283c0a98a0080af0ae4521895c8087009c07f8a0f00860f6c5264043941e010c50184b9140e1ba4504802700ae282c085874504961eac506879313b607e423183cd114a0e4403840578086280c5c785a7185611d42d88a0f140e28040a98a77063e32944b182910d76305c2ca892118f212e402e802701fe048472a8a090cd238b4632802f070e148c2c689150b9a282c40089cf1b0a0d6c0b383650a02294c1528dc50a5a0b744c88d4700ae00e425883491b1a0ddc12483d7053e04b41d5813104a60762096cd990cb20c6c70a812d0f9625d430184270bd20d341fb81ca82cf010c5018b8f0b4e30ac23a85b1141e281c500815314ee0c7c65289630522305c2ca86bb12420e1c2e68027005e28242c68a0b1b0a0d6c4e78801134e31e463289150dd21eec72a866901fe38b46e2850f0a5a351c02b8d33069236646c6837704920f5c14f8167006a0824493886510ce1c3416e80390e661b2c2b385310bfe17a470a81ca82cf280c5078043004e28242c68a0b0cd2143c400888d005e22dc374813d0cba148c25c805d09ea059c2918a030dd222b41a58991086e1d842b8816d011a08643a686350a421ada0b3c4b10546066c3e987d10f9e059c19c80ef0f35066e02188011412283c013888d0a1e22dc374813d0cba148c1c8886510ce111444886cb03e21d3435b413d934627144d040ff941e04f45078a030972009c07f804309f2281c1d187450dbe282450584f309ee1364085896108c62834500828110d20ae424d8a9d08e21b2c0cd413d940a054c50040ff941e091c50780ff140612e402e8043004e00bc45b8a091416281c27c84f709b22004500858d027a1acc35a88ad096213d4151816703ca07c209ecb8f141e010c013801301fe282c5018a071002273c2768d851a8e32942d38c65036630ac23a86af12c603646998887134a280435d8c6d182e16541c3815318f2245412487970ba20d6c1bb8dc507ae0a7c02b8d8d1b3212e402e8e551c5a0a9c3708ba50ace107421385e902b225e41a6860b06fe04f2123ca0502a628020f8c7d305ee0b7453c82d30b9e212c0d682bb0b0d059e400884103b207b420087b2827b28e412381a681ff010c2878a0a81f31ca444787c510c9010e5048043140214dc5074057971e09d46328c6d0b2a0e1c46087190f7e164c2114051910a25642ae40439412283c07c80510086366407f84ed1a8e32945c785a7140630ac23a85b1063e281c50580d91a660bc42e88dc5141e12e43a280271c5a1b4c485867d0552280460b8281115a058c6c282d90d7616544b2871f06b6395449089630f12015a07fca0502a6280207cca031416014450380431412009c507832f01d2092c39482050da605ac50280ff06b101460138a0900a2294c5058d9906ca28045018a09141e010c0138e2d02a616341818a0518f239540b340519412283c02180270a4638b412a8207040608245028c79140628041818e5503e2283c01380431412148c12a82070412281c501820514020c0c72a86bb0406) (q (ReplayFast.packedGroup 6 0x1502028cb8f18560dd2024c3cb02fa247c4ea4047940e282c02880490122280c3d58a0d004e0ef4500849b14120ae428e83f9015a1acc35a81ad00021e740238729004e224c363404793fe072c02e82b710d21ecc3178197017a00e4152814f008e0eba056ca0700921d1433e40918f561d1423140499402014470b8a0d1416281c02486b30d6a280c6158c17036a1aec6e282b714c6361405686df0dba1ecc652889313fe2e946cc8090815b009c1de8a050d661ad4504851d0572280c07d872914ca27fc02e80ad05ee0bcc16e8a7903ca0a9452c818e815b280c35a86b314ca27fc02e88ad140a1d1433581db14120adc01383bd01f61ca424d81410c5e21a43ed85db12fa028c15c80ad0c5e08e431281970f9a011418c810c80930144506849b140a282c01383bd140e1d1443682b710ae1b7c36d86dd0a4221a43178a09057214741fc8a03017a00e415282c50e160ebc024802d0f320b643d94141941219641528076817b0ae424d815a80ef282415c81a1117901465038a0b004e22bc028807713b21eac05e80f10396148450081410d6a06b439481510f3a23a4470826d118a07342108967032e21920a0ca0700ee1d1433e4077940205045c785a706b631ec5028027140e282c09181930d661ad45018c2b182e06d435d8595128613b40a9856d00ee38ac1488dc5056e298c6998d4709a2221c0d586dd0f6632945518a091b0a224c0bc86bf174a0b346cc820c8357281c5058027024601445028193140613b435d81b5171e169c4a18c2b182e165403b82b71a661ad43598a631a8e221c1ad829109a2050413c88ad03b6126c3948a0905722a3c0e38a651b0a269414e8ba51b8a054c7158c7b0ada329455186bf1b3208320d0c1a10545064e028849b0282281401388af140e282c53388570db61b7429088a31406054c474802d02a21e64434862f14120ae40adc3130a6105065008a0b13fe224c50381410d661ad40ad8a648283281c01389ff1406282c1de8a0500a203ec0918a09048e0ae424d88af0292224c3a2886d0e1600b40a086db0dba1ecc11c879911a5050650387450aed0146503874500a2009c5058a0302821b4c3d580bd0a422804078805d10d221dc0d586b5035a03e43d981971122072c10f81930535072e14089608357050450387450cf903c63d58027017a14844ff8a3d0396121c10087ff01e105065008b8f18560dd42d3894314061aec5038c170b2a01dc0a08d4714160adc69988871b8a13b42d8831f0522174463d856d035628140a98e2b1c2a009c1e4812315461afc10a41ab9402282c4ff8d851b8a13b40a08d47171e30ac1ba85a7128616c418f8a030a822e8c39c81ab052217445038027115e05246998887112631ec5028e150792048c1de86bb06be081436d86dd0a422a343d986b5182e057449c83c30d7e04d471581630a760a1c4e9852686bf282c4ff8893140e29445308a070e8a15da0a0c027115e281c50587c901c20b2c53140978282025c205435d868e00fc36a424d834634cc4ba824d00850d6e63d8a0506e20d7a1a7cc7b140a280460b86bb091d0b16506805905ba0b1217dca4f05f50c1614f819a8533016416e82a505310bee0f6826c848f224c1b287e9054a0a3c5484115822a0e5412342d9832e224c25b42738bfe0f5c13942d787560e9409889c30afd0b0e4ba815e825b014c1eb812c8517283470a83c9022a09ce3e5824785b20d3411ec2db039105365068e1507920532105c449141a38541e48515041502462768d33171e169c4a189631a8e221c3d2853f134a0b440298c7b140a16540e886bf121a101c6d183d70122206c24e837f09b908e63178a8c841b31ec5028b8f121a101c6d183d7053e066c1d1881b12ea36bc6d887f706fe083210ac1351b09010e20383d705a2014c24e8042841b1c04247419b8726066c506420b869a0c2c1ec41f792f2180c16b81c905f60d343ec835a836f297410a419b9c2e02420c9c421109504b63e58115025902461ca842905b202440e4412d85ae0d3427840cb9a8e1afa048c2db069a0d6c1828e2b0d71010e08a839506ed009e0658027141204b45028a0f0336083c1b18a0306ca20940c9804313fe281c0128523040612b41ed84cb0a761edc0628a0b08ca25fc048419b8196009c0c9804313fe04b45038a0b0e8a02465078a03095a281c23f84030a4a26640484193941e009c06583db14060984500415f87ae109c3e5814d8d723924301835b076904d60d1890d059a101c1ae41179b0a2432065ca0b029a04b45028027140e045c02189ff029a04d40654051937a014209aca070496224c3f487eb0c620b0a065ca07029a010c4ff87450496224c0658281048e1fc436e86b50f65032e507812d140a010c0a68a07140207dc50184b90496058c013853b0472262c22c83e10195045e3a2820b041a045c09a8a00819727fc4498a8d0c5e2814501815f141e12e40b1853b04c604d4030805b02da149c06587b30a42184c0c28192829b0534505416f9b8a0f5c1c9881b1b4624346c2414d825a281450184ed008627fc5c78ba30e7231ec6158541036e169c0bd85b10dd60dc44d48c650336214c65288a7060605bc18f82910b9a00bc507834f14a608f46c28e15134a280460b86bb029a24341668407051609ca1a7c4ed005e38b46a3890f0346) (ReplayFast.packedGroup 6 0x221c4d28a0114061aec013802f000e30ac2ca81110d7e243420385730b9617440e3829d1b8a0f5c14f83c91b32368c40d8293022a282c0e38dc509da36140908d4701b234cc0238c65171e305c13a8ca51402280c35d80271856165408886bf121a28246cc8da3103620cc2d381b30d5e258c44389a5080e15cc2e585d1053a0f5c14f806100ba054c425841718f2105427588a712ea17a4305820b057224c208ace2b006625e440086e9069a0b4c0e482e51c920ca430585e90baa04541d485f91046210c0d481f90c36150a0abc8df029904d604984f51382249a090ca0b01e6281a088caa5022104566158ba5182e2804632838d09321ed2088c7110221044e6528aa302231db442c4091940e1d6c3a0857880c327fc0038a0b004e0184508898105d61c32030cb8f13fe1ce45d1804718ca305c0ee8a01000e282c2fc802713b2044471585a7036605ec357802f079215cc2768893141236146e28091140e289451e80d901e6031c3298a0314ae25ac6998d4700c206e41ae84b90b1a21842e583870a7e221c35f8339053a243408984070d1e0f5c11c829f0282385408a881b1b32368a048ca0b000e024450341138126148c2be8783124609742c44111941628245c789ff0e722e8c0238c65182e077450085a7036605ec3578007004e00bc1e485731b8a361450380d91a66172c04880f31a8e13b42e88a5712d61afc43088871b3200ca079c047005e009c4b98112812327fc3af88930bf21c3405287cf05da0b9c14185ae80932e3c60b8047174627fc39c8a5714020e34487403389da26941538117042a24341eb8e151b460cc40cd82b90936206c47d81c6800f282c5028a03012209e45048027008e00bc4578a01000e2844101852301e601740198047140a0dc45c785a718ca06cc3958c7b182e09d42ad89a901e6351c50580d91a66221c6e284ed0ae60a442688007142228040488a091406009c01783c90fa621a427581530c5e214c7158d850d7e063c09a40338066055c0be813f079e0f2c0ea80d5055e099c29c8048806736640238a031412024450080071422281410185230f0603cc0198e2b06e22e3c2d38c6503661cac63d8c1704ea156c4d48d471416036469988871b8a13b42b9829109a2009c01783c9194a21d435f81a3022e085416883d71c2a0cc415c849b11f6071c0b74033940a080c334803281e7281c0238a0b004e00bc45787c901c20b2c53140079b3228040908d47008e28141b88b8f0b4e31940d9872b18f6305c13a855b1352282c0138a07000e13ac42989b30ae60a4426884ed005e36141a482d10122054c71588af14da29ac2908177185620042a58981134e280c35d8dc5056e01ec3868d3311222e9435f83c10be6243408b897507ae0a7c24e81f6800f011c0178a07134e02445018a01024201740138a051416200407989cb04f228244578523056e22340038d99008e28141b88b8f0b4e31940d9872b18f6305c13a855b135228040908d4714160adc69988870ae60a4426884ed1b0a26941688dc51002280c35d8091141200bc3e981e50e1a30ac2758153174a214c71586bf121a045c6d183d7053e32940c78027079217fc1eb8b8f0f96057c1a685d505a6123c0e483970812131c1724007822214d429c84e70562043c0038157027e07541578048800f011c5028027141603cc50485230f060a8c0aa8763140a14e429a853b141628245018027008e00bc457813105ae22440ec83f5000e13041c54111940204840238a05004e282c40080f31412148c3c18a03012209e41e582a31b320dc45c785a718ca06cc3958c7b182e09d42ad89a91a8e0adc69988870ae60a4426884ed1b0a26941688dc5005e0f2465288750d7e243408b8111140a280c0488279008e009c505880101e60f2c15189cb141200bc45783ab074a18bc09889e503b20fd422284c1095212fc0f6857b048a08d2088c8bd055a0ae40198e151c5613ac45383d7053e0b0a024c049138607b44ef833b09520db2087c05d06ba044408788aa831f385415c80fb81f6173c16e41218a1e282a048c9ff012228440138a0714162604449880100f502460138047005e22bc4ff8a07141605246998a0506e22e3c2d38c6503661cac63d8ba30e7205ec2ad89a90122048442988630ae60a4429f84ed1406280460b86bb1b8a0e1c6c2819d080e0f5c0c7829f1b320b420c7ca0b13fe36146e28c171402063c0238c65171e31ec5d18739140e02440908027005e22bc0a48a0504062824501837107920684715858d194a064c08a8e15048e1c2a0d0cca5031e281c0cd8027141627fc6c28dc5182e28040238c6518f62e3c5d1873902f6156c502837101220484429802f115e052469988a7036e10920cec1b7185612d20c9c17b0ab6214c69988a7036e08b4213418f804e011c01788af13fe281c50581491a6628141b88b8f0b4e31940d9872b18f62e8c39c817b0ab626a4048812110a6218c27688931b0a26945048801026215cc148853f14060f245008c170d763714432850f00f61f4c6a386bf1856243416685f3080e25d41eb829f031e080c15c865901f602f445e85cf02820a641e7815703c20c9c134819d0f19063e70a815f1c5619a41a583410ec5045e203811682b709242038da3145901265028203009104362298730815b0f5c18240919856)))) (q (q (ReplayFast.packedGroup 6 0x6cc0248a0b13b228242918a07194a05dc5008c1700a2280c61586bb0b2a1abc3cb811112c61734030817f030a0604152898d14ce252c4a4867d1a8e3714434804d00b234cc4b881cd0e8213b417982dd136621dc3178e2b0d7e1d3449385cf0f0a04d40718057120a21741598d991c2a15d40aa824d0bf21262030c0330fa6011c5018a011412148c505804910d218bc17b805d00b238ac2c6816705ba0a942e7813505660c041b740599412011c6328a0700a2329401380330fa600bc4578c2b171e001c60b85951406280435d81110b4e06cc35789631b0a282c0798d47069213b406c8d330d7e243420387970b9a26cc1668dc507ae0a7c434862f02ee01341458059057203ec63c4059804e00cc3e98047005e22bc5038b8f000e280460b8c6509d6282c0bb804d00a23294615859514061aec08885a703661abc4b18d8501e6351c1a484ed01b234cc35f890d080e1e5c2e689b3059a37141eb829f10d221dc54981090746229c2b384df09c501365038a9310021ba44328091027a0b02024c03313fe282c44987d3000e21a443288030ffe281c51e81ad0c2a19f2019c007008e00bc0198a0b09ae281a019c047006617f45198007004e00bc4578b8f0b4e31940d98a09140e01443578ca50f2e258c5008c17140630ac09f859502221734024804d040a080c104820718f22454453830309da017450589d901e6351c48781a3059a01840c281810caa2644533867d13261d8433489751c560924203807f1b32056c14f828b09360a6402c82fa80ff08140138047005e22bc4008035027a05dc0a582c880c301445c785a7008e31940d98ca50f2e1abc4b18a33004e00bc45780071856305c2ca81110b9a17f448a88a7060613b448781a3059a2764102801f0046280c5008645027e006c0b981c102ce09a413386c104be19ec7158a950f1a1acc35a8281174a05943948d85073a074c03f890d0982141c0eb840710f634cc2c884d504de05d414f819b12f2055c114404d8092281c0288b8f0b4e011c63281b30066282465287970d5e258c5198027005e001c6158c170b2a04442e68a01027e280c29185fd09da01740308c79122a229c1818a0b01e6351c48781a3059a038c715804d030a0604533843712ea029c3aa8249013202340578081080e2644156810f1b32056c14f89830515043e003802713b2011c01788af100208a4370828303aa0f1c4a788d7116901360238007006628245038a010092280c02e80e31c5601445c785a718ca06cc65287970d5e258c5198c2b182e165408885cd0bfa018463c8915114e0c0c2768a0b01e6351c48781a3059a148c0268d85121a101c084cdc501b2104405640e39406148c334810902cd013600386e90122011c01789a7004e273400f8023115e280c5008645027e0704055867b06f61e343b084c102ca02042af821b06421a2c44440498066007c0118007140e280c5008645027e27fc3af8049040a19ec1204049806628245038007008e280450189ff0a46282c44985f9009238ac334810909dd01265c785a7008e31940d980510d5e32944b18a33004e00bc4578c2b182e165408889ff029234cc6c281790e722e8c43f87970b9a280450180e3009a351c0248303034d04264c88185011a10dc05340618406008c00d82790fde061c285404d800e27fc3af8027008e00bc45789731476013403084b9115a27ba071c023003e001c500813f0c8a0cd2030c949080a09c2019c007008e00bc503815f1402280c35d8a07171e169c0238c650366305c13a86af1412018400380270ae6282c276805d1b0a04846a38dc501b234cc2e585d1006610240cf834706ba22ac70a849f1856165455283ed110e269408483bb01c6043c6cc8ba504b627d4351822f00a60f5c35f890d1b46206c105860b0bd217546528498821312840018007004e011c01788af06c20cec19b81ed09821d5c52d83b1118a1acc35a87db0bae1fec21d403389da04846a38b8f0b4e011c63281b3182e09d435785731416036469985cb0ba237146c280611406017450086bb1412009c01783c9194a258c61588870b2a044435f8115032e3664084802105660d0445e8131100200cc71584b90671042650581c71b8a13b46c281211a8e281c06c8d33008e31945c78c1704ea32945008a030d76009c01780071856165408886bf121a04546cc8da31036065c50485a703661abc4b18887134a101c2b985cb0ba20a741eb829f117e0f240aa8093029a011c0308a011406055408488331416071c6e284ed1b0a04846a380d91a6631945c78c1704ea329435d80271856165408886bf121a04546cc8da310360ee41dd8a090b4e06cc3578963110e269420385730b96174414e83d7053e054c2c68c7909d6229c4ba85e90c16082c15c83cd028224c41d58438829b38ac019897910020e440a689e5026200d415c81450d361ff20afc4d71415045650484ed1b0a282c50380d91a6604846a38b8f0b4e011c63281b3182e09d43578ca512c6221c4d28a0114061aec013802f115e001c615859502221afc48684070ae6172c2e881c7053a37141eb829f00c201741e4811500420d044fc84451b320cec2608e2b1b4607b4019881b0646200423b897902ad045650484ed1b0a282c50380d91a6604846a38b8f0b4e011c63281b3182e09d43578ca512c6) (q (ReplayFast.packedGroup 6 0x287c50286e9008d018e50180a9140a007c291805d09660f9417e82ab0666055405a806281f30bfc1778257124e071207aca011416036452240c98192282a054ca0901d2148c505880105ea080c07a8893026202a207ac013140612cc07485231416200417a820313fe09e402e81df056e2804513818305621e0c248826103b6094c08d84fd03b204c42e340a99126281c262880100f6100c2bb8a0104d202a2079ca0313da18e453740f181860e0a055c203068e0d0405540eb940627b413c880a81d300dc0044061875a0104030851681af283c11b880a819328144ff8a7f024902b6132813f10a20f5441740ab87de099451f808e81531e0c541406f942222dc037409d94120a940b04091881a0e9a044c83101922a12040ca090a52087406b838880f30324135407790022842037ca1100ce27f2035ca11145e1e52028ca0506e231ec632874f03661cac02840359406007e37480670092007c003809500de01ac26084b9141e230c01a883713fa1554406880f035a2a5c3ab883b11ca1a1a01ac8c3000e012403680a7006a25244a884a11402061420c406b80ce1ba4024801f000e02545008265027e01dc03581e113fe017403c841d030a1b8203bc04902b202045078077042d012601b8008803f12cc03589ff00ba1ba4011801f00ce012403589ff0112148c04a84b301222802024c027141600b433680770886004c500804903c21244104897f06f5022604e8023003e022204eca0d09ae282a048c023003e006c132813f0306163c10b406f8a5e1d62036c265140101ae036806b005a282c00386e900ce19b42218077002601bc104804880df02ac1d4406b8dd200dc04a875f00d6019c0368077140204fc10b808100de282a03bc52f087a1bba039c2850aad01be01b8095027e230c37780a9105e09641d9406d804e00dc04a8a0f02b212e43af86e900ce01ac0368801141501b619581ed00da10fc0548a0d0a46130a036ca2b08620f8c2a9406b84d215e2033c9cf14150196250895b109a00ba028c19113cd011e50382710af21ad43598623044500ce5008a1b1052125c0dd402b8a3e00aa017ca01062e0a8c09f8777032a0882016c009005d00a6085802680130024503400b8f9602b2004ca09000e280450580d9148a0024501802900ba12cc248800b02e20bd412580e90a422814434827900a2046a014c10701fa041450583ff0052282c4ff8893142d002e401832480132824500802d01d228140758a031416001c06c824b1512153c2a681830966124417a80090d6a251c4a0894508061ca443489ff10ca18bc13c8725144201740ec893303c6079c3bc8645039e0d0c39889c302ca1464127839b046500266c28b8f1856002c0758007194a280c50580d91a660bc45228dc504962a242a7854d00260dd401986bb030612cc248874505ea009c292867d10ae21b40ae80290dd61b740ed89630a42071c29f88690c5e24cc03381551c561cdc0238a0b01d6148443488770c5e2a4c014874510da0364003818309220bd4013889300121fd43ae87b300ee02443cc8a0d04ee0c54457868b06860aec41485610f1625542c2404793fe2e944f687250b2e05043bc81d11c2a0f240bc816900a617fc1a781b7080e0f5c3e5807f084e25d43d0897301e500b65058027000e2804501818301d6120c50681230792385413083e305ea12443688e2b171e30ac1ba800b00661aec25984ed1b0a305c2ca829501e2001c0758a03140209841f182f509221b440c184b31416009c125802d0d6a251c4a08729008e001c2018a0a808f27fc13c805d10ca076c0e7819703b21f8415181650af6027c1df89d901ea0194039806b09b500b650580071402289c501818302ba076c0e38b8f185600cc35d8375182e165414a8d85004e03ac2418a0d02460f2470a826105ea1244368802d1c561d146528857049619f434489630dba074429085cd00de34cc0bc8169008e283412588570dba148403787450a4a19f4075886d000e0f9c1f283e31402124417a8a0b004e224c3f582391266055403682bb02a205ac525814f0b3202743378561126a21ec0b2823b1461011e5d28dc510d2014c31785ff1266055439b834f036e101c1eb87cb00fe109c4ba80470f4203ca078ca0518f213a44ec86d301e215b40e5872500ba26a42388dc501b207840f481cf052234cc0e3856f02ca14fc1be84cd0e422e946a385a5110e214c4d286bf02d2243402984070bfe0f5c3e5807f103636646d140e99406092c00384b30e8a0bd4505802713b21eac369867d12c2190c0d682a901d21ad414089ff0f3a05943d9805d03ea065c09740f3911e1dbc07c406f9416009c2cf82ce80db21b418a806d00de00e4269814f013a1f02075ca0b077a009a071ca0104ca010433f40df8a9e12bc4f540ad85c21ae405640dd85c202b61ac80ac80ff283470a83c900fd02b616d81c88133243c276890c812303ac5084037806e280a045c1a3059a045c096407f8d720b841ac823c80c3022c0e280df01b901666e285d106920a9c351805304e5015e70a8053141a101c0f98da3015a041407e82e880a318bc499404d82fa0552024c0071402060c13089b11481011e4b980268017002c019c3751009001e023802f000e00cc50584d7140d00ce01987d3000e009c023802f115e0f245c785a718ca) (ReplayFast.packedGroup 6 0xa9409480610866029c05c814f025606640aa816d141a004c1f188af117600f45078521141614ec434801b1409004e0038d33035e329401b8c65182e1dac0d98a09012a0994503801f00220eb429180610082029c0238ba303221abc4b1853f13fe04ac70a8a0d01720d5c35d8d85141636644498367005e04744888a3d1b8a281463d83710ab621d44318179002614ec0b18059050e1f941408d471856151435f89ad013a243422b867112ea010a009ca0f1c560f244c680cb00250166293877513ed015e29286170a890146028801f01d2080c504852313c62802028c0510092282a028c0351411012e6528874806b007c1d680950a4601843f482b30706033401a819714f2144445e8a00806b007c1d680950a460acc1c180c3019a00d43e9833d140500d600f83ad012a148c0308a0b0fd6224c01a8a028093007c3e4888f11aa1fac504862f0a4602540304035803e2e9461580350046071c4ff8a01182e26b402480e904ca017413c820301be27b417f81830612078c0f38a090a4602441528a188093007c0748c65174a1d3c0d98c2b03f61abc18f83710d762a944d4829113fe054c7158a0f04ca3664505805d04f20cfc1018a091b0a2674041852b0a6608fc5068e15115e0f24024801f01d20dc4632822704561eb463d8197122a214c02c8d470f9224dc16580e10f65012620e8507097e12a40488041153500d600f80e90406280413287ef1411007e50080179406012400f8017040a00d403382e30a422814433862f00a2280c00f8017006a019c29088670c5e01d40cb82e3140a0814504804b141501460138a0b000e03b404580b709ca02d403e84b309220de4504893308c227fc3c18502809701242958a0d04ca0f3c02080b500fa27fc13c87ad0116027c05082a30b72055418d815305ba01ac5074017802e2604505401794060124032805700a2099400f8a0f0972058c0a989ff015a018c32585471412118446c83ad002e012c456860500ee023c0aa8069055a07fc02d841d0cd6282c311882280d3014450483ad00c6151c46c84610706282c03488230c4619aa025c049141211844178137075a2364507816304ca010432b82630462016c02a804b141e058c0c182f509221c8c06b813901fe1912025c0a500de0c6c044804b05b902b60288a03141a1d2a03bca09141e0acc163842c80df28241d6808f02aa07fc03482ad07050196028801f00de28344e3405780a2280c00f8a0500de28343a54051804e2604505401f80ee282a00dc0e914120254291862f003a006c299801f0c3228f2026c91f0099013e4ec84350f4222bc4b9820513e609c44c786cf15420c8a019c03300822802019ca09141603a41d680950a4600cc030831b02721fa4500853303320a9401880ac8067282400880e9012a0eb42918a050e7a01946cc8a0b18f631941b88345081a22bc053899d1b0a209c0f78a01182e14ac299876b008e06cc5d1872b00a20644148855b00ae03a45048a010a66004411280f5029e013c501827b009202542918203140226443c182b10156248c207882b047e00ca02bc53d140630ac6a384d100aa32944d6826310ea115c715834901320a9c6e28056815b27744ff40a39402038c13f408d9412148c0128352810b0e94069831c802b01242918209011a248c00a81831416113c07c8085111e18bc46a40858b9e0acc2c7846f08d202fa01dc209010a02ec046852300c200ea04ec0a30be217bc33a89fe802f02540568a108023004400b809c8117220c4f840138116004c10a402f806e00ba07dc3d3000d0026004810281f313d4504408991b2022206fc27d01bd03d61b280130cc103b617a800681cf012430740dd8092319441a4037806e0022005c013001501fe009807e8193004c06e40578026015a02cc01300b1010e0098042817f004c14440b58e1a2842054c01306d102964688a10810f004c12a407d8faa284203dc0130d2501e6009849480eb01ec508406d80260d52033c6f31421018e45b8a1080bf004c282403d80260b7a01ac6f11421004e0098a08803f01f402080468027004c00380e90a460254500805f04ca018c00f803d00c201f40208035008d00f600983ad000d007e503803d0406007a01ec03d13fe1c34505403d940e00d403180e90026001c04a85230fa61efc50183ad027601b404080611026086410e8155054600f402a8317140201d44158199093e02cc01984bf0c0a007a01aca0701d2004c0038095006a2814101840f1401018e0748013000e0254291850100c6029c1328a0080c7281c5058365107e1d940748013000e025429180d9075a2804132804100be0b7418d804713fe1fd405288930c46187c03d85770ba61f6a023c2ef0ced004e0548013140e007e50286e900ce282c40080c88027281c5008a03015228145058047004e00b4504801f100223c423082f5096601240098261092213fc27e80d909ea2914151815503b20ad2023ca090092011c2998a0080c301e41c440479416143c50082ff054a280c0c18a0b1002004c503805d0966011c03083e5143e1c344b28865032e018c3d64061808e280417f82a51406060c50380a9140a007c29184b3010e0bd405f896502a9011e50082ff054a01241328a070a4603d402380e701da018c4938060808f0a045008a030026281c05480f907ca))) (q (q (ReplayFast.packedGroup 6 0x2540058523140e280c01580150fd20eb415983830732030c068836b0f42283c5148a2a802b282404a8523075a0182008c9ff14060174007ca09012a008401185230006280c1d682b305ea03c4187400b9412281c502800f004a002c00e80348017329400a8e2b0056283c1e480071c2a3714016832d000603a450280e701ba1cac1b88c7b18ca30ac00c81ef001e289c60a876b11fe156c4d4829109a2351c0058a0500220092005cba3135a006c4d9803700a617fc6c28349005e282c22b890f013201541eb800b06220a3c4ba402f940a009400889fe805b00945028051140d00660128a05140e00640284025940a080c504800314060094016818d031611e403d402d9416036465280151c5600ac50783c9000e38546e280e701d203743958a0506e231ec6328c2b171e0dd42ad89a90522003c2688d851a8e00b401980530bfe34cc2768a0900063664501802f0d7e015448683d71b46002c40d83111b5e36c43fb85d50732229c0f7850908ae09e439285950c8a3052012c0151c5600ac50783c9000e38546e280e701d203743958a0506e231ec6328c2b171e0dd42ad89a90522003c2688d851a8e28240018a0b01b200b401980530bfe34cc2768a03096636642a6854f08fe329401786bf00aa24341eb8da30016206c18885d5114e142413c805d0e4a074c0f540159412281c00180e9140a282c1018523140602a4107853b0fd20d941b180eb104a27fc449805910ca009443587d30c5e251c232893301ee25fc1408524801f28240018a050406280c0078a0f07b612b410787e906ca0d8c41282d504f21b144ff400f940a280c00789ff04f2282400180e91416223c101852305ea005400789ff000628144f6800c802b00543b988d508ca11fc3178a0112661c943c18644802b280c00789ff00ba000c50289ed096609e45058203005600f40c681cf02ca22bc19782bf04a100365048365001a000c50180151401003e0078a0480232824001801101e500f6504852300060a9403c400f940e282400180e914161e841018523140600ac44b87c9080625cc45786c50c5e13ec500895304a229143c1849313aa0bd4499804c800f28040328039000e0194001848d14060f44504800f0fd20a9409982b9007e23bc0aa80cf007a0dcc02282f50005011604d88bc807b000c1e8848d01d2282428f800f06c6249c15282b911de001c501813300ca00fc0aa845101a2112c1b281450b7602c41c18267074a0c1c50d84a50a9e0622007c00700ca000c24683d11412280c15c803f11de003c00183d1091a282415c88ef00ca00fc00381451406060c28f82050412081c49382bd0cca03143228155037e15e41408096801f003c00183d1091a03a450482b911de147c036854f0a9a01940228007007e282c0a282f90cca03140aa8143015e097c0f880d900be2492007c00f060e173c108814f01a228da007c00307a212340748a09057223bc28f803d01aa01b42a7854d0256019401f8a0b000e0514501818301b2021441481bf001e050c226825f1435003e0aa825301a2295407d400780ca000c07481451406282428f809314160ae401c800704d2099c12f800f01d2000c5018183004a120a007c0f9070a04ec1d78203074a0c1c186839b140a12940ec886b10d2200c2314007941203a4049851f001e0a94003406580ca18bc5048883017901960018a0300ca28145038a0b0d5621a43e889470ff612ec326406580ca28240018a0b091a0bd406c844080cb28240748203028a090c501800307a2123415c88ef0306033c32281c304ce03a40a282030a3e0abc00183d1091a282415c88ef140609842a7805e80c71e0c08d404b9142012a02fc10d04a5004e0748a0900220eb4009401b98ca281463d83710035016e6a3802c80b3000c12889dc80ab13b408b402d9a66084a015c0e9141a00b4500802b00060f44051404b8892283470a83c90a2a0c2c06440478546076450540379b3200da00bc9ff1126005c50480030a46100c0558a050ebe17e402b4043940204fc37a403b8202281a01bc2d1036100ce6c28d99054d00be5028c7b06a1006e2ad804a8007280450580030f7e1702009ca090a660a9401d814e800f285410b40038006007c50340038026001c1328a03000604fc0f081c08007001c0098003040604a45038a05006227fc2e486b3141627fc0038893147a18645464003940e00dc5048523000e10cc0a3852b141a280c29980110026099404a83ad0082006c135838900c2020405c82bb02aa000c539802f00be021c1f183e9141e158c1f5891d05420e3c1b3811f074100be0038a09006e025413280110a6601041d685230036018402380b90102004c0aa8a030c8a00dc0038265133a01041b3811f016600bc24f81ba805f00bc5018055143604642548605037a01cc2a8402f940612fc06d8964803700dc5048523000e10cc132899d140614cc00983ad00820d941528a0b0fd2006c4ff802f1046023415182dd00b6110418d8497093e069430c8367147a28144f484bf070100be01b8a0905621fa450580070a660a941b2852b141a148c2198265133a280c00983ad008227fc41182dd00b60c6c30c8a3d140a00cc3f780ab0f06103411f8a0f0c0a20ac253401b8062001a009ca03140e06040bf88ad000e00dc1328a09012a0eb400f85230022) (ReplayFast.packedGroup 4 0x38546158dc5089e13b400a8b8f01b21654699805b0066014c00c805d194a044c35f890d080e0f5c00b8ba50012282c500801501b2009c5c780e9182e36140038dc50fee1cdc1c68d9912ea0c4402540098c8a0edc1c0801118f20c4400485688033281c5058a031402005406c8d33171e13b40748a090006113c6a381830d76305c002800b0a4636146158dc513fe2e8c512875f08061ce41178821086e1afc021890d02aa101c6cc83d71b46206c008828d0e0d005e5038003092203a45048a030306282c002800b0a46224c201803b086e19f410286e50dce25fc1e280b8802b281c500800305ea282c50480e90026010400b89ff051e09da008c02b000e38541ca8515141e38ac03f400f8006280c0028833089d0016505800b140e280c008875f0bf2001400a8297001d00560028049140d001600580110bf2281c3af80050042008c00e8003140600ac01389d91402005450080030922006200ac01509660a8c17a8297147a277c19c8873040100465008011004e27fc0018491002a0066447800301b22354529862f05ea171a00ac0030922002c4ec80210046282450184ab0966017415182f5008e0c3c4ef80d9018218bc11c86ab10d20394077893f0ea1004e0018a030c72004a008c01113fe000c50184b3002a063401840159412)) (q (ReplayFast.packedGroup 3 0xe00080e918ca0024501805d000612cc003800501d22824291820304f228045228062801331e42ad81b4800f036450540019416002c5038a01000e223c0048a01000e003c0008a530016042c50480e90126282c4ec8a070006223c5018523005603e409d839f07e21ffc46a81ad10ee017402740019402004c50380030922280c2278183000a002c3228155037604cc20c8039001a053c0148001035a10da007ca01002e27fa004c027002627fc51e80c70c321d7c2fc85b50c2e015c0fe81270e51001e50180030966039c0748c6501ba06d4357800f13520a442688d471402060c35d8c17141600140058d85000e) (ReplayFast.packedGroup 0 0x281c00f80e918ca000400189ff174600545c7873900e1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800081000000000500024000000000000000440a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800081000000000500024000000000000000440a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800081000000000500024000000000000000440a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 90, 154, 157, 172, 174, 212, 219, 235, 250] 0x4000800081000000000500024000000000000000440a0000420000000000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
