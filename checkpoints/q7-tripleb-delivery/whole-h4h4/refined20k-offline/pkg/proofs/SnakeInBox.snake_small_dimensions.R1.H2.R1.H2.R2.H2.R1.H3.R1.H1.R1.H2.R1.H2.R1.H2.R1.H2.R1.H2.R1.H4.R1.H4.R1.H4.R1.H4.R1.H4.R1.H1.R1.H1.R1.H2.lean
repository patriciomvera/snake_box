import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1408d0)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1696cb594)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x14f69728c)) (leaf 0x1722dc598a7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x5b036))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16626c49883) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x144e82286)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x17d6f32a6)) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be2844f81f) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15deb4566)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x110197) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e434839) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722a453889) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 39 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 45 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 42 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 58 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 49 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13ee76282)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x1b61742d81b) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19626c45883) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x172ede2a0)) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x156ea6290)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1c61cc35863) (leaf 0x15222414809))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1c23746d89d)) (.fork (leaf 0x10f195) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39857) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x125e44486)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14968b514)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12223c46889) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1887092ac)) (leaf 0x1a232463889)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xc214427811) (leaf 0x10e1e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x14c8e8)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1a233c48851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 47 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 43 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 61 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13be70280)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1b21842c857) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea35469895)) (.fork (leaf 0x19224444809) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x14f8ee)) (leaf 0x118a2f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e895) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x152e9e28e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619431843) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1aa2d44a893) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1cc32835) (leaf 0x11b806))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x144858)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742a81d) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x15587a)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021c437831) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4781f) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x160eba572)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1a433827) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22644a889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3985b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 39 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 54 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 46 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 50 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x141e7c284)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2b44688b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1776e75cc)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc2782f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15a6ad292)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1a432825) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc2b837) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14c691520)) (leaf 0x1e62dc59893)) (.fork (leaf 0xfe17c2b81f) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a228448889) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2b5)) (leaf 0x1d236464889)) (.fork (leaf 0x1e61ec39833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1822844e899) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x165ec4586)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21a432849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ae35469893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 41 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 56 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 44 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(start h 2 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13ae6e280)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xb215c2a819) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e635c69893)) (.fork (leaf 0x18628c41803) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x16bed029c)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17a2744d895) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x150e9a28c)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xce19431823) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2644a893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21d439835) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c629451883) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x145e84286)) (leaf 0x1822c457891)) (.fork (leaf 0xc21742681d) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1548f8)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15eeb656a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1a433827) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644b889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1d22a452889) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 39 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1428d4)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2444688b) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1766e55c8)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21bc35867) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1498e2)) (leaf 0x1822e45b839)) (.fork (leaf 0xda19431825) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16e27c4c897) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39857) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14b68f28a)) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe16c2781f) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b23544c859)) (.fork (leaf 0x14224446889) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x18bf102ae)) (leaf 0x1b232462889)) (.fork (leaf 0xf61cc31853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x164ec2582)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219c32829) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e639c728e3)) (.fork (leaf 0x1762744d88b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1a233448851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 56 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 44 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13d673282)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b21e42c857) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1706d929e)) (leaf 0x18e31461883)) (.fork (leaf 0xe21b435865) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2744681d) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x148860)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619c31843) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1d432855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x148689510)) (leaf 0x16e2d459893)) (.fork (leaf 0xc217c2d857) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1857032aa)) (leaf 0x10d1c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x161ebc576)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x120890))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 54 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 43 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x142e7e284)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742d81d) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x17a6ed2a4)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1be2844f88f) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15ceb2294)) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3746a89d)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de37c678cb)) (.fork (leaf 0xee19c2b837) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d693524)) (leaf 0x1ea2d459835)) (.fork (leaf 0x1021842f851) (leaf 0x7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1be36c698cb)) (.fork (leaf 0x16625449883) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2bd)) (leaf 0x1d633c668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c22844e891) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1686c9590)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432829) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b635469853)) (.fork (leaf 0x2022043f841) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 41 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 49 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 44 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(start h 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 52 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13a66d280)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b635c69853)) (.fork (leaf 0x14624c41803) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x14e8ec)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61b43582b) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1422744d88d) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x14fe9828c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xe619c32863) (leaf 0x6704e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d63346588b)) (.fork (leaf 0xf21d439865) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14e29451883) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x145683286)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e6f52a6)) (leaf 0x10f1c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17e27c4d897) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x15e6b5568)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1de39c6786f)) (.fork (leaf 0x1622a452889) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 39 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 42 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 58 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 49 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x13f6774ec)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x173ee02a0)) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43284d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1d239c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x157ea8290)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd219431845) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e2644b893) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1181ed)) (.fork (leaf 0x1171a5) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x149e8c516)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x15787e)) (leaf 0x1d232463889)) (.fork (leaf 0x1e61dc39863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1da3ac718cb)) (.fork (leaf 0x14227c4e891) (leaf 0x117e2844e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1646c1580)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a433865) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1762744d893) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e2344668c9)) (.fork (leaf 0x104a07) (leaf 0x121812))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 40 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 47 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 43 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(prev h 51 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x141852)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b21642b849) (leaf 0x3e83f07c0f51e43905a074))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19226444809) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x16f6d729e)) (leaf 0x202304588a1)) (.fork (leaf 0x1d61ec3584b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x153ea028e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac33863) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1cc2a835) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x147e88288)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4780f) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x184f022aa)) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61dc3a873) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1616bb574)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc33863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15e2b45588b) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 46 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 43 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 50 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14267d284)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d855) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235c4b857)) (.fork (leaf 0x19a2744888d) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1528f4)) (leaf 0x19a31461845)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4b81f) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x15b6af292)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1dc33857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14ce92522)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfe17c2781f) (leaf 0x5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63746d89b)) (.fork (leaf 0x340580a012223846010) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2b9)) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744c821) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x167ec829a)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21e434865) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043f879) (leaf 0x122894))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45288d) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 41 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(start h 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 52 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13b66f280)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xc21642b849) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x16ced229c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744d81d) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1478de)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16a2744a893) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d439835) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x146685286)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba1542681d) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e27c4788b) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1816fb2a8)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021c437869) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1606b9296)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1dc34867) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1422644a889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d22e454889) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 59 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 50 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14167b284)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15a2744688b) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x176ee65ca)) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f89b) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x159eac292)) (leaf 0x1722dc54839)) (.fork (leaf 0xda1a432825) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1cc33857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14be9051e)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xbe15c2781f) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1a224446889) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x18ff1862e)) (leaf 0x1b234464889)) (.fork (leaf 0xf61cc29833) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1656c3584)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a432849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0xce595242))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 41 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 56 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 44 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13de744e6)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b21842c855) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3544a855)) (.fork (leaf 0x13623c45883) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1508f0)) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x155ea4290)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x12222408809))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1942a835) (leaf 0xba56d236))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2a452825) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x148e8a512)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c23646a899)) (.fork (leaf 0x11218f) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x15687c)) (leaf 0x1181c7)) (.fork (leaf 0xf61dc39863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1626bd578)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1dc33847) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1101df)) (.fork (leaf 0x13e2744d88b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1a233c66851)) (.fork (leaf 0x1f61ec3985b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 40 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 47 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(prev h 43 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 50 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1438d6)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742d855) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be35c4b857)) (.fork (leaf 0x19a2744680d) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x153876)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15d6b3564)) (leaf 0x1f22e45a839)) (.fork (leaf 0x390360680ca18822024) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de33c6588f)) (.fork (leaf 0x106a0b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac5786f)) (.fork (leaf 0x15229c52889) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1468dc)) (leaf 0x1ea2d452835)) (.fork (leaf 0x1021842e821) (leaf 0x4f01e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13625c49883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x63e)) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1822844e821) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x168eca592)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e635469893)) (.fork (leaf 0x20220438861) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 49 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(finish h)⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x139e6c280)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b635c69893)) (.fork (leaf 0x18622c41803) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14e86c)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b43584b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422744d895) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14f69752c)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xd619c32863) (leaf 0x6604c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a62cc49883) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b63346588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a804))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1101a1) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x144e82502)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2681d) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2444788b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17def42a6)) (leaf 0x10e1c5)) (.fork (leaf 0xde19c2782f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e26c4b88f) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x15e6b5294)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1c237c6d89f)) (.fork (leaf 0x117197) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021e42c839) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c678af)) (.fork (leaf 0x1d22a453889) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 39 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 45 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 42 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 58 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13f677282)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1b617c2d853) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1962ac45883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1736df2a0)) (leaf 0x1c631c61883)) (.fork (leaf 0xe21b43284d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d239c718a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1576a7290)) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1a432863) (leaf 0x19222424809))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc39837) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x149e8c288)) (leaf 0x1762d459833)) (.fork (leaf 0xfe17c2d857) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x188f0a2ac)) (leaf 0x1b232463889)) (.fork (leaf 0xee1cc31833) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1de3b47586b)) (.fork (leaf 0x14227c4e899) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1646c1298)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21a433865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023846f8a1)) (.fork (leaf 0x13e2744d81b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1c2344668c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 47 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 43 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 61 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13be704de)) (leaf 0x17e2c45788f)) (.fork (leaf 0xf21642b849) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15226444809) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x16eed629e)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e895) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15369f28e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431823) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ea1d439865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1448d8)) (leaf 0x1622b448831)) (.fork (leaf 0xfa1742681d) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4780f) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1558fa)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1616bb296)) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1bc33863) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3983b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 39 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 54 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 46 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x141e7c4f6)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3646b857)) (.fork (leaf 0x15a2744888d) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x152874)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2844f897) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x15aeae292)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca1b432825) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3446784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x14ce9228a)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2b7)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61cc31853) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1c22844e899) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x14d86a)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a432829) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b627c4d893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f87d) (leaf 0x122814))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 41 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(start h 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13ae6e4da)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b21642b855) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e636c698c3)) (.fork (leaf 0x10ea1b) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x16c6d129c)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x14785e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac32863) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2644a893) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1d439865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16629c51883) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x145e84506)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x15e27c4788b) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x180efa2a8)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10c16f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14b866)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22c454889) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 39 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 42 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 59 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x140e7a284)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2444688b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x176ee62a2)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4d897) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1596ab292)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xca18c22825) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc39837) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14be9028a)) (leaf 0x1762dc59893)) (.fork (leaf 0xfe17c2b84f) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be3746d8cb)) (.fork (leaf 0x16224446889) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x18c7112ae)) (leaf 0x1d232462889)) (.fork (leaf 0x1e61ec39863) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4e821) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1656c3298)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21a433865) (leaf 0x20230440841))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 41 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 56 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 48 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13de74282)) (leaf 0x1622bc4782f)) (.fork (leaf 0x1b21642b819) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba35462895)) (.fork (leaf 0x13623445883) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x150870)) (leaf 0x19631461883)) (.fork (leaf 0xe21b43584d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1488e0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31823) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2744a815) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1d42a835) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x148e8a288)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc217c2d84f) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11018f) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x185703604)) (leaf 0x1111c7)) (.fork (leaf 0xea1cc29833) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1626bd296)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13e2744d893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc2d83b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 43 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 60 7 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x142e7e4fa)) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15a2744680d) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x17aeee2a4)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4781f) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x15d6b3294)) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba3544e85d)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14685c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1021842e851) (leaf 0x87))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a625449883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2bf)) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227448821) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21e434829) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d639c718c3)) (.fork (leaf 0x17627c4d81b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043c861) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2c45688d) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 41 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(start h 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13a66d4d8)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x16b6cf29c)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61bc35863) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x15069928c)) (leaf 0x16e2cc53897)) (.fork (leaf 0xce19431843) (leaf 0x6a054))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f636c6989b)) (.fork (leaf 0x13a2644a893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d439855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16629451883) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x145683504)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21742a84d) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x154878)) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1be27c4d897) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15eeb6294)) (leaf 0x1762cc5583b)) (.fork (leaf 0xde1a433847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422644b889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1722a452889) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 39 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 53 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x142854)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13a2444688b) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1518f2)) (leaf 0x1c632c61883)) (.fork (leaf 0x1da1b43284d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x149862)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219431825) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126e4648a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14585a)) (leaf 0x1e62d459893)) (.fork (leaf 0xfe17c2d84f) (leaf 0x110a1f))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23646a859)) (.fork (leaf 0x1a224447889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1578fe)) (leaf 0x1a232462889)) (.fork (leaf 0x1e61dc39853) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1822844f89d) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x164ec2298)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c32849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b62744d893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43d83d) (leaf 0x121892))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 5 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1418d2)) (leaf 0x17e2c45782f)) (.fork (leaf 0xf21642b819) (leaf 0x10e1f5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1922a444809) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x16fed829e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2f44e895) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1546a128e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619c31843) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21d42a835) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x148689288)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x10315d) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x184f02602)) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf61d439853) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x161ebc296)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22e44c889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x120810))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1f63d479873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 54 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 43 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 60 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14267d4f8)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x112a23))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ae34c63857)) (.fork (leaf 0x19a2b44888d) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x179eec2a4)) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14a8e4)) (leaf 0x1822e45a839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b817) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14d69328a)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1be17c2781f) (leaf 0x85))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63746d85b)) (.fork (leaf 0x12e25449883) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2bb)) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1822844e891) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1686c929a)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a432849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b635469893)) (.fork (leaf 0x2022043f861) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 41 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 57 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 44 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(start h 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13b66f4dc)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235469895)) (.fork (leaf 0x15224444809) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14f86e)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d61ec35863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744a88d) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15269d28e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619431823) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1cc32855) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x146685508)) (leaf 0x1622b454831)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x181efc2a8)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1021c437851) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x160eba296)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1a433847) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023c4748b1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 39 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 46 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 42 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 59 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14167b4f4)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be3646b857)) (.fork (leaf 0x19a2744688b) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1776e72a2)) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4b88f) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x159eac556)) (leaf 0x1f22e45b899)) (.fork (leaf 0xd219422825) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de37c688cf)) (.fork (leaf 0xee1cc33837) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14c69128a)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16228448889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2b3)) (leaf 0x1d234464889)) (.fork (leaf 0x1e61ec39853) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1c22844f899) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x165ec4298)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21c434865) (leaf 0xda19426845))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b62744d81b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 41 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 56 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 48 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(start h 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13e675282)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19623c45883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1726dd2a0)) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1566a5290)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31823) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10e195) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ea1d432835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14968b288)) (leaf 0x1762d459893)) (.fork (leaf 0xc217c2b81f) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c23646a859)) (.fork (leaf 0x11718f) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1568fc)) (leaf 0x19231c62889)) (.fork (leaf 0xf61dc39853) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x14c868)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce19c23827) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1181df)) (.fork (leaf 0x17627c4e89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3983b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762b45588b) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 55 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 47 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 43 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x144681286)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2a81d) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2b44680d) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1538f6)) (leaf 0x1aa33462845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x15deb4294)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x10d197) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021e43a839) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1622a453889) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x14ee9628c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842c821) (leaf 0x5602c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a625c49883) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d6334658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844e821) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1696cb29a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1ac3182b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62ec4d893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b635c698c3)) (.fork (leaf 0x12622c41803) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2b45288d) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 42 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 49 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 45 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35644e3429591b2098a149c0fb04850a4650688710dce1a12147ca01158e2a6a144cbbb12f2318c5be428794160592142cb930fae2eec4bc8b7c8503318c4c08b7c84f725d4133c9311341098e55686ed0e3d0986184830302c5097625c84c100aa139c0b3422f862608ba12cc16f10ca1e4c3c7425784fa071413842558f6a20b2129c16f0f261f743c7425184ea338c137424b881210140b3422d8fa208b2124c009189e2efc6108c6e848f272c6aa89ce848b2c0458181648487276c4ea8168848317640eb818304d508fe242858284732afc5648c928463291c118423587360e740b14231949605a2117c30d02c508b63da8b030f1d08ae41b8d3f1061045e08b811902cd08a61cb839502c5089e6438a2102a62892112c389070a058a111c38d0716058a110c35506b6059a10fd16d22f906de0db8f92843b06dc7c8421b836e3e3a10cc1b71f19085e0db8f8a8317062c756421583163aaa109c18b1d5108460c58ea6841f062c752419183223a7a106c1911d39082e0c88e9a8413064474c420783223a5a0cac1951d0508160ca8e808407065473f4201832a39f20ffc1951cf507ce0058e7283d7069470e41e9834a386a0f3c1a51c3107960d28e1683c702446fd419f833e37aa0f0c19f1bd106860d08ddc835306846ed41939b9a06a40c98dbe83bb06a46dd41d598ee25020e9ca931abe2a5a0e8cc050d3221fa0e7c953166d07362368108837f20dc6918834837b0e4c0b141bb8f5e20d2022c04502c504360868c7c83733ea47d58954836f3e1c0008f888367020c03c41a7960a2c1c0b241a398ae2de2017cc83066200bc19c419b9be637d4047c69b011e321a0ccc6b71901065673b816f1cf1064674987bb1d29063e7578eb1031b1f6463f418b9d4205cc75141019cc639846658e368127392c0808e4c8017002c72e8e4b1c9a040c0058197034a39740498e0d1c3a38bc00581a5012239740498e5f1c86391471b8e2b1c3606cc70541039c42331c71140939c9a392c7018cbb1c09002e0db8093034a387c0cb8e11034638040cf8df1020606340c78191032a062c005917b22f23602005c00b1b1d062e0c58d9c832b06646d34191832a36d20c7c1911b8906360c68dd48207066c6f14093834a065c048819f034238cc71a8e211c4638747068e0f1c0638146fe8deb1bba040c0c9818f1b7a36fc6dc8dad012636aa081cdcd1b8e372408181a6836f06940cb80911c8e392471b81ab1c5e387470781b39bf637cc6598df4835738dc7108cc31c4506a60d48da902d636aa0d4c18f1b59069e3a18c7c834b384c0b88e14832f02440d18dfe812306940d381970326063c6e78dd11b9236f46df8db91b5a02446d541a78342377a0d2c19f1bd9068e0d181a1033637820d1c19f1bdd06866eb80031bb1067e6f2816d1bcd066e0c681971ba506360c8818d1b8506460ca81911b6506560cc81951b4906660cc819b22f245dc6bf419b801636320ccc18b1b35065e0c681931b8106360c8818d1b6106460ca81911b4506560ca819722ee45d46be41978016362a0cac18b1b31064e0c6818f1b5d06360c8818d1b4106460c8819322ea45cc6bd4193801636220c8c18b1b2d063e0c68d9f031e06448b8916f1aed06460058d84831f062c6c9418d831a063c8b991711af1063e0058d86831b36540c5cc791b21002e63a8d828013002468b800a8313002468a800a830f0024689800a83030024688800a82eb0024684800a800f0024675800a800b0014651800682e70014650800682e3001464f80068007001464e80068003000464d800282df000464c800282db000464b800282d7000464a800282d331ec63b8c8e82cf31e463a8c8c82cb31dc63d8c8a82c731d463c8c8882c33104005415f987a002a0adcc3b001505664b8800682af25bc003415592d6001a0a9c969000d050e4b3800682832594003413f92c6001a09ec961000d04ee4af8006827324a40014137923e000a09ac91d000504ce48d80028243246400141078f9a001a07ec7cb000d03ee3e3800681f31f1400340f78f86001a07ac7c1000d03ce3df800681e31ef400340ef8f12000a076c787000503ae3c2800281d31b5c00340e78daa001a072c6d3000d038e367800681bf1b3400340cd8d96001a05dc6c9000d02e63638006816f1b1400340b58d06000a059c67f000502c633e8002815f19ec00140ad8cee000a055c673000d02a63388006814f19b400340a58cd2001a050c667000d027e33280068137198c00340998cc2001a04ac61d0005024e30d800281231864001407f800e185c002407d800e1854002407b800e184c0024077800e18440024075800e183c00240738006182400040718006181c000406d80061814000406b8006180c0004069800618040004067800617fc00040658bde0022031c54f0011018623d800880bf11e4004405d85fa001202dc2c1000101660b9800480ab05c4002404582820002020c0b3000900ce0548004806301b4002402f80d20012016c067000900ae0198000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc7611083328637288464343018b1e122c2c142fd8eee1de464942f996962d1c5a28b4902d21dc43b98c9285ef298c5348168857f07dc65781fa857b149c5ca8c82855f0dfc17c428995822b3464942878efa1dfc6494039941a0a1a013c039190631fc01385d9051109ee4be816484ab320415d87b9184e091459b40ed941625f454940eb8dce283454940a3906a347c41940658b3a0ee201dcbb301d900de57e8afb02c9009e5dd802500ca009c63f802d014603943288c81120600dc41d87ad0fae20e201bc027004a00b4051806501ca194401c8c8318fe2e4c6408903006e2ab401d80eb055e1c24567897704f60952157c03718fe009c012803b0072019401680a301ca320c5c98aad06021d8c370872485431d8c13d872484ab090c4d141db9dca3be2088c7d104a903ee3b3876905e903be354889281d7320c55682ae81cb044463e4065814631fc01c8c83006e00b401d800300520094013816b00ca2e4c07780e50fae03e2072cc8318fe2e4c07782bf1902320c63f8b9301de0a845568c7d0226241c4bb89a3048603940ed808f01f602dc3438c8701d60dfc0b2859505ee0f3415e41db81ca320c4bb82dd1902241c1508c7f0e3e1c7437380b901d6076c0b281370fae2eec5bf40eb81d63202179c48506390afe6418aad055d0af60e2857c855f320c4bb86e113461c843b1824280cb028c63f8039190600b401d8025004e05ac6408065057a2e4c1578c831726240c56c86510536118423282fd155a1abc16e816502422eec14b42bd99021eb463f883b18fa0af408989070fae06fa15dcc8112061abc43882c0855f31fc41d87d10f22201a032cc7f007200ec0328c8112062b64641829b08ca0bf455686a917260c02032cc7f0072320c5c98029005a009c01280370076028c6408c7d0226241c0328039190631fc236846508e62ab44bb89a304860c9c15d80b9016e0abc38e42bb82d6009c0148037007600e46418c7f155a25dc4d189d7057e320400683430636237c47488e7057609b40e38893115e324c5e482f286370b746418c8101ca0ad418d87b302ca04845dd82968577306c15d43438d0e0a42072c0e501c61c72193caad064d0c5627a8c9085e7320c4bb831505e50ca659d8d55167d0bce15589a2857b31f414c81128553446c0c0911c85372ab4194427b816e037c3b04263819a0a6a0ccd0510816414a0add0df21c22d6c5ae816881df236415740a3814600a40138037007631fc01c8c83000605ac5c98c81068e320c5568c7f01de09bc48380fb190e25dc13d8c83155a25dc4d189d718fe0afc64080ef04de241c1a3819911be23a4473826d038e056c3d6824301c6098c4494199868e3204077826f120e320c556897703321ee415a427b855e06640e2859504f50a56481890702190a4e1bf857a84f732043dc888f18660dfc2be42639836308c15540fb85ba31fc64186950d1e09ec49c80fb02d2059441d87d1100d06660718292820b0aa464040fb85ba320c34a868f04f624e40b2879102d103be6418aad18fe23643e980f905e5028e01c8c8318fe2e4c0138025005200dc01d802d0072320c63f810504c6320448381990052009c14a8c7f055e009c0128029006e00ec0168039190631fc082826301462ab416e800302d61c7c15080ef004e00940148037007600b401c8c8318fe041413182a1155a1c740518c81120e000c4bb89a313aa03ec3dc82b481df25dc37381db0fae2eec5bf80ef0685066663e81990ca22b3c15e43498fae2dfa154c7b905510d1e051819918f90d16811903885cf1f5c5dd897905cd0d0e09b816483b71c7c3738c8312ee1c7464089070f72076a1a0d09902ea426a19fcbbb17090c968a18324852b00dc01d803919060a5463f433d8b2215ea19dc89719010cb624585788657253c09b8b3c86531b844bb8a991ad60aca193c6ed18ba25dc54a42db85b6453a192c2db22990bbe1778c8686472d1c5a28c9284b31f443da8258862b313c63742f598423064649410585ea06640828314863b163c2c0431b98fe204440f880484df09bc66d826a862b0bf44818c808603320c1218979134503e663f880501f2200a17fc94902aa2ce46b98b3c85fb2b6432882bc85830b0464042fb8db61a1217cc58f0af50bde16e8c8304f624d4643859d07750bd665c8c7c85e71bb44bb87211346037c12142f18b2a15f2177c3bd19e20efa176c83d10690b9e5bf8d7516f90b8641e884119250b7e86f84eb21c10b7664189a11ab2267a16dd147030e4522166c7b9166d0af615e8c7c85132e4c3eb8288858b17842f18aad12ee0aca076cb9312f203b2160cc270f72223215fcc8313b22e6c4d142bd8eaa34bc3ab415b99020ad4446815b0577308c64942b990e221bc0b242b78dce1c7a076cc5b15f22e0a075c0ed01d6225a153c7d71709098e55682a711b2098a149cc8313460a4c15042b59902225c6a7888e85671b84158cacf15290abe47481c504d9076e6408c8313460a844ea848b01f6225c44781db01da30cc2bb816506fe09ec64340fb81ca03ec0b442ad905a350c41742ab93ae2764649427b84f6320a154cc81184e2f0c446887110de09140b2894f166d0a9e137810d11d20a9638f8d2f0e390a8e0738168854331fc4018d431001054e64180e7048605a40a9899e853705640b442979392)) (q (ReplayFast.packedGroup 6 0xfbc7b743d987b23df2240cf4708ff3ccc23ecf1d08f73c1c23ccef708ef3b8c107ced1040f063c76041ff9cce06a20c7c3c7031e083c1038e891cca07fa0c7c18f1d650f1e72783b59c4a38e20cdcdb90335087e6db819a83d7087c0f583b522c507ae0f5916a843f087c1e383b522c10f1e0f5916885530aa488c83c722190aa6154912487b70f6c88b83c722150f6e1549122875f0ebc88a83c722110ebe1549120843b08741e59096843b0d04852421b84360f2c84a421b8682428a10cc2190796424210cc341213d084e109821903723ed210cc3d31f85084e1e78fd08423084410981b91f65084e1e98fc084230f3c7e7420b841608440dc8fb084230f4c7df420b879e3f32104c209041606e47d7420b87a63ef2104c3cf1f9506de0db820907de3dda104c3d91f09080610e820107de3dd2100c3d91f05079610d81e507de3dca0f2c3d91f01078610c81e107de3dc20f0c3d91efd07760ee8213018a3a3410541dd831e3ada0d4c1a9042208241008e8a8353063c75a419b83ca0ebc0cd81e1035207741ed447395b211cc63e43eba0a2414c1b083ea88eb00044c3894f12550e8e0b6868b0d090e7e41d839e80f305b40408078874300041d1437798fe20fc1d0437582da0dd217ec37f0b1e0abc671858085f305ac1bb42c3968a2d1c17e82f882bb00041648487058505160b7817702ba051217dc16d05f50a460b6829088e32e245d38b7e845b05bc11643ab819e05b404e838103860eaa237c7211a4e1c9a235ca931a6a2a6a233c26d19aa09c2231c57f1a0e15ea22ec58119c615ea12ccb0304b1116e44a8c8088b3224464044579126320222ac88f19010ee61dc8c8688a300044954187830e310a0c4c1890bd111260b886d8888b289c643443d9446321a124cacd049110e600082c2886b0d1c63d86b888632894643442f82ea2b92216c9a7190510ae0b78144876f0edc64343bb8776321a1dec3bd190d0f061e08c86877f0efc643442982e61f3a213c16d00f10cc61988c82806b05ac01a432f865e320a037c00300dd10960b7878e86730ce46414337866e320a211c80718fd107e4018c7e883b26846414419831231a220bc9a5190500260048c6e8217042c63e4109821231f220ac75b18f9104e0b6868487ff1d7c63e42038eaa31f20f3c75d18f906863ac8c7c818b080c0628e6b020239847318e6d0ed631f47268e511c76068471080d91c45040e71086fd1c4503161ff81e71c9a392c08181e71c960ffc06281a11c7a38940f283af033607840d483db03ba36dc6538db8820738dc71d81030341031671080c51c45104655386ed03a50c6618c831f02c5035606a80d102c5103e76f88431dc110362478162821f043c63e41bb907606ea1b3c22b06ce20fc0b4440794ba299464943db87b6372a0f3c1e71ca90f161e2913a88030f1489c43ff83ce395a0cdc19b1bed0ebe1d78e0687fb2e9c5c041fd9346320a0fcc1f9199e07f21fdd10f176e44420fdc14d00b207ea1aecfff06ba40021fccf2f11463cc21f9d051149a414a1f8cf2f11523cc21f7cf6d03c63daa1f6cfff13ba40021f5ca5f19250fa64468c80866b0cd464143e799060ce4652833487cb0b541dc43e3990e092c643837b08760f021cec243073a05a21f0c0d70bb609da1efcbff17f2324a1eec2d50b3a12e214fca49148a324a0f9c2d50b1e12e20f4c7dd0fc605920f1c29f1902242c63e41ab83b2075c0b141a58f7220b20cbc48b0a3e12e20cac16b0c4906463f687e702c9062e64087b1113a2242089c9f713e6059207fcc7d021a32e40894093880e100c6484091952a3594548400b87ba0f7c0c58191033e3a440ca81e903c6002c0488197034a39cc7308e751c4206ac0498e231cc61c0c6fa40939bf6383c0498e231c42398c7308e031c0a03fc3958c7c812738747058e1b1c62390c0498e5883c7078c71581f3020238fa0f4c1f3020207a47218e5b001639d21efc18f1d750f7675e8ecc840b063c75c419f840a0f740f38e5b033e07a472243dd9ce2079c72a8e4b1c9a39bc7318ccd1cc1079e0cf8e411c7e06ac0d0c1931c4d067e0c981e31c59064e0f383dd07be067c0d083db03250f7e0cd8df887bb0ebc70443db9b8e195c6e443d99ef2001c7bd43d39f6e00147dc43cf9f8a26547e343cb879631f4846847321150f2e8458ad921190f1e88182bd22090f1689a859322650ed68ae818922bd07ae8b2800922cd07a60f18e3103d60ebc0cb8e0c83c707a41da819b03c50ed61d78e0a8767022c5538c868763120c12e423d9e5e08f479843af9c060d1c70243ad9cc2398c3bd877502d10eae0428078875318b438f43a7955a0b721d2c17102cd0e8e171831905850e86319880a873f1ebc419439d927226a21cdc89f113a090a1ccc00106160b24161438f8d2621fa1c6d0df09de43821bccb8f16fd0dde36e862d0c490dd64fe868f0d090dc663e835106df1b6c36e816486db0ddc4ee8c8286d720c41b380ab02d10da650f8c8686cf20b4079883086cb0de41b7816686c7240c3d9882c86c34144829819914ce321a0dec38f03790d7e5bd8d4717050d4e4028c7e86a331f43ac80b9069f1d940b4405d99060ce401784c10972017402a8166869b26244c781648697139c27481668667031c0648162864f127c24e8162817331f43ac80b90ea9) (ReplayFast.packedGroup 6 0x2ba4194441f91c2107a30ec19b043e063c20781da86b32a9c3758a9286af0d5c1ac8c908c372a8c549461986ba3fcc7e98fdc8c1f0b6c25983250c1d185e22a8d4b07d1185644f86a908b1184e065827d0bb6119a306c97916fd002e10f8ebd0c1a002a2d7d0a715fe42a210fce85029e3a1a0cdcc7f033618ec10f45ab8b5616bc6434611a0fa113c83d460fa2b607aa306c19f0189182e37986af0825182629a85168be72b3c2f946078dee192c2a1446b98ae11aa023c047004e00d2179c5ad05e51016044840502cd18166138af917e9180e37b864b032917962f28b3e8c0310fc21945ff8de61bdc0b2456998a615a2129c165006e1edc12945fd98ae2bbc5fa45fb8ece1da464945f9990e0b5c18dc699063517de57c8bb3184e25245a0815713a117d663e81690c8e0d422f9cbbb0ca206441b5441598fa1d8c354841485f71abc17d45f197260a9a2f7c17d0bdb0a6413742e585960b922f5cbbb0ca2271a2f4c1fd02861072172c2e50871113e2f48abd089e320a2f4cabb190d029e05480a70e39179e41d87af105d17960a08b368b0b16842c285828bc71dbc3b68c928bbb0a6463e45d590761eb40df442d9906090c21645d19902309c2a645cf907605a22e6c83d1061172e87590ed05be432c86945c7925e11422cccf2f115a3cc21cdc5250b3206220d4d0310327411482d40ef9902090c1cd80ee8203064c08081a88b8b3f747f945c39dbe213c77042ef8f32074647081d08113321c044840905dd106e828841b20a517063d78b3f01fa20d22dfd0bf21a516f65c98c7e8b770774106409f834a1ee404f45b99e0a3c322dbc5910b05157e4ed855e8b6b07a42d345b39e5e22c479842f7a0a20bdc82940b7819a02dc21840f588ae03d41f445b192621142271c28d053a138a0e1c1c10386058a173cb9305cd16be7ca82d91f2d16ae7ca82d71f2d138e27284e28b4f1e4421245a58f722ed40d2809f813e20d2216c169073a24e468e842c8b47194463e454d990222742a6459b884a05922cbd04920bd163614c817d04d515d65c48b91192515c65da81a48adf435c875456d92a62ecc4e8456b896212bc16d84b303ba0c94106456997720022271c4e31921159e44f81688acb227c224456397261f5c5da8b7c8ac31f443ea81648abf320c31b855d9726105e0fe8d51082d156e3468412815718dc0fe80ab06a5041e08380f708b515660e285950af1155e34c88e10e3d15563eb8c7e8aa732043dc86b518620fa22a5c8d90a9515463b186930e4506c60d88c808a9f2a8455883228a9b1ec422d454b8fa62332202cc8705a610141e045498d521d8c3b045478c5e06522a2c7e90fca0592061c465018610ca1b5c9c7139604f41b545438c6206522a0c489090e058a29fc7eb0a732eec5bc44a581aa1292298c6950ec61c8a297c169048625244e8452b95d62bb40b245278fc223321cec39d190506c6354889f0676350422b41ad835a06c4125452196922d2c0b4451d8fc22e3c5c2440d891a1032163c2c7087112b61658438895702341dc44a781ae129623284328947163c2c144a1811a321a24dcaf515ee059224cc4991552113c6434499955e320a16bc2d7127e320a240d05f20c206648229027206111fe6438aa3063511f6816904088f7401480d44799fb23fba1eccfd91fe90f3e1ec83ce88ef3cd47a443ef9e6a3d3a107c20f1e3d0f4e7848f1e87973c247924207840e3be210ccec31db1085e7618ed28413082487284ad2199082610484ad21a1082610b8209095642ba10bc3cb217908261048219094e420a104c209094a41b2104c20909464162104c2090942410a104c209093640ba104c1e1093240720f0c1b907de401a0dcc1b907a63fc20dcc1b903c2082410b8f9c837306e47ed41e1878e07842408f60878f0f1423f8f4a878b0ed423e8f36876b083c23d8f20841f083c23c8f0a841f081c23b8efa840f063c1078ee6831f063c1038ed4836705b400982230365063e0ff818f1d890d0e0b686a50685085663386c08327064c10a41a9832639440d483c71cd107fe0c981ff076a394a154c2a9078912d615484b4896312c425a451ba1b643c228cd0dd21dd144e86d90ee8a0b42d486444ffa16a431a27dd077043913ce826906489e3413c83144e1a09a418a26fd023207513767fd901089b73ff480844d99ffa404a26bc2131fc906de7aa81b689ab3d5c0db44d19e5a3d0a267cf011e2913367818f168017002c77842159ca207fa0c9c215032638a210ace251c7907ae8a981ea841b45440f54205a2a645620eed15122b103160628eda801703140058edc833f077476340c5899a081410a820d018a067c74744cd83ba3b2a25bc1dd1d9107ae8aa81ea85b7451416d43c5a2620f1225ad12f078910068968400896744ac20042a9a2020aa2258d0ff05510f6e87e83da895f43ec1ed43afa1f20eba256d0b9079712ac855421da112087210dd08704350d0684283410796424a1a0c341214112ae25384ab20fe0f2c84744ab86824272253d069094b4154251d03f094340ac24dd0190933400c1f7cfed07a706e47eb42139f4a084a108cfa30421082e7cf820a879f3e6c10441b9842e0f3c1e98f9903723eb21e9c3d31f750f3e1e78fc8836f3da40db42019ece08020f2cf6303c90f667af81e0842f120410b83d91eba))) (q (q (ReplayFast.packedGroup 6 0x3160628eec8cef3b7c7708cd91d9d0e0e80b9015070627e4643459ba1be19dc870449b8936166a0d9cd63152d02fe05f81b28f1f2e0c6a28b788f1b17840be82768f17320c21d82d5005d1e260d5871308551a2e089868a8f0f30b400445fd984e216c60185fc8f0b1bec01c8a908f07064441646df8ca21d72293cc5911f21b7c29343f3a0b641741f9903d08f91e065dd82a68eff09f4199826c8efb1d842398d0318ae1b023bdcbb50b9e1f5c41c476f8f722ed459b476d811a07d23b0c38313ea321a17cc06b05f1039e073871c88831104648475f84fa032c136475d92060692396c0df0e591d6e34a87630e4906d606b85ee835f06bc0da824a85f307a417c43bf990e0efc65a83c08eb309b466282728eaf16442bf44d189a23c9c78c47558e26163c22e450593262dea06fc72101be1c7a27fc27d038a09da088cbc3022105160a58144843b0874282420b843a13fa0f2c1e5041519660628eee8a0b196428243418cb24312109c34120ae41c2108c2110b56084c7f3475384223f8a32dc2111fc10d061a0865a843741d410d472f81b61cba37ec199190e0bdc425884907d51b8e06c86e318f91bee06c86fd18f91a9e4748c7e8657036437d8c7c863301ac03389930d990c5e18c8163081a1a9a09bc137129e0cac6a08b4085cb0c5c1c282e48d930e4436444ab990e167425546078faa181a30ac61519010d4603a83508b6325d42d84665890e0ba425641b3801a06ca129c07304a5125e18684970cc919764ef836513c2197233bc4f90ced0e86246837d05960e8231fc63f190d1ace42c86890d4a104a20bc41719050e6e225839a8b27177c2c98bd70af9075616b81d4843312dc10c42918d1e1acc148401f803e0064125475183c6185e30b8c808e9b264c4c881648e972e4c2f447498a4a148c648406380c63242193c3270af11d1e19384388e8b1bb43a1c8f710da152a3a0d07304351ce6328882c8e672bfc57c857880a7014c01a473184fe09e4648441d99062e4c31c841c8e5f03740b1472d8bd205a2395c79708491c6e2f281688e33176c2be4717907e20ca20ccc0f083116964a585a502d11c5612981648e271244249816288d311a4219425380da01a442b82528e23033c069816289f713ec27f470f9faa3f721b6c37306da3242386caa7190d1c2e5538a968a3b2b9c5d9851c8e13416c383c65b20de0d02382c7231a321c922e7c83f0b9d03963f088d90e022332012c02501c91c06435886902c904967318e61024a188c63e46e58dde2a4c55386e48dff262c5678a908def262c360436d9ffe0db48004373a0023ffc1b986f587da320a378cfff19fa4002377c9f906fe321a372c37f190d09ee4c1827a8aff15e4682857e8db72b3c32889ca8db31c0437f80368daf31f456782028dab1fc457e8b788da72b3c368caa715391b3e64086ad1162115e22b8d3d08b1073e5d981ce8d6f1b9c34688590d6d1b365da86cb83222de2364c37f190e27e420846c799023c641fc8f231e71107e63f8639083d1b1687584ae8d872b3c63e46718dde19c2360ca9b1a662a4218dcc0506351afe18d8c868d7b16542c146bb90761eb441a46b993fe280c0b246b794061acc20943f19e5e3cc41f888b319251ad601e83308d63167416983b08d573cfc78c8f228d4f0b8c1be84ac8d43034c01a461b93ea186a34fc64f0faa1a7631681948b3316642d981688d3727d4345caa715251a1e0678684862b437c870838d06290c76641851f06390f9624c8aad154e320c1f28c868d0b027421340bf817a02fc0b1467789ee059c5ad86768d07196486144a19546128434142cf859e059a1decced07791a0e24c8aa307791a066148bf48cff321c1e08cb1077519f65a08d3f16750e8e64380b7074519ee4368c2717e90c766418307063919e60a581f48cef000c0b4467599060b5402e467392a21142338caad152519be0a584b88cdb2ed42f8c9810be104365c98b848067043401981088cd73fa4804900b07da3f5423c434f8ec60d3a334cc8305aa147c19841e798fa068469581e68ccf25dc08ecaad1529046e08d811d192119961be82e9058d0cb62c7832c8cc7147c1ee43b7990e198c1db462b990e0234315859d0cc733fc1dc4661990e0dfc2ca83b88cbf2b3c37c8a908cbb05cc0b445f9990e30142fc456b87f615aa27dc61109f50d063088340896f087c25b43cf8b560f3a105c5ab041508462d5821089af16ac26b419f843e067a062c21f018906e610f85ab033606e2107c21f0336083a1dac21f03360ed20f0c19b043e16ac0f0901a878f087c0cd83c6878b066c10f83c51e91081e10f819b040d063e10f819b031d07fe10f819b03fd040610f819b0201133e00584ce899b002c26644b187f612c2154c3fb055112d61fd84b487b70fec1ed44af87f612ba282c5af0a0913fe2d784fe8437184410d421d8c2241e410e465b8b5e42c232cc5af21650b6637286e902c90b5e16b82d9190d19560bb817b02c5194e0c1818502c50d4663e80770c8a0d42087cc7d08da043c086809d00a2058a320c8fd0fd623322d8c94f0b6118fe21e8d5108610c6e553831a8c6b19445e189c6866f320c1ad803f066d18c6185831102c518ae643808d0b3a0eda313c27d08cd18966408c270f72116a311ce630ed63982310cc87205206640d4461f8a42) (ReplayFast.packedGroup 6 0x137462b85ab131605643738e4d034e04345c28fd5005a2e245c8865b041e3fdc79d900d1e9a0d2c0f284df1fba3fcc8048849206e13c40cd853309ca018422f852900be00bc0de8097024600920cdd067051e1b0427d903d159a144c82483f120be11dc3a083cf0d0611e486b847b21d640cc822905b0e0e42fc86990e707b60aa416d85bb0b6e1644192837f0972100481381ef1e0a066a3f6c98b1709041634f86e118f9025604a869f0dc6142408286e10d3d041663e86ed0bdd02560e2869f0dda1424286869f176a1b8c63f8af90fae09ac0f181bb190215c43dc809f184e02542f281690fea041405d86248d3f2a9c34f41118ca204423d9c14b08551b4e62b874d0d351a7e0e286d315f231fc42786d31096214c4c5869f0a12035c3eb850d176a32043d9882d04de078c3f686d310ba212a3f6c1050fda1ee43128949106a02ec2e748538da6212c63f88530d3e32043fa885d8a12141c3e848539312263c15c8c80909f1b4c4fa884e90a30b8441947f58fea0ae2427c6d30b5e31f2426c6330eca11ba2e3c9470b8d030e1c884430185212e4fa8c5703a504364bc810c8a4f21b4293407780ea01da3d9cc590e8510963d9842481f331fc31c8b9301f10d9e0dd81690c8a0d9a417c94913be2722416c0d70b190a2e145827904e51b4e0e286d2903b318447b88cc8e6f23c448285748da7141c28487568d57262c32ccacf153101de03b8414814b029439141cb8fce1ecc0e545f5954e1c7a259c953105901f6327819480ef01dc03e861c882b10542fa407580ea01ec30e42fb8d1e0bea228c937129e11420a0c14109650ffe03e807b069e0ffc69084148c5f3cbc11b8f308c3b14845a0832912921ec40b446119862073a2d7cc570b57262c369423b847620bc39140438e6e05a2013c0270085026e04d871c8ad72d4c5ac8c928287050c0b245478dd618bc38f44b3939a34844e843fb8c9a151a1d7c85905f50e0e5ad816880bf320c2208c910672017c21943318332409a016ce61024a00b40b3421f813605a2031c4b306490186198833500c2018a06cc81d01b21872104c6ab0ad5066e1c1881d01b219641fd821f0b5e18442d5819b04120eba23dc38308f5137e1c184de868b0e0c1a2420f81b2207410743b581b220741da43c781b220741e343c581b220741e2420781b22074103418f81b2063a080c0d90201076e40e81da899f2074267400b903a002c7808f1685b71aac16d43258d560c92424c383203d20de40e8efe8e7b207477e434b87064082017cc830a660d2c220802e8e6f25242978d21139908c639b873d138d050e01b87b7166d029e053823102d2050c2224043808600d22b3c89d0acd20c65538c610dda2a4a417c44f066120b6618876e8c1f318437688cc83c308d42bc41b9903a0e0c06c81b908f6208c0f044b58d5612d4307482b9e763c141e948298ca202e41b54827959e262c54a4233846632421f7c3ef03c91f3e0a587ce904b1abc40b48239fd21bc2355cc81227a30cc89f44cd903a3bfc26641af9e521aaa0d6c1ad035e024a11dc7231a361c9a11bc23b046e059a410c5ad18661dba40fc1c50ead207677981c71de9206e2c783870af1202e2eb8387065915de4058576897b130466784bc821704ac08548198d06435a40bc987131a059235ac44d0d6920565c98348832f0b540cb48138fae201a408c477079d0c766418167007e0c7233ec2d50cf918ee31d8c7e8cfb163c26041598dd6263434f413f827e056433e462b889a18aa0ffcad10ad105563a68b78820707fc06cce211c46040c06c8c7c827704ec0aa867c901f196c7fb480b9a1615f221ec48b0ead0da664383691aca10f20ffc1ff0202188c72646079306181a404c08f011a10f2403cb811ac62dfa3afc1e3118209ba2a9c5db0ebd00c664089030aa500b60168031066918ae64382d50c55110621b844084bb059c169825c8d872be440143659ffe0d9480046718df62ab43388a9d01ae1b0a402c1e51e723d3232ecfff0cba4002210c6fb093210840e948039776315c3c78c7e90030df40b147fd8bfe1bfa3facb05129e1fb23f8c7b916850c6e18d8c8680830ee402083c083cb19640f243cf8cb20f3a100c6590401135632c84d4836f19640db41b98cb206e20f0c65903c11fb6613876e8da71b8436947e98dc22ab454e47e58932262c62b82b28fc7071413e87588c2f320448187b90d52185a365cbbb0d951a0650086808fb710ec1bd84328fb335ac54c429b959e0a6a395cab70c721c7a0e5caf30e5501e60e58397013a01e23eac14d09d212fa2dccf3d0d560fe42dc46378f6e320220bc41b05ee000c1a5439d9906090c1ce8637082d1f462c885ad072207142c147cf8b3a07d23e6c2bd161a2bfc25c47178c921c5a3e5cedf10a63b823e4cb371ada2ce23e3c4cb2195166e86f90e116ba166a3e2cbf717fa08e23e1c649107e20c23e0c00502d11efe0608c7c8f7b065c28f87bb80aa13023d3c1e304e51d76325875c893701a403687d10f2a1ecc24d467b98ba19ea3d2c981154611aa3d1cb8717562e123d0c86510ce05923cec1e304e11e6e3cc889d107610a23cbc1e311ee095a3c8c7b708491dde62b89810c351d6e42d8604851f315c4c5828e8a631d6c68c85308ee31dc43bb815a8cb33d6c3538f58818b196406286771dad)) (q (ReplayFast.packedGroup 6 0x92c1de83c107660b3a451c24502ca00e423a48a193ea104218dcc8713ea0c6a44dc0390bf902fe04e80be8083010402e48998bbe0a0444bcd7116f50e766418977073922565da880691272bfc5da878e9123215c21240538caa014a1decc87077a0eea2dccf0d19023ca42dc411d93020472447c699154e1c8a2a1c1650bfe150a446cc7d12061b8432886d689cf040c25b8ed70b4a139a445c591090a15e21e2cf1b078915ae2b590de9113103c63f474f868e1d3c0844669990610ec334488786f61292441c24b0cfd07be0f48b8483bf07bc0ef87588fb31f6433348818bb21562274c14d09d212ea395c68f0e550d4e31c83528f771eec25c4879848a1e422a9c9f50aa51f2e1a284e08e0b1a3c38245c38b861f2c0b440ab8156320a43bc62f1021108e2e7883881e303c421142dd956e18e416e414982fa178428b40178292054400b48758d2a1c1222ac45508b2353464047ab98c2262c28e42038cae015c10144ff8bb2030427f45a78f56169a230c461086513fe0be829909fd1f0658085b0846f22b43e082368cd72bfc5bc45898b1219aa439cb411a822cf2365c1030d952196806834a847b20441fc823c90c312142d6857a841f08f4107886090c70fb47ea486187f22042365c2190b4914a62948b7885832be416044f7931613dc365485f99021ee404f810787d2041c22d42c19902309c3dc82c10c4a027c083c0bb020d217618780c290a716440e28578909f078c13745a391ee1fac4274009959230bc4828008820f2cfc2f2810702d108162d186d683d708140f5447f926211fa427c8d70c1d211e5538658825f04bc731452f848614bc32382468437416c10d468586fe15621b9c37304350cee3a98ff681d308a434240cd81d2033422a833b0cca071c2be45539802154a422ce63050e398232cc6e10cb115160e282f0834b15140b2864f11ee0692106c7b90bc907760ee820c8f5f1ebc59c482598fa209436b42f186fe0bc241bc845108e324a3c4cd0d0af111a618284688e7b040410b46dda01a1ac233dc02702c5154e574867a8a6f012c0374527a096417a11ecf051e320f12119cf2f1e6208f41194017802e004c3c443ff87fe31f205fc013002a02fa26fc8d90a4d1356033853687f725ec36e83fa893707142a9448980e621bc24d4145891207040a2421189aa08420dbc1b70421135e26a84d685b706dc26b420585b608120eec2db03b90d2e1a584de8d6b0d2c81b46b1869640d2062c0c5106d08067a982008ce33bac39e466598663202053c0a7190d17b64bb867081a3034463e445f920a117a2d7c9f50b5d0a3e5d9828e88a32bac22845358d6a320a243c4850bd90be603382f8803b008400e86b0875f27dc29a41cb90ae072a0ffc68d075d02f648681fe80f302f403c42e5890e0b92310c37d0cc90dce1b986208ad715ac870447b88f211ec8194323858610bc191484b8b2215e2308c7b70c210f3e20b90ea878b0f141e74417882e437a424cc6113162de21f7cf3907dd20b62c8882b8e2615e22b6cac70ad9207637386eb02c91bde2c7857e87972b1c37b41db83b60f2a40dcc5710072a8c4c08a9a823f047c07f47f59862254457d876e836706cc54c41938326086a3f6d00b1091066e2ed819a8fa31fac40e436f869e0dbc39245eb959e17aa3e6c2430db51f1e731812b1cc10fd623683f48a6f01b429b47b38c9220ca3bbca9f15822a6a097ce61025a04ba3adcd2b03151c6e6198c2709f30e442bb44f78c9e00da1d2d0df21c2056c27c84f7074905064a48141168106a60d487068de313dc26044d398c2262c26943418682435a0cdc461060a066a363c71310351a7e0c88691929e18d2337c64703cd17ee5a885fa814b029438f466b8b4215ea305c8490de219aa2f6c5db0fa11706242881e8283055c0a045bb9ea208022d5c5df038a1d622d2cee90e79134e5be8d6f16f1131626984c509790fd61cb83f48527165414945358d2214d22b7d009109115a637d87768a6f1b9c345453590b2182a1fac09d07e9105e20b90e08853227421440d581aa1a12299c1db1e1d14a63e68b7c8a1b076c1e9450b88ca1b7c63e43ff8d520ffa284d009109240c217ac2f517e9141e04f847689fb18bc002859889cf3c3c27344b58d06449c25a44e79e321b1c791882a83cb3d340f244e583b63c3c79144b5a1ae43ac25784b4825f04bc648433d95fe2be419e44e39316200a266c2e3087113262d085890af90f1e1e383ce88ef170438d40d181a2027408442098a261a0c2b7820888bf30b42b4441789ee13e40b3440181ae17b21f9c7130ead0f6e47b85d486e740cc82283f30662416a04acc610df22b3c04a428f95f23164147432595f616c2147c7e1021906f6602875a83370e4422180cb086504162c8866e812b2a8c4c08a9c80c311e423d405f8d5a30c42d2876e806b215c42c8164805f26045c240258a120094283881e804b1a7c37681c5004900b632b8034804b1434284869f0dc609bc0f18ebd033e03142668837012a14dc7678ed718fe103c774873d1e2613447a281b70fae14d47f4850709fa142c5da826d04f209fc13e8e370206085c0ed8f0f035e3d4410082111902175408289f51e323c8c553802518fe1f5c5da8b8f15de315c3f64025a16e12f416f84e909ce1f1c26284c9082e138c3d9817506e6) (q (ReplayFast.packedGroup 6 0x6da475c8eb036d241e5c98c5713022dea17cc98f05f1240608084b685f3193417c47f199023c641fc87f087cf0b441f3437d80163c4c26842e386fa0b8a461c86910d6230a3e1c03716f11c5e57c8318876b2f0c42f423d876a08f204dcbc30e2d026604c809a8a6b2f0c3e181bb02d10f166418c8705aa0e1c02041058926041211ec23d07890ff664182d50a690afe5c483fc80b3016415f458389d613020d2cbc3034910ae2ec859f0916160a0a8c2230ab1051e0a38151093e10aa441cc8706fe220a305c60b0add1c364c586ef06fe1c3454e47938df61bb4135471987221c62212c1650f2610923f6c7b90e0d11e62b787ed104611e245ccc87089a22e2160cbb5058123fe63e86f30d5e081247ec59110c10bee43882fa86f32b9c1bc4065990e0214032463d98ae06f2158c30702fa0ac206ac4950bb223f2009c015002603521d3cc830c7a0e9a190c3210c4123f60e286bc91f71f0c69e87168eeb398c73081250eea1972040c08f01021c8a456c8ad190123d68288a5f20a51af61bf86bc8be3315c2f848ef99062adc3a548ed889e10ec413452b8f7220e2290c5210a5618da0dac5e1036915264818651159e152209ec98b02792396767840f11c923ae2dc85ba91d315f4687857a8fcf2ab40754413941a104a2adc24b0ab6059a281c66510bd0d7e4ca82bd0a060d7a017c7e718ae00ba26dc57915fe122c45842e986fe058c0d582e889b3136426d88231fed1b7e567894f102e271a36dcbc30dbd085e08182168bd719444818acf131615241b5413d8bd62eec09e86da8da327ac368453d98c214f2472ced70b49237664380930cfd1c1655386e70e09236e1c38718918731843a680370a7910e6186843881fb320c189853481e703cc07e8328917b2cec6b88b388e97320c31c874a907f2eec4c58b7c8fe716b424282fc8157320c4c08c7f19062e4c0554269860e09a23f8cf271e790d4e5c9835289fb1f1c27e479b8f5a1e6a396c34711190bce1bf82f28157320c556863901f202ac39647af990e0dfc2ca83bc823b318408e4729954e1a6439442e1954a2a7c170470b93ea1c2a3c8cbb50fe11af62d686bc85c70b8c163452f92f214ba3a1c9f705f5191e32388c28c1f23643f0860e8d131d3434446f18e021f42072c8f901c914fe4c5853e8d132a546b48a92849b1ae41e5401798fe093400b88c90916224c4c889930e023202320cbb3109117b601c85ec802f093400b8c7d01a6033c389432b931622f200bcc610656005c3204609990e092c1de453d8fd62ed45bc44c395f61e3a133cab704cd042e63e804902151016055816881df2e4c07743fb834e2de212fc58f047d09361268c870b3a097a134c51f0c11097e134825f0afe31841958c810e8631fa1f0c2bd0a3e2e0219ac7f307f50ac628f853d0a2d099619c844f04c908ee344823a84cb0cd431d83e70e41096e4bb82b0849b097c132825b049a101463e83e104d2130a356c0370f21130e4508756804b147c0128516880b31fc20284df1901101612f82690ead0b4e04687cf062d07ce2c781f305aa2d342614195932606520d0c2d30de102e6643858f080902a605c81a1015205a2212c561084918ae3158c868c8b1c4c0b18229099b0b24266423f8b5a08fa05dc45b01760fa2050c1690b9e028441942dd85ba320a115c645107e08aa2a6cb5d0f5d10a63cc842881df260446d40438d5a292c521403d8362153407780428023032401e801091b71f84630889691af235c0f488d51326225a46bcafb13222e0a46ac1e9006e201a469c51f176a0d22309c1c50c25141662b8a0b141a00e40f4850491a3262c3eb8bbb0a51233e3eb8af9176a2e02141c28303110d2615e834918fd1fa656789770fd123366408c3110bd0fc624481648467012407f4149861e05220c0c23303020fc2463c52d0a763242461c9db048d230642181be852f255414b453f98c214fa19fc98b067d22fe5da81ba8c870af428f88968c5318a43218194917b2be4458cbb316f122563a784588c030dec30047898f1215f214fc29f112a0ef23c0c7d70f0121e624585d9103d18de33285ad0c6e0ca23e4c7710ad51c9e33285ad0f911a8e49c89aa8cd3320c18786688d1318ec39344138d121a8c20940d981b231fa274c7d519de13a22d9c5b319010c062ec83008b6b11943ed419f818a3af40cf454384f6150a1d9c9790765014e03685b48023004402944e780d221e2103c20709cd02ae0558c7e8f5301cc3d4485589162bfc5da88148c37317430d48139776204a00bc8d918fd003e00780168b4721542d1445788ae32023a7c1e30e9d08de45882368f8327ec3e0455b81160ef21efca0d0ab50256089809485eb0f7c17a405b8fee20ca022c05b0056011245dc6a711b209c23d4cc7f03d22e4c3d448b9990e0b5425548b78ee605a23d4c793083d16d63d485b491572be445548b5959e024236ccbb30db2212244bc89716f922ce57f848b17661832174c0830d0d0576174815c8b1b06ac388858c8e8f1d1c0b148a198ba2282457ca03079522ae62b88a99766262c3c748a788e6119454a47cd92ee1f323b6c27d0b2a07143b648a58bbe315c2bc489594a2295c649478195ce22522f8cbb515f217c2383cbc30f91139e27381e48767069c5c987808547417438340a5814a0a8a167c499190e) (ReplayFast.packedGroup 6 0x1ba675e81028cff43cc257464d931622c2197c32f190518a62c7882a8abf163c24888a48a87216442b8035095b07a4326854288f7320c4bc855e883300dc3c743ed82ee18f20cacaa511c6106208fcb931302226200acc8111de31f414c80c1002a09f4128401598fa0a6406083ed0bb6262c2ef801518fe05fc03c86550002238426a87150dd631f431681950e52195c08f43ed91de31f414c80c104ad010e4a98ac700850f9e40883d188f61c22119c75304660f9a174c8650f3e08ce1f6870e802b31f427f8c7f115623bc63e82990182005413e8250802b321c1bf8c7d05320304119858f18fe05fc0bb817b05d2005424882cb0eaa19fc44183d1176a12b44ca83790f760af444b8c6304ad172e5c78b93057a010228cd0b70a310aa685b82a888bb1f8432086d90c5200da151d0b7082611f427d82a30a310aa622e85cb095e018c15481ea8d8b018c2cd86c48a430f7c2904683845e0102197c03f06b60cba322cebd020112d627086dd09f6165c28987410969146685f8518841313842cb84fb041114860ee84af00c5146685b845d0b9612bc03181dd05530aa4258c51b09620b7c86544f3a17e1172268cfe909ba218c32d4213a0b6084a258c6830a31117634190d8888f412c8304413a09213ca1e9c3d309a1002e00584d087bf449c2584063a24e018a074c5df050901a60348520801b0034074407f86f6221a03dc07f00f50e161bf845c863f1b9c1ef407180e21912134c48304d10b1e374844683930e141634047863e011a0a3c1c9028d0c0e433841285c70c0c17144e780da139a2c3c58700210866081821886a70d4c63f460d9766183208dc4ed02351f260e2888a8ee70d1427846198f921dcc30c40fd99060b5407e482f80921eba21fc093087d1f7e41781688d3b1bb43f080aa888f1f7c34e40b98ade02e4305443f888e0f020e6c09d039906ae0d5825e8293147c0a4425b893210fc12d474787a21d1a33bc6771021120681e848107ce412241bd03d09e613848248199204e111237ecbb504190f9e3a983e70d690e3e1b088f5071d0f563f08b911896225a1e3cf1919023fa4456856f0eea083a1c7c8370df9012663e824b00920f5205cce4d078d00467f4833b071d003e0088c87089a0dfc31e800f01711dde4c5877691df168c64043c78eea0f1a456cfdf1fe6182a011c16d0e99008679888ad1e5d006e011802106c9006600c801b06c90e3e36e8863088908263a091270411073e23c903081ef254c5d98b4101ee073a185c567071e05a2163c30b058d020e643844d01060ee22c3c33b0b0d11167ee8444869b2ecc1a643c58916320c28f830f0789076e29981da8997132c25f45818b5a12142c04445901a1112472cba917122df2443c30f0876129a1eac3cd07aa04223bccbb30da91dc611785168783321c16a858f07810ee664382d50b1e0ee216cc713098101ae034806b05b11ac64fa8bf488d30e1c21d84688c331dc40ad87790ad5161e36e86190d6109763ea825c88bb16842c3845c880b31fc47784048e8b3f743a2430186fe0c02411c5db121d0fd61fa8c8687b71f4c1ed47c1842e14344088fe900c21dd40dc43c59906321c2c7843b0789160e7ef83d888a308a411f41339902221c4118b010bb2309c0e28133038a208c2ec87c104be321a099cc830f722f0c4a78b43026a04cc16b84950b22160c22886bd190d160e4698582910f01ac03880731145208e4a78b0117863204166cc270599200621d888687030e044004787893210ec54c46f598a62ec43c3427584ea335c138436586ca1bd23cfc86507ce0d2a365c10311ca3afa2a0c1630a82052c1ee46ad9d9e1b2a33bc8890a19111636e86b107cf208c7f9413f99060d541f3413b827e04ec222427b990609ec1338164808f0614023467193261ab43a64611829e1e7c2c78196846731f408c82328a9b120c25e4123882e048c18a434d869a1e3a1c1cb390a9a0e0a2d2caff090a1842081c1030b4a19c433b8216921f035c14c826a88f711ec822490d83b6079448543f5887e12aa1d4cebd02010e761ce842d16c623ea175c5ad05d60fd216cc2d911b20ea2149c5ad0525101e20385ce8823044c20841cd80ae0732485cf190a1915ee6418639155a07f225dc4bf19de12ea1e4c3c907aa15ea080c1010b4a19c433b873c8d97240476b867111ca3afc39e44cf98fe3af420786ca86fb133c1be485d87a61b7c26887f11215148603685208d63403c35846b5a01e1ad21a5d00f06951d4e80686b489b31d4c26c480d8ea63fe232dc65b09b11d1632d8ff884033cec10041e59e7607920cfc19f1e211bce0cf8f128017067c00540c5818a3c4236fc0c51e250f4e062800a81b303641e9421981b23c3a081c103043112de08184b68203040410c407b80f620322f5c6e10bd5156e2ad8c86884b00d4212464580e61b7a017cb07005d18f6130864482f331743a2414782f2051a2a4c6e10a9113364fa863c88271bcc209426784ce320a184c3030999097e1bf825e823b1bb408e4011861200421a4c51f0691014e039805289cf21bc273439381a60c4c0c2802680270e4c00942fb93fa0bea3d4c06d0f51003e0bb800e88ff321c303811308fe0592406c5cf0f3220322ebc5d710b923ae01c87e886fb134447541b7833e3d141be8f13036e16ec3f8490b8b76))))) (q (q (q (ReplayFast.packedGroup 6 0xf463f4069845a007464385d9052e2f0c034801d052e321c11680cd190101a663e865100e2320463e8acf0dc219445e187b90a92240c1a886850a8a1c9c0348aff0cca252403a8370854331f456786e1178607142ca837f110223a457f86651902240c03b40cd98fe2f0c2ec81c50b2a1ee4342854506fe1c9c1d58aff093a127c33286530e220ca413581e3171e1f5c19f85710a0e03340df8c4918a626b44df883d0a9e0c8a14bc0d5190d08b600e81c718fd0726388826e838f2eec577898b18ae06a65c782a682e720a463e413182b20fc2078c3ad01b102e62448520803b03c400e8c7f026200740e380b90bb210f2098c15911863202078d0291c6e12dc78280c508fa3d141be85b90b7613441a280b9003a071c64390b71fd23c347678c7f1d7a103c10b890d002203c443c90f303522eec4c587d702e640f40cc82f30d0a15141bf84130b2e432c57f8493092221546408f190cca082c1068fd50bd623ec7ee8c7d0b323fcc1d58131105a419c188880081e331fc00e81c7190e1674641897710aa03c405c887881e30a141bf88a4817302e44558c7e8173007463f8c8102b204cc15c409790e20ae44a7802f848a2f0c166401d803a005c0178879012e06a464180e918fd025e643801d005e07144c5859d18fe1f5c04b868506fe157c2498c810e220dac63e405b81b60374363402f98fe00bc4c586c2805f007401780b902b22eec3eb898b18ae2be45c2805b18ae1f5c4c58bbb15f22e1464382d50b3a033c069840d0cc6053c0a5822d045e0e0401c84210b95016e63e8651159e1e1411687b500b502e606b8c7d0ca2321c21d80dd01b60b542ce851f061e10341ee8bbb02961cbc11281c9159e0a5c020402f803a31fc641815917762e4c62b802f0bd9018641d80f110650076256801d10f201840d486ed18fe23643e88c8080c3007403087eb038a0a82030cc87095a007443c898b177643cc2ce90b720523fa47828e3708fa3c3425b80c50b723b3c7a281c506fa16ec63f8ebd09a2103c3eb8217068a24340088173207a066417986850a8a0dfc2d085a90826165c57f885519023c64250866504160dac1068fd511f616640f18fdd04e23fcc05c827904fe0db403041a998fe40a471b84b71e0a031423e8f4506fa16e42dd84d1068a176c4c59067190e177c5dd90f3216e3fa47868ecf081e03a43eb81590f1e3f5475e8217121a00447ee8ff3035222bc01b41a9a07a20dc0cc84fb0b2e32043a085eb0552393485f83c703510a86643898b0b3a318404b4173990e05cc1798c8682e71a1457f84b31901025e1bf84da803b31fc00e87d718ae0caa00ec5d9003a22ac63f407f990e0e24032401d98fe32040bc8c7f190212b4150807f003a12b464082a100fe05ca00ec01d06d631f464087b9184e2f0c63f8c8707560e4c57f848d0ca609bc0f180968727321c63f81590a3e0b542ce83dd09821f5c0a7822d007232043dc8c270582315c4c58af911e224143608329067e2b045ac857486d71ee45e1865112060ab204bc1070c920ab200ec51f190e120c24b83dd02960074189822f0702070c04283ab0e5a109a00ecbbb0fae007463e865112061b842a48acf06c620941b5401d990e125c16a851f0a9a0074241859d09d20eac32985411316145c1c984c5098e0ec42ad824b012e1df41fb41739402315c1e5407f8a3e321c16a859d061e1e2c21d8339177601fc3ed83e318fa11cc0b9865112061b842a483510fbd0a8663f8c81095a321c2818aad0c7201fc5dd8c7d159e194448186e1054213f2290c34302c9141612281068a0705644bb8c570fce0eca27ec7cd0f5a0ab2256c4ad10f231fc2f88c8289e33c1440884fd047912b664184ad05ce31fa256cc83095a03a463f44ad92f231fc42a881e894307143e485770e66140a23ec4b70d9510960ac842483df2e3c0f743e7960a2c1c25681a686bf301442d8c270d610cde0f4810c865f1f7428243038dce1b42141c5a702d1086e5d986510322240c295400f801e31fa109c4f10e1213ec85f851b21a643b42904205920608120cacacf0dc2105200ac58b0505003e0078c81099a0052041cc490329005643c800f0106177c6408015075e094c3a6821315f62ed43c74213801e020c2ef8c81002a0ebc129874d03d21c5444b89030f722ed4301864b035b1fec41c4083838a23bc0d680c9010506b6477862680c340c4822821b0a32084c23e8061102222242864131a16e08242cb83a50e82222400c85190a1a15bc1f340838c4e031c1f9404d971e14142fe403d971e1e02007c00f0c56320a007c8ef001e1244249848b17662bfc5c989790c1a2e0c0c685df038a1dfa007c03d15f2321c1bf804d18ae003c2f8803c801f320c041800f089a0b54197835f066d01360268bb3190200f442d8c2715f200544558c57159e04cc08681e90d5e0c0c0c5852e809b18ac641403d894217242e9803d190e0dfc2c7804d094217643eb811e809b320c041800f089a0b54026835b007e0cbc1e08523035a2374098806e89431a14643423192122b4437a403d9902094c643837f002a2ecc30a85df0bb2176c567898b0f1e2bec17e858f0bfe1ff43328a950c56320c3238b930a8600f446b8d2b015e062c29782310816128230ac685190d08c664086a9113e06c430a8449166208c2211c6510845) (ReplayFast.packedGroup 6 0x2661a7816901c61c92014c2e5190619a4134851f005100360048879190e002400e800d013204a464189f5090e1e92094c1c50b2209a40c1818508a1026664389f5001a31fc004801d034e32040d981b9190618e461487d718ae2e4c4c080990252206c1ac82670f460ae43e28bf48373121c00641b3803a002400681c50b2209a40c1818508a1069e63e859105d6121c0e2823f072a194c1348c830a05064637082fb154e27d43eb846b0da62dbc328836282bf0a244e288f10b9904a64fa8d7516e613541ac81a6819b1b9c12240618dce1caa006cc81190e31fc0308c7f176a32043eb8c87184e2be4106821318fa00242f88c83001a1f4c6408c270f7221b447b80bb176a2be42834009801232040dc80cc81bf09fc1ab4009801212140e280df18fe06e411940df8d7a321a050c0d708d102663eb88df107a0d4a018c1291921002664081b90fea2ed40188af9037232046148bb50f722cfc10687f5003a16440e28c5714021c5c00482b90d02057c63f87d70be2233c15f878f119a320c15e8b9103c623c42ba8239154202642f88c830fae1fd415c8af918522ed410687b901ae2a3423488bb190e0a440b2867100a61fdc3ff883301be087c237409983661bec37388bb02ca19c4029814f0fee1ffc4198099011e1c0c0fb86cf014210bc522829f190e15cc0f9403198fa00c415d82b903221d7204cc71d013222da014c0290a8108ce62b87d71776262c563815906060fea109caa70dc2240c2988366840342dc64390270b0e40c4209904509f6111c3a0851910321c2428d905120a6106c1ef8a690d8a07720dcc1b919020dac63f41b9840208f440f8aff0b82432c71b84b71e0a031423e85b91e8a16ec1be898b177640f487990b71e1a3b3c63e8e4d054e419c63f8ebd081e1f5c40a82171faa243432d8fdd101a1e7c41b84fb19023c6447d850d09e20f64305823309021d0440c851b07be077403184af21d60e940ad87c70b6606e4819904505460cc4109423d8b223184364823c854f00742c8898b17760e442c08c810f72207c0e28aff0e321c6c41085e5138631fc3eb88130f1e20cc54787f90ff6173c53b80de847b262c3f58c61038a136a100caf909c5069657c84e2804b00bc63f401d804a176c2ef801d0bb2262c26a8c7f005f262c5dd815908310096012802f10f200f463f402f805e320c012881f12f2215463f402f805e320401280cd903e170457f84b2805f38dc25b8f05018a11f40d28f4506fa16e42dd84d1004a00747868ecf103e170443c8aff0922124c86590f3178632040669067131608043888c7f1d7a103c13a836b10261e3c10b890d1c9a2e44629802f10aa3f52017d03d216e3fa471b880f05d23f7441b8ff309f600bc24087410a32206428d83df03ba018c25790eb21be438430c83a516ba398c00c82f7047a0f42100c7b9178631f44468651120601c43578782819b00945e18879103e2bfc0668979102a31fa066cc81034a00942e0881f15fe2f0c0e2871b041a3c6424984910e5e21e487990cb207a42dc71b84b71e0a031423e8f4506fa16e42dd84d1003a3fa47868ecf1faa203c63f8ebd081e1f5c13a836b042e1434486859918fa393427882e91fba20dc3e088ad154e19342408c4918a62a3c10583731032146c1ef81dd00c612bc06690ea834b1fac00e8025190221e410086ed0a7e2a9c630898b03a613544f98afd034908061c885db18c216440e2898b09b504b64858200824704b409142a1915a40c2012cc81004a0074450848710da23dc3f582c0852f2eec3eb88fa84eb19243dc809b04861fbc427424397861ee415641538f72054a0b7cbc30bcd054e1618328804b00940e38c7e804b00944558c7e804b00742d78c810bb231fc00e8153004a01860ac80970f72309c5e189f518ae262c3bb8af90c0a1f5c360876f17ee2ff456689bf10a10096012815318fe31f400e800d861e035c28f8159012e1ee46138bc313ea315c57c86050fae07142c8876f167e0e4447d89550856129c2458107073216a42d0843703c609d413782410e62194c277800d03da12fa012c01d004a01820a9cc810bb2121c4c58c57003a135401280610a3e31fc3eb8159090607142c88133047e05941ca839702de139c3298771029e132a030cc7f0fae262c62b8bbb02b22a9c4fa8c8308f62e4c31c83b30af61b9c3478705153a02ac56689b111be239c155806117ee054c31f406980d2320a017cfe9005d08b612186a302d100960128af909c508963718cc90e16357c34d402f915a15bc3ba823c804b31fc0e3802501aa007463f802e819b186443a815a805f32041b58c7d13ea2a9c2ec83ab00ea32042ce8159012e00bc11286e30199089613781e30fae0b02066cc5703a500be0ac87b9184e0b5428f8bc30fde06140c1865311f60e0420684390982255401783430705009663f85f11905007e21d830f0bc2167428f848305aa009433a81850306007c0458225078501a65c982dc803b007403480cd17761fac26940cd819a00746438297019a17640e28069190e08b446488cb118a1a1417880d515fe19941da42978bb207142ca837f0f120a82116c0cd0bb20714643859500d2007437682f107560dfc06a8c810cca0c9c47b87ed02d6253c380854b18fd0336640806902f231fa03ac37b0bc2221a034c01d00d2)) (q (ReplayFast.packedGroup 6 0x22ac63f403b80a600ec1e240698bf60d3a029c053115631fa029c48b004e16bc01386e10076007c643859d05aa31fc455851f0cc6052c62b87e50dfe0edc3b080850d05009e63f8027091622aa013c02700a6002463f801f114231f414c80171156178418781490a5a14ec0e2878d04f20e442c28441094d014e63f801f0012009c00b88ab038a321c16a859d18fa0a640be85d9032e122c3de827703da20bc180402780a6315c013822518fe002463e81291155009e62b805318fe002463e8027036a22aa013c98b1156009c34d40538012007c63f88ab18fa321c14c83ab02fa147c64382d50b3a122c0e285d9020a065c180877104e6060c0f685a90a5a09e404987ae809f1f74273404789da059a01dc5f118fd00ce64382d500fd009e37185ee803f007c01380331906011c2e0403382a2009c2d78027190600ec1628c87003e320c013829b18fe18e462b8009028a06d40be8b93064225e4397826f03c6320417c8aad159e1b8447580f507ce17a401984148077320c0138c7f18ae25e45568acf0dc22a7407a83e7024d00ce4378052804f054463e801f190600240138033016a21e46418977038a164463f806903422e4c49885c110c2177c4fc84d5100607a44d78b7c8067320c01982e718fd00ce2ec800918fa320c01381b50ad217ba013cc87003e1fcc04a8c8300760254643859d001231f414c801f028a320c241817d12ee0eac28a85010c421f543888163004e013c350824b04ba00cc045877d07760b5c2de83a6807700ec63f4095990e31f400f8009012a320c057801f0012051463e8c83036a17bc3718c7f0e2225dc5568639172600043ec81fd135e315c57c87e7066d02be5d9897915f202cc63f4095890a03c200fcc830012007c05780e3023a04d406d833512f231843bc809481b7176c0e280f908ce036c06e83f281f3320c4bc86a701f231fc4988068826b007c2ed8c87038a31fc07183870b221ccc64189791766205208ec0e3115631fa071c879015e16bc071410d8eca19ba071cc87003e038c57c8c83176602bc63f82f918ae04343ee88ea81eb28343f440ef8ca20ffc3bd40af9906002400f8c7d015e054405ac5910bb6071463f8401172605fc0bd817711660782057c0af190625e45d98af918fe02ce62b878e815f320c63e8009003e06d41478c7e803f002400f8591015e320c5568977003e0acc14d85df0b221964377848b038a15e2057cc7f19062ab44bb82b30536177c32c86ef159e04740e2857d0cca1ccc5d98639083a1d2c17c8b93026a183446a817f0fba02d405780b3054a0dbc35387a701e9007e0d28c8318fe007c43c80ee803f31fc0d981a5190625dc7a2801f09aa21e40dc401f9fa638dc25b8f05013e031475e81030b72135c2dd865b18fe06cc0d281c50b22320c556897720ce432c85b8c8720520d140d390f317662e4c0c7841d11ae0b5c37388af152a40f44d98199020213847f48f1909f6007a0dccbb31726235a0d3c5d9034d06ce0d28c8312ee31fc2ef8855103d069e1bf832c81b3393471b80d8834b320c2818c7e81bf09e406f41a1990618e42ae419184c219ea0c7cc8313022e4c2bd415198fe236434e40f1828a0a64078815082e33c1475e81031e1a063c0b8418384fe0e6a0b8cf0511122432093cb93065e241a07ccc83156e31fc31c82a50d1e1a540f48c8318fe2e4c07c84048203321c1bf808b08120eea06cc4b71e0a031432285b88063321c81481990969008686f90e1071a105c27a81270061007e71b84b71e0a031472681010b7216ec00f80059e0a39340808f0d1e4631f471b8021100a0794002862f0f8e03620afcc872052066400f40f181a605ec13740258bb20092010c1011e1a38dc791880503ca00840784065838a31f414c802900ca0fcc069826e825317642f7411f892219540e440cf829a07ec25d406582f60fb2014cc7d0532033c0e6402589160ac2004c0650052121400485df19c6176c2ec898b0526321c26a80248053002403285df0052320c00e8ce30bb6176463f898b176a16443eb802f1126239441f864302da1b9c26a8b91190e0dfc16a82af0cfa0414640866504c21ee42e5844f152a27040af8b591179019603281a4813f03141e940999906147c18382d106aa0ce2032c5d90011011e2c881c50bbe176c4c086e10dca2182014cc7f001200342ec8008803f42dc2c38fdd0b2e3fcc3a082a9103242fc28d870907be41140f5903100c615bc2578019079d00363eb811e80130074004800d008e120c63f80290132320c00f8269030606140a88c8305aa32040c88381062e01943f24099801a011c17985f118fd00a600e8009001a011c63e8099190609a40c181850341007e64182d5003e00a403fc43b00fd0266006804718fe17c41794047801221e463f85f10012122c640804712061b8415d800d0012320c63f851f05aa007418387b9184e167433187d7176a1eec0a7875d013e06ec2738255048a11dc0b2894702e21aa40948675056a346424c809883430eac18b404798fa32040068009190631fc0bc801d0f72309c1d083ab0ca62be45da82cd008e123c388826f03c60ab44e140478f72194c5da8b3f0a3e0b542ce86630fae1eec0d0814b0e22058c137804703c6059c0b885068253320c0b4834f02e2088413240cd8dd60332071c1c51015) (q (ReplayFast.packedGroup 6 0xc6c62b8319044e26443a681d50f4220741ba89450746085421a40f7a08a03da086c1d703b218f2084ca870dd62a0c3e140f9951e2a3403086cc81ef1c2406dc4f30962034406d81ea81eb3fa415040e9a16e03a2078cacd08bd0186090882109f1005e5da8c8719021ee463f87d711c2094c3708aa7075e08c4041888f00c21d3404080370226059440385c70ff60d3c00b842881df22440aa40e989e612c406881dd01b7018c06c80db05be432c2df40e581020592071c113108d037e0ed812c81bb0e540ae40dba1da19fa06cd0eb0cfd034687983de819f0d1420940cd90ca138205cc34b09c102d610c81ae816714cc0d740af88f21ad2055c19518f9026604c831c8143176c05040a7840a31f2041cb910105027e433831e813b0844268409581ae18c42da40938c761a82027c90f009e074a045c85b113a0bba042c81d010318b42ab407f907a210420340318d5200c203dc38f07d623c441a406b8c7223845c987d700f501a60e5889a80cb40f40cc85968013071400440618d3217d202dcb510f35014e10c8f22809f1b842ee87928093043463e40318d261d8c2b2402f976a217a004c00918ae00ba004c0090062321c6418c7f005e358c2ef88550ded010e14c865504d500ee640885b184e1d6c2e8403198fe23846418639155a00b434c8547006100ce81e8199032500be641802f156e002434c8c7f11c201842a38031990631fc3d48639172609ea017cc83130200240178031190631fc4708033019a19b2019cc830fce2ab40768032805f00bc2ec8c8706fe0cb2019cc7f03d202aa018c031190617c463f4031805e202c643402f990631fc5c987d71302225a016c68d056d009e7678216801300246418c7f0bb20032004c00518fe00f4004843c804302e430f401f8f2a013a009c6a711b21d62004cc7f0be2320a002cc7f038a009c2c88005090a00242d6857f10c20a4c23185df190e27e455381d30dd61b9c01b4009804e164400284850afe177c2ec898b17761e3a003cb930c19001600285db004e001c0048c61000d00263f086c9176616442bc873309162122003c027000a2ecc2c885db10f232040188009004e001400f800710f2176c5d9859113162a9c5478a7f15123124629803305f214c41c88719103e132438d87330926124439784670d4e213401685db0e5e119c3538391154e0a6441184650caa05b4009809d01021dac39f87350e7604541018071028205940108636805b00bc397816d0e861a3c35781630caa18c43af85f5005a1b5a017c02f007609e435385a90722262c2ed8bb3060a118406f84370e92010c23a85c705ae04dc00b82648087050c0b28949138618dc00b81e6807705040b487b100a500ce0028009004e31f42ed882302f605dc11a882d053211940ce80d080630e44399898b0f1d00be5d98b930b622352016c63b0059001e2ed8591190e00cc16a843b070e236c02d86c7077e0c441e68432800b32040138591000a001c47c86e113160be463087e10d92183c32f80e509b621a443581390bb20d32003c0050dc200bc0038aa7104d001e00f8c8705aa00bc0028acf004e1b8438688ed077e209c5588aa104622ecc17c898b205238dc25b8f05013e3d143338fd505b6419c8658591216e031443c8199080643cc3c78afd0e6609342e485d31d7a3c6481e81031e1a16e479185bb0cb60d1427084fb000e144c1ef81eb00c612bc87588190e82165c22281811009001e18a80070ad500be00286e1004e164400485df005e2a9c40f8aff0926124417c8bb30462312435589f9022615f43db86370cca17940108052805f009c2ef800900fe392c0138f4510f2207c879801f004e001456786e1190e0be4178802f190e0dfc4c582d507ae16941df86b90f0d00be81e898b005e21547ea402fa16e419c6438199205238dc25b8f05018a188c32285b90b760df40b884d9068a007c01382d50b2204048658445041215242cd4017802e0d3a010c53105321c4413788bb0caa213434381690102005e5ab8068800b009c2c8800918fa262c5d980050dda236463087e10d92136c14c80170bb2093c36a83d50f1e239419e866500422a9c418809109aa10442398acd08ba18b4163806b0e42195c0478a0f142203fc08481f902560a1c1a38237030e2c8c22a4021804e001463086c913162ecc2c887e109b617643c7833d15f6007c335824f019e007c64382d50dda318400b800918fa0a6436488d900921ebc1df808f089e01ac37840059e32262c01080050bbe176426a802e800b008400480d91c6e12dc782809f1e8a16ec1088027003e3af400284d9154e31f414c8bb31316419c86588790076019440f90f3204e3fa457f849309220d14388846704de22ec13c827f02f6063432a82290aee201c34384c90cca16a45c9808f06da3f547ee8ff30ade080481e89eb008615b407b80a68043009c6438009003e31f403f837f05aa40a406c8e37096e3c1404f8f450b76084414c8bb31316419c8658591216e21e40808199007643cc3c785c90ba62bfc57e833d1d7a001426c8345010a40f427084fb00421f5c3214021820a1eec1b280e91faa3f740af880d1fd200c417180210e22043a042c98b049a2b1c1eb86eb152a113c1df407f990e177c01dc299103e0eac249811e804f009c2d7803a80a7240c077403b8076) (ReplayFast.packedGroup 6 0x13ec008820f1d9e19540148aff002e163c1bf81c5114a2be434280a50756002416a8c8118fe094c57d881d000e0b8c4c5815911a202140a6814b03e21c440c88608804f163c16a8026805b38dc2674027825e148c3dd80270cf9004600b802915ce163c57d8af915fe002405280070142419c1ae837f18fe3204452857f001a3f542c180af00ca00cc284902913160042014c017014a0eac01681c506fe010c01480468087029400380090086005c1d582d5176a31fc3eb8807057a041431e805102d602043888c810f7200b43f9846d008e318c2a286651042083414b89c3129e159c12180351129011e63f88a8808700f463f402d8012001c6408c7f005a020400b82d510b6315c05283ab08da094c5da87d70e2e1e3c1f080390e9a0414302809f0c7a1c4443d80510e9e1892016c253009900a663180b30c52034c0214027824a1f1c023812e80231354014400793162ecc00b837f190231fc12980571c9a02941fc8f45001238dc01e87d702b20b542c781c5000e20140138aff15f61ccc452881d1e323af404286430a52014c3dd81f10f8e1822003c1c518fe22ac00b803d0fe6432c2c7800905aa42dc0ac87d7081e262c5d9837f1902094c47080571c9a066481e80a51e8a38dc0038aff15f600dc19e8733114a207478c868d1d7a16a42ed85c9010a190c294906720521eec0f8806107ca0ef43048ecf114e1c8c1e482990215001e0e280a5002e0eac63f88ab007a1fcc865858f00120b5464081590fae1ee44c58bb31fd2015c7268199207a0fe47a28e37096e001c454881308e2234c7ea8c63189202cc08285450e22025433288211e323af4267804320ce0834194894f0dbe1fc442e8ecf052e159c21280350b76029c10b845906761a94049815b02d200445ab802c804f07141d5803d00120b54207898b1c6e22a44698c63016604143888f191d7a133c021802709c902ae44f856712920e0a053cfe91c6e12dc08186df0012134426e85bb0eea02d2049cfe90172033443185c480af029c63f88e10dc20294640801700120dac17c805706fe02042c780db18c602ac01b873302da07fc34681d7021a1954537826101261c7a055c009014a029c00b8c7f11563204470898b05f2094c05080e301561fcc5678bb30f72240c328877b129202f44e940db802e320463f898b05f2094c00480a7014a0284071858f06fe0b5437088ed077207c446840a798fe029c64040bd82ae21ca055c37f0dc200240188551081612641e04011a0523fa40cc903d0b86139440280110b8a01943a0821d0a26034405e806301b20d0438490450a12040432e40a797661ee448187d7027a152421140a5814a31fc6408c6318fa1b8445482f9006e1abc05340a5802e0dfc05280ab15fe1562055c0db1902005c05287f30cca31f4481882111fe02aa06dc0170a8a029663e8c7f002e002416a8c57014902ae5da820d18fa240c055894f01e6086a067c5130e82033a052c8cf057a2be45da88cf0e2e1e3c5c88b890149033e40c80d101b2018c05ec1dd18c607aa059c38b0abd00ce85b8199207a00cc07b40a58dc226444ca88e104b200e43d0874d0d1a08ec3b4876701f602f417a409d8b06073a042cc630bb61a2a040c491072a0c22030c4b70dd21b7c1e98217016616ec04e8011019e13ec2cb874101b62064384851b208a034407a81eb041e018c7318e610f8e048c06c4017802e321c4f58c7f007a320412986b70e9a00a457d87f5090a25446188bb500120d24339879105ae13ac25e402984a62a9c40e80810e29005e63f8bb5190e2a9c00b85df1902094c01480170bb6177c6438aa70dce27dc0e940298e9a1e3c57d8085006d005e6438aa718fe1f5c5da8c8104a6005c4fb80e4802f071464380a51812167c64087b9002e31fc63e810f01061f5c5da857f15fe124c24888070e222e2443e802d01de314c07c80291d9e01ec8138c7f002e31f400487d7176a02942cf810f0afe2bfc4038b931faa3d1471b84b7190200f42498491099e1b7c1e982db1d7a393464380831712302443e8711005a03bc6298845016a16ec32d903d0f9603e41ae90b7081e081c22285970416109423a806120ce1d040748709208a14242c1820f1e3100a60148c7c81f331fc00b8c7d0fae2ed4052859f021e15fc57f880717263f547a28e37096e320401e84930922133c36f83d305b63af47268c8701062e24604887d0e2200b40778c53108a02d42dd865b11c20ddc24290cb216e40f420790271fd2109423a894f142e0184410905320ce164c3e584fb072e010c76782070022039e2e285970e8203a440c870909624114068850903ba006403183a501b100b63dc8aa711c231f40b68705005a010c3fd88351066078c4828657050e03fa052cc7f1902094c6438aa70fae2ed405280e5038a321c34c801718fa2a9c11386bf086231fc6408253014a1d3408780830fae2ed440f8aff1126201c629807f103e1244249871115fe17043dc88e10fae109409088210ede15dc1cb804304ea06fc2b380e7110a21fa072c1090102044a014c029008501861298c87154e03e403080e4814b321c553869913ee10c411380a481cf23843cc87ff01ce05a2052c8e10d3221640528799113a21fa052caa70dce0294382410f807a321c55387d7176a1a6457c8c0504b2068c4fa85f1099a)))) (q (q (ReplayFast.packedGroup 6 0xee5dd87d715f2068a01cc0750be2320a018cc87180a309c42d889f016e115a013cc83154625dc1ce401d8022168c6404011809a2ed400e8af918ae009c63f87d70be209641f08031132a264c01c8011037a3202008cc57190e00ec1fe848b002100c6018804d176a009c00e8c5715f231fc3eb83e10be21e3c183848b007627d40de8c808077321c22682d50b1e0dfc0204031809a003c5da8027003a315c57c8c7f0fae0f842f8898b0656122c640803b10b60d7c61380c1190e012c42f844d05aa0dfc2c7803103c6022402e8241045d013663f801d176a2be462b81a9132601a4640404b804e321c63f87d70c22012c5c9841e8097009c28f8c870bb203f402381aa80932b3c32886910c6a25242ff824702de02a2021c5d90fc601e4329401d9902168c00e401588a614942e48014803b320400e403183b202fa016c7d70d7609f43ce402397260a0200ec01d0c56009a00ecc7f10f2003c011800f18fe00741bf802710f200b42ef858f1ac631f45da803104fa07141d585ab0d0a20b4399804506920ff2016cc7f005900c6129815902261f5c5da88fb154e020c01883250c722e4c0218714807f26042b1402d8fae262c326815909aa00da00ec01d1901005e4c58016803b007463f4029a0ce1dcc293804e803b003c43c8c87003a31f4011c3af1206020c3eb8bb50f72094c014875d046208ac01180a30e9a11c408985c700fe0d9c2b386970c2e1aa42248c1f0bc5009608c802c80472ed43eb83af0eba1c5200ec01d10f2321c01285df176a008a012c5c1004a0072011c2530d6e1d342618022804b30c400787b901821f5c0e282570eae078c3a88aff117e017a011c6b7154e2074344401d90f200742ef87d713162eec5bc8c8704a62bec024401d8b8221e40078297009a11b406080270fae0fe47a290cb0f721b6c72686ad036e00fc1d28f190046007440240238fae1b6c7268023190e1ee45dd808301e200944c58379216e40f481390670fe216ec26c87cb09f6144c06881dd00c6036440c87410b2e11147ea8855103d00fe01f835b0096046403782951181014614b87d706c20bdc39b85d4809f13ec067404d9e3221e40078bbb052e262c7f48c8701061f5c1fc90271e8a419c1bc87b90db603c485b8e4d12021ab4011885d0fe216ec268804f15fe121442a8893219612cc7ea85df207a00943e584fb009a0074402404f90f2094c4c58c87103e177c4548afb0091013685b858701cd01260ac881d0d1500b601f835b0a6d0096012802c808f0c3406e4043903a1acc1164027804e010c641828518fd010e64188790be231fa01dcc8118fa00ec36d8acf10b21a7a01dcbbb190231f448181b10ca201c447f85f2806b240c3df403392061752018cc810f5a2eec4c08aa30fae2054129879b073e008457d8b5716a22c7c32782890e2a00d40898a990162062a016c38f0f660bda014c3af0eba00da013cc6318ae31fc641898110aa207a012c05b00f5008647882ec803f15ac0ba8314803b1ab47678c7f1d7a103c39e84e4802f030437d88b518f9004e3038164801303d428480190ced001648282488007001c2ec800718fe004c4c581c5087a000c0038013087a320400288ef004100164fa800702fa0072001c00311de316428e800480070714643837f000e122c25185a90b0a097c4c580090a3e16440be8025002e0a2c0168517004e321c640837f0006007a013c0050cc6077c01440218aa6001200ecaa718ae16bc0278c7c802731fc0098c8106d631f40e280070916321c640800905aa0dfc28f843d094605e400e83ab000a198c08281df03e208bc0c287470f5d004e0e28c81052e32041b58c7d000e10f4613817902b22f0c004851f09161644010837f05aa097c00984bd0972025c0028027029e0742010c9f5154e071c002869911c2022c2fc8c0510b6089c25c814f0615006e444801a800726540048007061e0c4c1868c870b2a15fc09987ab0005005e225827f0311000e64385950afe1af400b80070b1a051c5d987b915d2321c1bf8595001222940f7834301d6187c00182ce803b321c1bf8595000e0354009c0310756002400380750f72005c5e181590e0e253c00e87b90e0e253c194813100421b9c5068633013619240c6824300262414478854f03a61c846238152803b0c9c0c280d304ea09bc30e81e30176090c01a89c3003900860ac87b9184e0082018caff15d2156200fc59518fa1b84567804905f22ecc4c5823115ce15644528c27003e01dc30e803911e60d0c54e81ef1146153c09b402d800e14b4004843f118d00a663e8acf0b1e001c2458c810dee229401d85f706fe002463e86e1159e23b402483c102d2102c01840278f7202aa005c19f0015008e1d486f28037076c48581e48033006c00c862e802f199461382f0800f001c002803d18fd001e00385a31901004633580230e25001e0038c810d6e004401b8c7f02b1004663f8007002e320435b82530e9a1f5c5da81a30fe612ca003c02915fe005c57c8ae705fa16a478c838500ae39340528c8107f23d140048e370d0a172475e802700a620140048017014a00a457f8ae715f20e1417e85a90d0a17240138f451c6e12dc02b800705c600b436f87f10b76217463f800d1faa196c75e81c50756103c78c8c81216e0284833835d1c9a066481e8745019a) (ReplayFast.packedGroup 5 0x3240638c7d12060aec02482d30002023c04380e10026320c01980988027321c4fa82bb1902309c3038aa3048a04ec009807301da2f5c23f40138576091464089030f72309c2b082b902ca08ac05d8282800316440e281f5009a053c00080810ac2320c2738012805f07142ec802f04be321a018c047005e00c2023c7eb190223dc43682c0807b003c001402f9316012c0e285d9007a31f400180471906164411f8395005e010a023c03d18fa000c023804300b100f60e284950bb216b42db8acf0096000c13e81c50bb20e541cb8653007a315c048405b98fa078c64087b90e71012663e81110091016602588a080a323d40284057881e31fa02acacf0bfe024201ac18d0fa609b2016c5df006a00b201ec6fb0df209b200cc019038e31fa00ec6fb0df2189a00cc879007a31fa004cfe90b8a203c00c80090039006622286dd00320fba025cc7f004e1f842ed804b0722009c0e285910e661902013c003004e01544c0819b19050156001802700aa16440e285db18fe21542f8857e80ab066c64140278006009c63e86131776032c2ed855504ae078c4c58acf0dc205ca025c04b18fe009c63e8c8106d5012e001848b18fe009c63e85db0c2632041c884df10a5009e0138002805b078c4628256804f015463f85db01ae32041c881c50916212c27f87970266009c15c864f0485009e640805509fe00b463f849b031a176c06b87970baa0e440e2848b1096309c2eb80430096009c3dc80ba805b015427f83910bb60714245884b0b6e16b4640886d01ae1e5c2c887eb005901562c88391038a176c39980550b22176c0e283910e66262c29e405589362ed402a85db038a2ed42c883910e6601e40e285db0aaa110c1c8898b16f2164445284910926011425240559906260440a8c7e806700cc0a684ba8093205c0244053801e000a027c17918fd01360e1867902c5012e64382cb07e90106226825b190500ee0e087ce80733c1448080c50d5a16e47678c7f1d7a103c39e80de8067015402c403181aa321a017c6ed0c3500763b9852709f61d04289881901a2036403181dd0bbe07aa007c01d0bb6003a016cc810e361ccc017400f8062003c0358c7e801f00c4640800f18fe0f6c3eb8033003a032c63e8bbb190600b40eb81d90c62030a018c1c518fe320401d800f18fe00744c58c8106d631f43eb8bbb11f6175c6418031003a003c63f836b18fa2eec3eb850b0196180401c85110d0900c66438aa3091610b43ab8c8713ea00c201dc00f003a262c1c8803b0aee1c6c0208aff0ead01062d687b90fae2eec47d8b7f16f2208437e8a89151e253c0b486b30e2a193c03e87fb1065)) (q (ReplayFast.packedGroup 4 0x121401785df003a1bbc4c584d506b200dc008402b80da019c20840298bbe143c3354001800e00043158c82800331fc01f85df18fe001c6438c611ac602340e2827d005200c4059877f000221542548c83006600ac1fe40018bbe0004643403b97660de2019cc87011a09f401882231171000e0198002802f032c00b403598c216aa018c00f007500060008684805f000440f40298eda003e0078002801300040044027800200a200ec00111f900660008878802700042c440058eae00060008c57000a0caa008c539000b1f5c63f40018002013c6404001800a31f40008011159d000662b800100a6000c009837f038a16542ec86270192031c0028c7d003a023413e804d059601042554013800a31f46438acf002327d42ec8001038a000c0028c7d004e007462b898b1521001600084ff000500066408c270bb2000c0188027038a09f463f802f0f7200043cb80350022010c0098a0d10e20fa405d845b016202b42ea809b178600140df8535020e252417f8be717b22ce40e9826302c21264404836905c20b2c3304013800631fc0e285d9000209f401a8c810f2e00bc64087b9184e056404d8bc3012e1412008c031038a1764001827d000231fc01a8257176a016a000c02f003200c42c88003004e004463f827d038a122c64080c10df6) (q (ReplayFast.packedGroup 3 0x1f2004cc7f000a177c4548afb009600044c58afd00aa31f43eb803b001100160e28c7f0fae262c01d8007000a2bfc24984910a7e0ccc31386db18fa00260078f051d9e067c36d8e4d0d5a16e402580f11316001c06080112196419c0e287b900162ed485b827d00ae000463f8ebd0072008439e821103b600746418fd5002a196c03c802315fe1c4c3358029100e14fc4698c49005a00d413880511e8a20d40228f19051a0a7400d884307fa143400f9027088a00240138025027e21dc04e40238002012c4c581c5000a177c26a81c518fe262c5da80050bbe2de40ac8036803b262c5da802310aa0012008c1c50002) (ReplayFast.packedGroup 2 0x19190231fc00285df11522bec025800113162bf402a8c7d00120a6401e87d7007616445da8029038a0034641800316fa0af400380170ba6172413e87b9001631f403c8299038a16440bd8655033a05dc11482c901fe004c16c811b022d002e12888f70db200ac01b84f7035a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88008008000000080002000000000080020008000000860100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88008008000000080002000000000080020008000000860100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88008008000000080002000000000080020008000000860100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 54, 59, 87, 101, 115, 157, 175, 207, 219, 231, 235] 0x88008008000000080002000000000080020008000000860100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
