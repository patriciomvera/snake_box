import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ea1b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122894))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x10d18f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61b43582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e899) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0x11e23445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d459833) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134838))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x5)) (.fork (leaf 0x1622b454831) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc3a873) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a625449883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xda1341680d)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1ea3cc5a8b3)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c43786d) (leaf 0x123896))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1111c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc758af)) (.fork (leaf 0x16629451883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d439855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1de39c578a7)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844f899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x18624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x5b036)) (.fork (leaf 0x1121b1) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e234466851)) (.fork (leaf 0xee1cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a839) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda19416825)) (.fork (leaf 0x1ea2f45a895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac668cb)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce19c23827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822c4578ad) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da39462865)) (.fork (leaf 0x14224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21e434867) (leaf 0xba56d236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233464851)) (.fork (leaf 0x1e61d439833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd214424809) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ba354668c5)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21a433865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023f460881)) (.fork (leaf 0x1e22c457891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021c436851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a22c448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x15222414809)) (.fork (leaf 0x1722d4598a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec39833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45582b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63d479873)) (.fork (leaf 0x1131a5) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1422744681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346288d)) (.fork (leaf 0xde19c2782f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ca38c52865)) (.fork (leaf 0x11218f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x20230440841)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744c821) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19623445883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1111d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12689c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61d439833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45a899) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d236464889)) (.fork (leaf 0x1da1b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1121ef)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc2b837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045c8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc54831) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c437831) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1111a7) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x132834))) (.fork (.fork (leaf 0x10218428821) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12222408809)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x17a2ec568ab)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1101d9)) (.fork (leaf 0x13224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x6604c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61cc31833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1da3345688d)) (.fork (leaf 0x1111b9) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc2782f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10f1a5) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c71863)) (.fork (leaf 0x13e2444788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239464869)) (.fork (leaf 0x13a26c4681d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 27 1 2 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4d88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2bc53827) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca31452865)) (.fork (leaf 0x1a224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ec3582b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844e821) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10f1dd)) (.fork (leaf 0x19626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x18622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x5702e)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234466851)) (.fork (leaf 0xf61dc39833) (leaf 0x12581a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x10216d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2b452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x130830))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3946a8c5)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32849) (leaf 0x11b806))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43a86d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023c460881)) (.fork (leaf 0x1e22c457831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13625449883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722dc5a899) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x73066)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2644b893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15e27c4780f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1622b41882d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c69857)) (.fork (leaf 0x106a0b) (leaf 0x129822))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021e434839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844e899) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea19431825) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d83f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x85)) (.fork (leaf 0x1822c456891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61d439863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d234464889)) (.fork (leaf 0xda1942682d) (leaf 0x120810))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10d1ef)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x15a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc33857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023fc78881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c437851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1cc32855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x18628c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x5d03a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x11718d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1b235c6a8d3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14227c4d897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da374668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da39452865)) (.fork (leaf 0x16224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844e821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d439865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844f89d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235464859)) (.fork (leaf 0x14622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x5602c)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c234466891)) (.fork (leaf 0xf61dc39863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622bc4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394668c5)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19631461883)) (.fork (leaf 0xf21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc48831) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c434851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x340580a012223846010) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1b23542c855)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x19222424809)) (.fork (leaf 0x1722d459895) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1f63ac5d8ab)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c48821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1c23746689d)) (.fork (leaf 0x15226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x72064)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3986b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc568a9) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da374688cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x12223c46889) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc53837) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844e891) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x13623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043c841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x87)) (.fork (leaf 0x1622b448831) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf61cc35863)) (.fork (leaf 0x1822e45a839) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1131ef)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1141f7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d81b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1f63cc5d8b3)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d638c658ab)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c23646b859)) (.fork (leaf 0x1f61ec3585b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c436869) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a228448889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c629c51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1322240c809)) (.fork (leaf 0x1141b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21d432855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x13583a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0x11d88a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844f891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x6704e)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1111a5) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c17827)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c69857)) (.fork (leaf 0xee19c2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17e2844f897) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3346288d)) (.fork (leaf 0x108a0f) (leaf 0x123816))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde19c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15629451883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x14624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x5a034)) (.fork (leaf 0x10e1b1) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1181cb)) (.fork (leaf 0x10616d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2d452825) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10f18d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238460881)) (.fork (leaf 0x1e22c4568a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61dc3a873) (leaf 0x124818))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x16625449883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce19431823) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b43284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c5786f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61b43584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f821) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ba3546689d)) (.fork (leaf 0x1922a444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x79072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0x101163) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec598ab) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e63ac71863)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f9435b8496893320c444d44979656158452086de84eb09d4137821a8117022c2dd8b38892b2cb409984790329124e12387430cbe196a248c1330815123e59686870df912061948325044106660cc8b2c88e72a9c555830088bf25dc4bc821e88b30e6c264444f8c062ca221fc90b087d11061b68352887f243c111443b8c0e2ca2217c68712f2196a214cb3109e2024c0f94405916a22e410f4403966207f45bc81f883a72ce447081d311c9100604380e487ff09ec18843fd859e0b5411043fb9f923f6217ac2f51c450fe617a8e2087eb0bd470f43e785ea38721f2c2f51c35099e1338d3487c7099c69943e184ce34c21edc2671a5d0f661338d2c827304e469343d1827234921e7c1391a450f2e09c8d20879304e468f426b84d634221e3c26b1a0d0f161358d04878309ac68143bb84d634021cac00b19f10e4e1748ca887230ba4653438f85d232921c4c2e919450e0614a8c8685770aec63b435d857631d216cc2d918d10bae16c8c6684f33164175827918950d2e1758c46868f2c8c3384343964e15fa18acb230ad50c4e5918568823b2c8408e423f847e210c59d431186ca0d4a185cb29009e039217fcb3708ee0bf612a82c085f718dc31c8b4a85f32cec41c89d713290bde71a8e3704af095c59b42f59c2e000470c42f39a1619b46864195832a2cb216ec97b12fa087a159cb35053200b415042b198fe3204148c5b9165d025604a8b3084d733f41238cfe8273346c68e8135826a1a3c5988139167904d65968135166109a66858b731a19099e694825b1a5509962f68b32828333ac6748cc316de3312005c00b19b2339a005c2f302820ba465582e7193a0b7464682bb18fa09a4133826b05220ac4132800b1fae3f54606400b8016306a132c26518510ac61588c3285230a44620426b84d63142133c26718c109a61598c6e82830ba4173829505760b6465f8cc1195e32a464c8c9b1922322463b8c6905ea09e41348c491896311461c8141186d0bd662c861318a90bce17482e7052a335466b8cc3198a0bb465d8ca91936321c63f8b6719010bb66628cc3195a2db465742eb85d630d41138c3685d709a461c42e9993e096465042e7852a0b74645429585ce0ba414a827904d2316c62e8c551892312c6228c39027e30da174c2d918d50b9e15d8c7885bb0b7416c82b318d90b7615d8c7a85b3318c0018c64857731c41198c728567099c14a8c5e84cf09ac1338c4e84d70a441358c3e85230ac41488c3085630ac41598fd51fa6302a159c00b18310ac61328c26852b099c13c8c4c84cf09ac1338c3c84d70a441358c2e85230a4414a8fd31fa2302214ac00b182d0a461328c2484f3099c1348c3a84cf09ac1338c2c84d709ac13c8fd11f9e301a13cc00b182909ae1328c2284d3099c615826904d63f347e58c0284d7002c608426984ca307a133c26704d23f3c7e68c0484d3002c6094267984209965928c1c80172c84607400980122ebc005426380122eb4005426180122eac005425f80122ea4005425d80122e7c005400780122e140054005800a2d6c003425b800a2d640034259800a2d5c0034003800a2d54003400180022d4c001424780022d44001423380022d3c001422780022d340014223964e2c8c5a34221964a2c845a2421f96462c9c5a1421b96422c945a0421980162c6c004420180162c5c00441f180162c5400441ef80162c4c00441ed80162c4400441eb9612002a0f4caeb0015079e574800a83cb29c400541e394d6002a0efc863000d0776430800683b3217c00341d390ba001a0e8c85b000d073e42c8006838f209c00141c19046000a0ddc81b000506e6407800a83671a9c00341af8d46001a0d6c6a1000d064e34f800683231a74003418f8c9e000a0c5c5dd000d06262ec8006830f175c00341838baa001a0c0c5d3000d05a62e7800682cf168400141658b2e001a0a8c593000d053e2c88006829b163c003414b8b1a001a0a4c587000d051e2a58002828b152400141438a8a000a0a0c543000504fe2a08002827b001c29f80048277001c29e8004826f001c29d80048247001c29c80048243001c29b8004821f000c2998000821b000c29880008217000c29780008213000c2968000820f000c2958000820b000c29480008207148400441018a3a002207fc51b001103f6282800881f7140c00440f18a020022077c4990011037e24b800881b3124c00440d187260022067c26b0009030e13480048173099c00240ad84ca0012055c263000902a61308004814f097c00240a584ba0012051c25b0009028612c8004813f0884000409d843e000204dc219001102660a88004812f053c0024081829a001203fc14b000901f60a4800480f7051c0024079828a001203bc101000101ce056800480e302ac002406f81520012036c0a7000901ae052800480d3028c002406781420012032c09f0009018e04e800480c3026c002405f8102000202ec07d0001010e03d8000807b01dc000403380e60012018c071000900be0378004805b01b4002402b80ce0012014c0650009009e0318004804b0184002402380560002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0xa7e14f8b3485370a6c59a4685932a2cea341c99716751a063728b2a8cff226459a46798dbe2caa339c999167519c644d8b348ccf098c5834665913e2cd2165c2cb166d0b061608b368cc3002458746598fa62cca32bc775165d19564c78b3a8b4f08cc2d345678faa2cca1e2c7cf16650e3e3e58b32809f0024292404d809e013459a856716550b661e2838f19e633d40a082d9071e33cc674862f19d50b665948cd919ba332416c8cad016a32ba1c7ccd9071d194e59987cd17ae1f420b9c1731655194659e84f7167a04cc173464f96521f7c2db844e8c9b2cb40af812d0329192e59681270346067a324cafd06a1191e6b6870f1add128e2518b3a8c8b0e9410d464380620882320ca570c7328ac5f88a228b97172c62b438f871e3382260c4c11f3918de2608f9a85630ac4641459d8b3a324a310ca4f1455187e59c883d1282238230dc89d1669181e7bb8f790c0e121c59e460b96720db41b98b35107a23a2303cf7714b23de2302ce8b05ae3a32301c2590b6a24c42ef45fb9db6244476e45f9966a0a64054829a8bef0da41ac45f58e36071411185f3800a08822f6cdfd070237ea2f3cdd11b6a36b22f1c927169517861a88b6b06b50a7614e8b348bbb1ffc3e545db8fba1f322ecc2550829175e09984128bab2cd41508b5f0539174e59c84810ba32ce41b28308833b067459645cf95422a7c5a545cd96762a9c5558b3904760faa2b6c357172a0d422adc90d12122d2a2a7c4f703e50dfe1af837f06b5103e23f815908a10e5635986bb043d0e46580856c870320145994323966a05340b28898858f0b1c59b42ed8d961b3410f42e9881e2cf2173c4850ab50b96113854e852b1b1c35f821e84d72cbc3be8bcd0ef109a6331877484cf0c9c1918b4882733a2c1728e8c801709a42e6826702720aec68c826b07220e04005829505ce0ba467c8cfb05da0e546578cad19d633a463f8c81016e17cc5944395990e326c1ca8caf19d6182c64843959952325c6538cbd19a233646714381870232dc1ca814119990e461ca814107223344672800b19f517362d28d4284d3355c6aa85cd1a8a09a46a345cd857634541e883e3078f16946a042bb878e17341c78ce505760e4466945cd99ee0e3c66c8ce0871f0aec6678ccd05da0b6613c8cb2857709e41c08cb884f30e3c2e685cf05760b642e582788b9f0ac464245cd8b3a32522e5cb370b9631542be8c528b972cb462a805b18a5172670480071c15171672180051c89170e59b8e51050e394a2dfcf09071a3c2a2ddc5bf0b762cec7b78a4b1ed916fe59a85bf0b762cec7b68a4d1edd16fe5958f6d08d23dba2ddcf6d08ca3dba260c4c11f3215347cb44c1967613022dccfb904c63eea1c9cfc100123f0a1c8c381197a0e4c2ce82e719310e061c885b905620e022dcc59d192d0ac663f8b2f19020ac40458b288b4b34dc59986cf1a7107ce0f98b308b472cbc55285a18cd61dd22cfc129034606722cecc8f012a32422ccc2590441165e12782810449165649e89371695164e0008277045e08922c8c77b165d163e7a884311ea5163645e85ad0b4d162e307844e891f123c10f4589967626545f689968b0f237c59c4585966207ec0f98091044208140ff8b488aff024411045779db63b74195892f167115ce5488bf5153107f60fe8b308ad728945ec8a2c8ad32b3c4b78a908abf0c5c052831a8ab70954205455592ce25a410f45518d722cca2a6cab9165d05a630f81690a9718a41114549966a0a841598b3b07e60fac061807f0441151e3028b288a8b107420f82208a870ee41db821a84db22a4459822281f7001407e80fb04d905a630f81690c3515061fe829a8a7f238459c453d93222cea29dc6470c922d2a29bc9d913aa274c4eb82230c82190c5a545359ea2276c7a94503925624c411140d98006070c06c8074895328e44348a2488cb11945218b3489370464254420d8dfa2cb201dc255166d00e66e0820d1b8500de2d685fe804700e45958037165200ec01142c59f3e13ec7d0403b96661f9429b40238a6a00e401d802d004600842818b2b166a29045968b3709360b1459e848d12de13745994503965a14d401680230042140a260cf971f3213045548b38859b11dc16645398fca1f3229bcb330d5617943ff84b48a6b0e0c59b453396ea066a298c5e515fa1f42297c4b3152114b64b98971043d14ae1628b368a5335cc6c445278c56148e31684ee859b0954166452191d22ce2219c43316911476596819f16ee066228dcf8104be3e0a195cedb06563b72286cf511ea627944f382228a0f3ab476145059e2a097478b45019f461402281cb3708fe0b12130c2611f5914061308faa898f131c59c44ff93aa274c5a5438d871a2cda277cac9157a2d2a271c9cb1679064e59587e50325090612084e283271adc0c944e390822cea0c9cb2b0dc2064c36f44dd8d6e2be451544d58bc2169a265c73b0cb5131e1828b8b060d1316596847f0331130e7a884211ea513067cb84db1f3112fe48e8b4a84c33e9c1308fa8897b1d4c3a8821e8967230425944b58f9e2f9c3ea44ad895a2ca2259c8bf043d067e0cf8b2c896306240d68222895b17fc5e185fc89572afc5658b4a89530fbc5c583f0894b37041018dc2894720f45518990893f070410f449b966e0b245c782c485930b2459b44979656) (ReplayFast.packedGroup 6 0xecc1d8821a8eaf05c45bd81728eab068c0d382208e9f2cd411d846305311d3626984c889b7153426d8b3a8e972cac02481a702ed1d26551896515250dee2f785a6851b0dec4a08b3885170a2c146821a8e8f25ac4b6821e847f08fc41f8b348e733b9c774832b1d9e3ac475d473796661aac3ee86588e6b22a416b8b3481db2ca40768b6501cd1cce59e84f70262102a397cf311e8d1ca67988f4287cf3c9478083e68e4b3b7c77843e587ca3b42377ceb71da11b9675b8eca8dc73a4475242f785ee39ea370ce651cf517267328e808b8717242e146df9b8e376a36ecdc71bc11b666cd8db08daf366c6db43d987b23622369cd4b1ac90eee1dd8d5e8da3352c6af45ed8b8a1b9477045c587ca1b8c76643e587ca1b8475c43e587961b7c75343cb86ba17b4749435d85ee171473e42f785ee0d741e583e51c590bde17b8e6686bb1b3c1ae86dd1be51b3e33b86d91bb919de2d286d71b9116962d286d31b6516962d286d11b3916961ec86cf1b150f661e485a51ae90f261dd83d91ac10eee1e483bb1a99176e599815902c6176c59545f58e2a06f42fa45bb96661b043ff85f10f95132e35e8963048e1a1c33184ca89ab23042d582330e8a171c26a45b994d2299a2c1cae50f69146e57286768a332c0c2c144fd96021cba08fc4fd023d11b628c846c84f309e437742eb84f2337417585bb19e10f2613c83c90b72337a260c51b09811b9e37384c08dd7146c37547238dce1baa390cf4f1ebd1c7e7a68f5e8e3b3d3c7ae47199e9a3d7238bcf2b1e791c4e7958f3a8e233be41fc470f9db23bb2386ced71dd91c2e76c8eea8e133b5c77547079d5a3b12382ce871d391c0e7448e9e8e030f8473842f59bce0bd237fcde905e91bf66df8dd48def36446d3400b8016360237ac00b1afd1bbe66e83c884f31bbc13c8cb48ddf32c466543939f620e4a1f1cfaf07250f467d88fb4878f3ebc7da42bb857635a21a5c2bb1acd002e15d800b1ad50b661a58d4e85771bbc1e383e307a20b6415d8d168ddf0d2c6a946ed869635421c9cfb3072509867d2826089833e5426046eb9f26130231bcf910c6d1ba67c786368a373dac28d46e79ed2146a2e5cf670b9516fe7b285ca8b3b3d8c2ce43f99e0e0fe21facf0507e9141678185050b7e3c3a282c5051e351b9676486e39d6a1b8675186df9d1e17b673c85c585ee398a1f0ce3307c10f6e71883da879f38bc1e745c39c560f2a17bc3e50b86171471482f71c7117162e28e468b87170c72a42f59bf20bd21e0cdf707810e266fa83888b9337c41ae43e58dba0f942e48def0bda37fa2e4c5c91c191b766ec86d99b8a1b5e6d786d39b321b466c386cf9ae216966ae83d9877635221e4ccef05d50eee2dd85a507b20f246878ced077516962d28d3a8b77336c2dcccb1198d0ac662282b087f7310c158439387f60e4c2dc8fbe87270e4c7e343fb87f616ec2dc8fbc8b770e4c7e2451b8a363dfc2dd8f748a37146c7c445cb8b963df42dd8f728b97146c7c3459d8b3a3dec2dd8f708b3b146c7c243f987f216fc78943f98a0a3c7a1fac3f50b7e3c421fac5051e390f9e1f385bf1e190f9e2828f1887c30f841f382f71c810f9e2e28e4e87c3170c72e43db87b60f8417b8e3e87c3171472643db8b86396a1e7c3cf07b60bdc71e43db8b8a392a1e7c5c31cb10f2e1e583cf05ee38ea1e7c5c51c910f2e2e18e5685eb0bd41e585ed1c0d0f2e2e48e1487830fe41e085ed1c090f062e48e1287130fd41c485ed1c050e262e48e1086bb0f9c1ae85ed1c010d762e48e0e86970d2c1f082d91a260f3a1a5c5a51a7d0bae17583db07960f0468842eb8b4a34f2158c3890b3a0ac41ae82eb0696172a337c66f165d158e2b1804d16511b1e4b686630e86196a35dceff06de3bf2298c3810a6115de76d8edd0aee178a305c3690c15173659e84eb0bb1165e5158487166d163600085968223091c1cf8115022114ee55285cc882b08cc2c6403b94ae2cf452e803b0829020e11980930105126e59d841f093514de4e989d50a7614da292c233010e020a01bcb290bd200da23dc23309a910be123842e801311ec00483870a221492300cb290c022eec21d44b5896a2cca057c259015d102e2058b3c8d731de459746b38eee2cba357c00710310c061808b388d5b0004414425f84be29d2354c99316751a9e4e38b3c8d4b273c59e46a393922cf2350c00510cd1a7e4e28b3c8a3f273459e426384c6147a074c0e9165117fe2ff8b288bfb17f4594469d8c022ca234dc7d116651a663e68b328bbf09642ef469791c62ce2112c00104491a564728b388b37000c2cd469384ba256a348c8a316691a3e4508b3487d70fac59d468d848e0442181c30316710c161828b3886130c2459c439784ba0e5a183c30716711a2e119808281c7038c59440ed81da2ca2072c0e51651039e0738b2881d703ac594429985322cd201ac2270069066e0cd8b2c852f0a5c59a43f387e62cea1f4c3e916750fbe1f78b3a87db0fb459d43f187e22cea206c40d16791a2620a8b3c8827104c59e441188222cf20a9c25b02a5127612f849c832f065c596417b82f62caa0bac175165501d6001807482e305c4595417782ee2caa0bcc1791655196e123865a83ef07dc59841f983f22cc20fac1f516610876003821c83f707ec59842c385862cda150c2a11669))) (q (ReplayFast.packedGroup 6 0xbcc20d82b107c91c8e1fd872289830fec26046eb87f61baa2e5c3fb0b9516fe1fd85be8e2f181c38b47138c0e1c4a1fac6bb07e90fe635d8efb07f124363038f269217181c79445e98bd217ac10f4241928e199a11fc23f04822ce2484c5e90bd60b72483c1310d1903ae3ef80ea92072ccc2dd87ff0d86087c2f7838e92032ce411d8365060117762ee8b3291fb04cc0fd48fb9672087c47888310a7d23e62f38d951b3d23d65188a3716951eae3d787ab044503ae3ff86c30fad03a60758b5d01d123ce34b8be90d2923c645d88bd043d23be47380ab81560882476cb390902131a474ca1514361a62020cb2906da010407248e7865e0cdc5a448e5966a0b54023829e91c7165c5158a571679022e0458b2e91c309dc13e821a91bf0da41ab48db96720da426348d999d618bc67442eb96723acc19582ea91af2cc427b813303e9234e4af87930d051bd63a386f5043d23367ac8f5b0a6a3d047a248c98fd619e2462c2b105e60f2429483d90c8e356a461c2d105a62d22459c3fd04960b2a457c133033922ae59983c50cb217c425e48a99cee2cdc74c8e9b114b181473f8e5f1cd1228e1b483589143181c35d8f2f167639dc59b8e6b1cfe3a6c7558ebf1da63b9c77a83f51e523cdc44e8f331e4e14147798ee31d9e3aec754889f9d2a3a5c3028e5f0dc122761fd8f4b10b21c8437585bf11370984374850111152266058828a912b14541c7488986b61fa413f87c0908b2be4599442d93b610b459e481187060c5a407ca3914591bd659d8aa3106a14f2005c2f30dea203c6ac88051112002a407c34b001520164168d448c0f3c844bf8f2285e7342c3038d0b1a1a20141798b2e900b046c5954607967619bc68643fb8c0e2cda158c8050562158c1fd4805965620141588845165215941fd4805966a0fec02882b08837106c59c880510222cd235dceff1dfa224c35d880f1669224e0478b2891173edc1c9488985b20aea443c47708a1220e3238d4690eb2cf412a887388ee102a02aca8d15061a7a01acb390b6a24c42c3402380aa008c01a42e785ce2cf2438c9f713ea088a3bdc1a30ef5211e41787b104411eee3dd8b3a8913122423c8a2c905720ac42386ac839f073c28f486f906614f2436c25507060c7a3cec03f0069077e59d8b3504461e7441c81df0d21151e59486290aba151c5dc869c90cf18ac3168b4a8a8f151c594486597761482148c2910b6e131a029c02300a600d2431c47908a112b659487eb0ac212b2345ca4b08ca2cea30dc23106ed074630d81d10ce119ee10f82950cf61a2a0d6c657035a1ae21bbc2510449023e047894906ee2cd2047c945167102160478084839f073c34f46318c6618c45a548618506217e1c185e085b70b6c110485d89da1322046c08d0109216e7a587210fe621667ac8f5b09863cfc7a248579e8a3d5242acd6d036e35ba429c6471ab61b42428c4d904c50bae75d8ecf1dc509e659786b317921ae20a0c27902820baa427c0890ea921161fd804d0561210e74a883f9cd239fa417cb3901120ca4263482d9ada06ac6b748299db60cec76e4827965608843aa8825808a1ed2345c2dd0d15208e59e82e9171e104a410cf331e89207e6b6871b1add20764bd88168a073b6c2818edc9037290451248198a42061c29f481790621ab240ac28504fe086a409cd6d0e2a35ba408ce250482389a407cefd051a3bfa20dce25047e389a20cc41b0831203641e899a901737043d58dc289472cec4b28a390cd2128a404c095062d201e2d7821e81e733ac67480f301f2088224ec65b043d06d60da849c8d17087c32e865a810b021434548059c4a08f4713480180b21df23fec36906a51fee331821e829f19e40a786808ff33d247ac47f38e4616fc13086e9078e14041f1441988322d223f4c357172e0d4a3eacd9f1b691f4e2d785a68fa316ac2d341af8a7a06bc33945538aa60b923e7cb35147220f40a8c67102a21a422a3c55d0c52151a3e6cb3b147225743e247cb88aa103a3e4c5c70b4d1aae594893f0ac21aaa3e3c62909611aae59485b70fd617fa2c8c7e50d55136e55d84db1671060e32b81830b211f1659d87930f391f0e59c8ab70c3d1f0605880b3043508f611f823d16711efe59a845700960a620fbc1f716ea07e23dec0b101661d623ddc66913ee19523dcc97b05ba0bb417247b7946628b2355c6ab0fad1e1e26987868f6b2cac0ba8b7102f51ec659c8239064a0c223d6cb2b0bf21d540ba45ad8d8a0e3a2c5cb290b5a162c23d46c18aae0b9235ac6c10d7a087a358c6b50d62087a3d4c55905c90ed61da897516791e9e0aa868c8f470a6c5c4829e8f4302440fb479f84b612022d9cb290b66189c227479d967619cc34188390cd2088a0ecc68303b214f23cdc96112c6087a3ccc7dd0d6e1f5a3cbcb390b6a1ae40c586948aa3056459587dd0aa2159a3cac4f109f62a423c9c9d713b2088a3c8c1591656154429c478f954a2a4a3c6c29116511e2e1c0869a8f132cc40fd8b6903f914ce596853303311e1e26d8a928c8b0e8c3224785842a085c5a4478396721dac3aa8089098d1e0611682248efb00fc059815700691dee08c81788ef3072c0e4821a8eef08c4112477587020e3a3b9c7f70fb21a6a3b5c1a3034e12023b0c15b071d1d7e109869a8ebb086c08a83a903921d6e096868c8eb3) (q (ReplayFast.packedGroup 6 0x2cf4439847714cf01e43444a6588ee105a531c07f07e5297e109865690e721cc59e4a5d967a04cc4bc48e388ee238a3fac7d90fea196252cc7430e8a087a529c5050b3a215e7998856949b3a2c1368e8c947f28fc59e4a4b890e10e45154a43890a2cda51fc485092128de26d84d3153128d62328469167628ec5954a3196662be44cc47f19bda084c6f542bb8fe20aec50f8d6285770aec6bd4a1f9ada35bc6ad8b7f1ab123ce7a888f31ea5121e2438b368d8317ac3604a1d965e1cfc55385b702361f7c32b47fd8a261ff250acb3b0cd620f432ac65517f214f2509cb3704920c7c05c82c88c6b18d431d82228943136c2508a98941b259459d44019652086c3e08400941702240718071060d247659587dd1239124659e84ed0921281659d86a917d61a0a3a0c741165d27fe2f785f1043d27f60d481a5169127ee4b284bd153927e609882e885cf2cf4173848504aa27de5d0840c85672cd41b2823b056527d675f8f591da63d2477389bf130527ce1c189e893e3351c3698b2b1aee35e44168d590da127be34a85bd13d70dbc59a49e984e227a248acee31dca17ec76386e4897f245425f436b86d62d224f4c36506b5278647886ac93b33d542e543b5967a13ac1da82e68dfb1bf46dc8dac92172cec552853c90832cbc552818283031a740c085fe8f3f093c1c183168e2f17bc2f882dc8e2702d434c454d9d163a3430288b116690be63e28b3b0f2615345e68ab70d0a0be442082230f3e0c221fcc3f90e2d0f3e1fc871287130e241e7434b869635ea3f8c2bb1af91c5e485871687c3242c79c43db87b6106c1f08e728fdb0f6c737448d87b639b21facef707e9121e2438b3d14ae12345964487890e2cda109c7ed165e1fc41098b288fdb2cac3f68b2e93a31d0435b87dd0d3126de00989b68d5b043435648d391a62cea37ac6f5167503ae2f280ea8f2f1e5c597461b84fe186a4e1c93f13851f8e3ef87e28e232ccc3ff87108ef71dec59549cf94ae2cf459b8255090e102a4e6c38304e20d624e5c39d0c352076434881c8ee71dcc59949c18e7a16bc1bd45d7967a13b42eb498b850227024a6c3b1131523ce21b894c8b1b0e8c118858c8b7b23cc59c45a98e7a16f42d4837a8f471e8c59a46d38dda1b4a0e8ca4103a119c641e8a390ce127265538a96938f1cfc54949c5844a086a201c4031679270e2db88ea8a87150c11248eb907a2adc47549c1875a0dda4dfcef507e926de3ac8376936b198c32d49b3956a199a4c9c3a70752086a132c993167502d605a82651651181e30387128afb14d459e42df85be269c5a443c987920f64294882d1ab1016e02d857d165924367718505921a3bcc28241f783ee2cc20d9c1b3044526c600e801b01e6236459448cd96763cb47998f4b0e421c8c130888b0a021ba446685be935b130c2868b3c934f3a2c1718e8c8d5b155441a86ac85bf3a3474582df166d0b8e1718b368e4b1c941f3499f8d9625cc511499d965605ec5b0817893332ccc1c78bc50cb1136e26d8b2e932f2cf420f812b104503a60748b28932b295c14a8a22932719ac51d853c850f0a1c59b499181720882464cdb51b95167e5958561119112962cf8b2c807300e42528b48931f294452d855a931708b413783768a3f1e4c28f4989966e0b1c5c6852a930f093c3bb4935845a0a8a219cf511ea6163c21947ab9b821eac6e1466d966a0a745c3829a8387117c49a41bf837e070c5a4411b823619b4595494d884210d459e822113ca25324c2cf591dea3d241fa898392163cda4c0c7e1148e199a4bccb3d08f2102a4bbcb3d08f2104a215c42b13b62cf24bacb39047225b2337cb3b0cde195211fc31b171a0c6211ec23d047e2cd24b6cb3906122d94181495b92b62cea3c6c7df0b6e17fa045c08b0f1925ae595845712ad258639f8aa71539256e3548bcb0ce5256600183350441255e025817292ab2cd41398540825f04bc2054117822e04545958b2f0fba1cfc4a9caa70cad253600182229097212c356494b954a2a72426c84b109a102a4a4c0d101de2d22437cb3b043e1d1c437494592be24d65678a9c88bb257c22e49338ca61a6c1c0819e8fc72ca43ee87e316560114073492d9656046c0bb49298fba1f8c0ba411b823619bc59d49258a260ffa22ecacf09662a720eecb350096117414c41518d2205440ee4923966a20f451c86910f9e07760ee822280d3039403480e6838b023c1ad41bd9ada35bc0de81c50441152e313854a80f705cc03d81749243033c110491d965619ac51d86788a4b024c292405b80b62cda48dccd90281246612d822290cb145432c485b91462e6446f47f39276251c5a546979672219434b43fb8fe60fec42d47f396760fec7a58721119a1fca388c5e50acd0b661798d5b165a2cac6a3882d05b2358c6bb46e787f61fca35dc3fb0dcd181e35d871087cf181c35d83e68b3b0fec2ce45058d761412376c2f30dd9170e20d85c2879f106c1e7467785e60ac433b8de087b7106c1ed470188361c021a5c2f30695244e17982d885770bcc15d435d85e6106c158835c85ef0ac4179841b05ed169617982b10b491716158841b05e617121e5c2b105e6106c1e58ea487770ac417983ba8d9f0bcc15886ce92230ac417986771bb50f6617982b107b10f2617982b10791050617982b102811bde00586f687cb) (ReplayFast.packedGroup 6 0x8925b0c0d11691137e26f80f1063d210e4ae880e8ff3210c5a942a185422d8414f46e7946a28b2367c6cf0b8510de3fc86e6886b10d421b822090af215c37545ed9d7a3b3c48a85ed1dc52e36122821a9713083c0ba4b858d721acc10986e896d320f451c8b688cfb2e1459d465d8cba19f41b54b8783922bea5c2cab70f992e0e28c856e955f1f74597443988722ca42228861166d1f0e5578b4a830f0db451c8ab70f86182c2d78acb030d2dfe4ff8b7296ef087c2e3c5c713812dce3ff85dd17be0f125b7c83d14722adc29e4b6d8c0a397a5b5c96f15f22b3c4b04b698cd2266a5b3c6e10dc520c6418884a96cb243c2de4b5f966a0db414c49c7954e271a21cc4390bca2cca2d0cb2f156e16825adcdc10646370a3cbc797044510e621c8b2b165e1fac5accb3315f21adc39f869885630ac42e28ec70bf61c922c3c83d0b0d220e6ac88831659113e0a6844e84d316dc55b8268908739dc59b8b351cc2181442148838776220a4acc719130625625abc5cb0dd52d56303871895db0c8c1104ae996662be455d4a6b96662be42ee49d99052088476d83351db9254645b8a6a910714a444182f2913f39dc59b8e6b1cfe227a330c9510cc125667a48f331eb23d144ec86ea8a073b6c76e882912b2140a469cb3b024204dc33488d28e372cec41d8ae88e2b1c5438d82228c4b2efc3124ad79b82372a479c93f11f5222e3a1874511f50bde17b86e28fe3277c4f18b4a8dd3046c0bc443988722cca2f6c32b1d61106e59e8f3f1e8a23ca1fdc6e90a010f9e27b8b0316790b16162888a87930b141fd42f395da2b5c1e442b19d422b5c57687f107ce106c15882f30bda3bc217acea1058a0bd2466c2c511992276162889c91430b1475088a0918b2bb456b88c48dcf0b1437346e39d421b8a33bcad715da19da383cea10e0d141e750850686bb2b5c576835c85ef2b5c57682f68b4b2b5c57685a48b8b3a845768ad70fe217121ddcad707751b3e56b8aed0d9d244656b8aed12210f6656b8aed07b1050656b81408a532bb429446f795da1bda005caed001636446d443e59d422bb456b87f107c9098616282608a030b142804b539d423aa25a8caed1b1d2d3e5768d8c969b3a847554ae5968a2cd457282a0968b24fc2b285fe888f2cd43ef864f168a1802221c1a5043910e659b8445088610e4223840f165a1b0c59787df0e7e1c425a3c5e50a96182257ec1d315f92b960478ae48963074c2584b4580a2023c14c489b966a0db43df43cb95da3a8456b8e7707951bae16286eb11352d0e4bf896f10c62cf2337c11b0d522fec3374b4194761adc5124b3f946a05d24abca39166a28d451d895716552c9e5528b2e964b10ac2064a5d89ee2972591c66312152c862ba85528dbb1b741c44b1f966219445964b1d9656012c58b4b1b954a271a58ccb93052d2c5e5958115162b118c0b94b1394722594512407d80fa1e22588c0cf013208821c5c38b009d2c3e4b2880e8d1b025c03f817a824b0494089868c961b2cd42318296961713dc59842c5858a2cc22f3cdbb0bcd2c2612a838305952c1e57e8b00960b0e0434d4b0395f225bc54c4b01889e2ecc21d432384162cc20b2cb35064605945f8868e8ed30a1c05a835107062cda258c7690c9e17fc0a684b095ff145434c46c98d92056c5964afd8cae12c435c4afb822a1d6a579cb39106e2b32576cd830e82361247ccdad1b7223e239ace8b0e6a3a32017c02f044119b602482d50cd92556024895495d7260c7a446418d861902574cb3b13ae19ca36fc6df0b85158e59d823b15d101462b1805116552ba626983f290af172c282885695cb01442ff407980f202643c441cf826a073a18ec31d16d20c7a3d0c4f10f412b8611d83e895bf37041038dc295bb1cfc59948c9841636546e18d9f11910d5e1ac8b9906ad2b6e08c817695b333ac674863f0c7a2d2a48dc91b15af32b405a8cae95a736846da8a6c8e831d045994ad1891a3a0a566cb39127e16dc2c34acb90d221ac10f4ac784362b16049831695872cec51c867292571cec39e821e825f2cf43ac8255025d21de43b88790bfd0dae365865a86c30d841b54919866a24ac48c4ac1809a012c3474abb96661f7c3294ab996661cfc3294ab58712372c6ef408181020882556cb3b0232107c1f449f5860201b418443c1967216dc54d4111826204421c4c7f107110bd63f886fd1b760bd46e787011bc61c141e08507091a1c2474186071d321c6475589f50dcd170e3f885c295571fc41e046ff8fe21bfa554c7f105e90d763f8835c85ef1fc417b43cb8fe20f2a54dcb39154e14fa54ac38504cd2a1e334854a923324641104a358d1628d459a4245848a08921fdcf3f167a0f847a483fb0e423ccc3738f2f0a6a3d62427c309060a08d44274a81899a13444fe4a7d89a2098a02ec05d00be07ca20bc133082d29e602d857b032929d618f8067062d29ce27584f9153129c655388b71529235674288a88faf17943ef87d691173aec76a870f0c0e1c6439182611116140437485bf1eb23d244c189bf11a33b9c39c842d8bf63b1a0c3c18711aa23440a8442b885610b411047279ada1c9c6b74a6f90162cba536cdcd1b2a1b620d9c14f03661a02479cf551eae14d4797872885b73d447a989e711e504e67458e8d02720b6a535caa31289046e08d8b2e94d3)))) (q (q (ReplayFast.packedGroup 6 0x2cbc04d8b33167a2daa21ac4351ea1277e4ef8f5295cb250c4d9478d83e601940fd436f86de0d6214ecae505391a866d68ad28cef10fc3c986a104450e2633b83888d1f1e34594467f967628e441e853c8c4b1a3c5f8867e82d3152c3128168886f1c6421b4c25959620c410f45298a521b5a611cd95122130864c18f331e92307e7a28f591eaa0fce2df83f2983b28d42318a4b1093257459d46a1909220ec3504afb97a22f7204dcb33165e1cfc04d8afb090a2cda600c17916ba05da16cc2d9169d2bee6008afb1666121c5968af90c7225ec4be890293e327c45a74c0181362ccc3618b2d090a2cda432c865178e2bfa5a9ce9716a52f96129821a97a328e436586cd1596300257dcafb10892dc6138885e95f72dc457d8b2b166a2cec231836d00960a5c59b4afb965e026c5998b2915f62cda5d1c5e516e52dc604d8b3516662cbc5958b7100962e8c59b420384062d225d1cb3506da121414b8b2d146a1b0c2cb896912ce2dfa5b8cb2f01362ccc5948b3715f7121459686c30bca2dca577c2dd16c1267e4bf839b16c1222e7348c088f2f0db415141d3965e074c44581ad0f2d2326142827f158d20ae5968d5b105a0f2a40bcbe5063d1e7e1b283588f2b2bbc51e87ef048118de1fe82a28a0314a400288c90379133e6758ce917a203ca1f9c4c10b3a098431b83d10a020e4a0eec11b0d05075e1be8b48837f2cec1f98b7107d906e60df822081372cbc59e8b33013625bc5b0409b96662be45988b3d03ae2ccc04d81b9165e2cac59b8c07090e267c2678b2d09e22f2c59d896f090e077431c475d8fee159a0b8c36b023605c231ec81510bd133e361864112e22dfa131c461099e0dc410882628bd3055457d409b967a026c4b745af8fbe17a457f409b908a2ccc0dc81d7167a2cbc595848716c218e432086cb165a026c39e8b31159613c45e58b3716762d8c2d7409b965e2ccc59e81d703722cac59888450f2a2d843208b2d090e18e4365809b17962cec59b81dd8d922d845b185af046627040ee80950efa1e7c3ae45af87061b2417687c30002095c56281dd0efa1d720eec28503ba205204dc50902060a1c5658b37046616bc4e0847516c602543be823f0f3e086c0e4812d03ee07cc04d80fd0f0a099c19885bd154d17fe6758ce90c7a18fc27741b983ae2cf45978b29127e16dc59987df037225c44b985e90c9e17fc2ab852d1256169c307856683732ccc0dc85e5165106e65978b3303ae1cfc5978b290fbe121c2b38b3d037218e457c47c38d960bb456588168acf1a6c5ed856683732cbc594893f0c9e06e436587df0b6e17fc2ae862d0b16200c1768acb105628a45838a3d14661f0a5c3c52d0c712d8657c89c68deb219c58044df8f6a0ad455b8b3a8963001431a42b58f6a05ec08d853c83af2cf45978b2b166225bc599873f15f2271c3ca84b103ae2cda0eec993170d075e59a836d00962be4243838304e20a5c0ee82a1146a118c2338bd7055a0b3c15a86c30d921b2c366831714ea2cb404a83fd0eaa122c4e0864b024e1bd410a81d70236137c0a944b196662cbc553873f16562ca43ef85b70d72195c5d18b2f165216dc39f8aa70fbe195c35c8af9167a25bc4e38b310f2a12e459b8b290b6e1f7c5538b3504e212c41c187df15f21cfc59882ad14ea0ff4103853101d62d843c444b185420dbc1b285e509612e8e59b8b2917462cd260dc09311c130660248b0c982f37046e18aed840e2bb260ac155170d2d860938b2c903f36b46e58a6d103e1eaa105cdc11b861eac10582070be522767a4889d0e423ccc797853516c1063e0c78656982726fc4c1889c8d2b1db43b78694971306945c44c1187c23d225d1c5b70fbe0e0c13889f310be15b41ad80b506de12c21f4c3ef17460fa2607ce61166a2cdc73b860516cd207e40f8528889f113c2ff45a5965a356c41685a4981b351c5958b2d1ab620b45e74c0b807e2ca2604ce7f17a5301e143885f166d301605a838e980702d41c74a4395f2121c4b286390d86290a600c55514512fee76d8edd17f30cc419c8b48962b2cac0258b1497e7099c18f4bef84b608825f6cde315552fae7a8842b1ea5246619d891897d32cd40258b5e9487290c5964be785da15545154be594ea2f8e019899097c335dc5a74297852e0a625eeca2717f6288a5ebca3508c628345154bd58bea35ba5e9ce9516a51d16553874515252f4612d8634852f0a9c14b42fb85f61e4a5e7c6d10a512e56143885e92630194039823e913f3b6c76e89d906720cc40df48299e5e22a45a68ebf1d8e3b4c38786071e7e2cf444f88a116a63b6c76e8829172a24c416d4a2994522f6c5164bcb947225744218bdb145110d621a8f52979314a46d04bc5812207da5e0c5290db12efe240857e8a9b3a2c746854d115a2d2a5dec59d177718dc2804bb99cd639fa5dbc079173524664988918891f2cb414a848e976b3a545a98eba83af07540eb83169763227c5a94baf89de2a725d6c83d15852eae3ef8ab897532cdc12482cf05912e9e6b68d6f037a096438a4ba58126086a5cacec71d822e52486cecf121915fe18f831b049215fa5cfcddf07112e762948da11b692e6e18f8a7512412e661278316972b3b4c38787390c0e26fc38c89831e922d867ac85bf0dd5137e156831f09be2d82150c2a116692e4610d8b8f849e) (q (ReplayFast.packedGroup 6 0x27aa5e2c9311789323e0d181270339168e39f87dd0b45323604380e88a9327d42a4492d8e7e24a432b85a3125916b60ac85ad16591d1e1c0875e85bf04e40ff82de893b1cfc10f87470cc6127210ec20f0439322e596815908fe31ca1f9cf3f1e6a3d1420d8f5b07e531c61bc8c7099132ff4512406d80da018418d4c8780e2018c18d4c578dda2cb46ad8d6318ad321610987410d31320e02d82fe93d711543bd4941928227aa232c465148205e2640c38318ff095453a4bad975a2cea63ec28704e22c4c59a4c7b96562ca459a804b00d21eb236ac11b0426013436a8172941b2e6c2a28a0d14e531e648d86ed1ac62f843504b89875e0eb43e04a5d97122caa129cb3d04a60eb452e4c779eb21bae2df86ea8b4f1cf42d34c75947628925fcc08b010e16f25a3cf3f13563d02497cb2b034e011415a415192820da40a84007924e2fe44978006900f198c4034123824615745a34c019b5a24423f8c7f11ea1224e6008b2a8dd71bac57c485592fe0e6c33f4373847e2cda0dec373112502b66b68d6f037a2cac3238b2d10aa02b2225c7df165d00be3da807b005d0d4e22583a5074611243e0836906a531ce0d380570a652b6e59584810ed62b6a638c46110a125de1418976942b285459d4977965e1f744bb8b5898df1514125868898db1ac46234c67965224fc2b085fc92ef25dc59787dd15f217bc5e38c6711761ac44554c678e2e271a458caa318cd153e59881330a9d22b645688b08b231ffc2c84c678e8e2a4a4bbc977165e1cfa296c4050a59298e53183ea92ef2be435b8c6716521f944bb452b8a56028c16046f187021bc2635c95f167931261b687c11399262e4c58c4898d3024c62a4c678a26217a632c127044106863aa81a098c71f041a946818fba19ac340438b842e0e2a50acab7142916862db85a098c306cc3414a159676292450a4c5f8e7e2a9c54b4c5d89ee3172311c54d17a518763118bc70c39317612a841698b726a44cd49778bca1a620d8cb3d026625da0afc15f0436016424a40ad83620882050c0ad0141316602b852a8143028420649c98e7e2722279c7c106b100262798217001128c65188b2896ef130c7aa49518e7e25420b0c40516ed057e0b0815e8de304d4378819498af214c4028be0916322c45a544e790d227fa220c0a101520b1a1dcc513013e0ee422041dd9d7a3cb42f68ecf0a0a3ba44df83cf03b90bee4e989d505f50e2e273838a8f372adc3cd4c55966213b409981f298a713b420b48fd966213b447e4c518fba24ac34c4c4f88ae103a429c6d317c2214c5a7484b88be212a006cb3d09d60032626c8ef0afd308676385ed0e7214141fa8c2093bf277c7a84c4b80ae0b544c4415f82be086a624c7c10fd111063e08440988f1cfc3ee81c6952f2a5c5ff8a92838f1a645e386588383071c0e08a28988b372c5554c4390d62e1e1768b86909328d4231884914513106594855d0c521a7239dcb290bd61cea61ec8bd11760bb461e4c3f86c60df41ab4c3d951a2a2431c4c3b802e005400c882698733a6438344398872309a44bc897145930de3da892d14bd20a64148b3a986b09fc5c74c3397a630c609c8259149930be1b689cc98132cdc73b860518110dde13f8376985b24fc1e043ef8bda14121c9caf10fc21962130c2610725025e59d8b2b02320fbc04b8176913f16dc59441ad835a2cba412cb2b13b2227c4124c25956e0cd2611c0b7072d1e5e22b879696cb36b41c4479780961e5a40cc7df04d50cd62da8b6482a320640a8852083730cd40dc4a45948a274c3394c158fda3a0a53ecee507e906b62db87df0359226e1088a7c893b1ad424e4007800e2d2a3cdc21f0f36198c29e43e3966a09ec44d43c7878e0f8a5eac92d0cad2b5e049831a958b13c456245018a022b5a31acceb0c6a33a239dcb29127e155c3474269965e1cec3ef826897471f7c3884b8582821b42198ce9916a10396025836d01c906e619d833103711ca679a8f451eb616fc260826107262eec2ce8f551eae130c7968728969b397c4f04a6d84ce0c6a505ced51dcd27862e48b531cee1b8240fc73f12122ba2280cdad1662207c2808a6c909f2f546b647159ada1c546b7412f87060d42008cb3906ea213a006c011001a04ba4b9cb2914162ce237fc109021e278232ec9730e7619721edc6ff07b52aa655483da8e031bfc38043d195521c02130c26107a10f1e13083c68e0f2d343834b7f969a3b025a8cb4d1d7d0d2e1a58b5085770aec5a84aab9bca2aaa5a7cd79169d13ee27d8b30960f2c1c59449fb95f227ea52ccb7f166509e613c8b848cf7296433d4b7397462cca5a2cb73166519b63368b3494bb297459e4b05968a2ca23d0c7a116612b9619484f70706024412a83208d5b042435649b7801e26da431c39902b2115443143bd92fe0ef23f7c7ef15c90ea61d48c1484c7142413145678ace2cca337c66f16752c065808b2882cb02d4582414d829a0592114c2290489292e51a8a4a8c370e7430d481d917620721a3c11b068d047608d811c8687016c1a145ed8bda0baa588c073162107764c188cc822304440ee89068b87308c2e1452d8a5a30921f4c3e9167518de025836d0c6d12c66758ce9096203ca615c3690fd11fc63f88f528487090c1124c2984261a620abc15702aa086a488c9110b850a7614e8b28984f) (ReplayFast.packedGroup 6 0x100c6458b2d02b2230445f8b3305da2be423f8283001e2cd445b8b3917ee106c597873f014a016417284b3048e0edc59d8455146e110454c83a30a2211240e38cad04261dbc594824313d60dac1b4813501562ce41b48f61167611540b583eb047208c4110865f068a0392055c179033a0f4c1c081bf180a08c4055821a87472ccc5978bf715f23d845968b370506100c45b8b391662003c59a88c1117e0bb40528c8b08360b9425983b716761f2c22583690745112e6568b2886bf25bc59e82dd05da2be47b089090d821dd41af44418a260e821dbc2470e7e2be47b08283165a28e455289b50cc62a6428983a1026a016c596815908fe1a0c29e81d9032208f4220828306d2178463182bf076e0892220cb290bca1f7c2a58775160206742d881ab0446157462088810b350e861d087ca85cb016402d873f1ec205641768af9050621ac2f886c105ca2ca40268c2904862a9454c851310bd090e59c8b2906d23d8459d8455146e0e8c0b983d3022a06fc1188400814b2ccc597873f1ec22cdc598840319162cb40ac88c1117e0bb457c847f0506003c59a88b716722fdc29981a3014a2ccc597873f118222fc1768af90fbe071a052cb2906d20c1c0e38243043e2b2c4ff8b210eea110426d8aa5014a2cec110808908960392220cf61165a056424a8b3d05062ce41b483070efa11fc29981a319162a642898c2b06fe02c45408441014a16643e6444b868a131a121cb290e7e3d840ac8af908fe2ce42a182471ec20a0c594877d16720da40ac847f146e0e8c3e5851315321dbc1b586f1180a02ac10d82310486112a2a1cb3b154a26d454c86f10a263014615444b93ea0882220c6450f9502965968f6102b2323c29984410612328c052441b918222fc59982ed15f2311c5974193965629042b0819288072cac46088bf16660bb457c8c47165d0ffe176821f159627fc3d443b99e7e3cd420d8f451eb62d5a1d2cb2b072a29042cf435f80b61252035c36706be27f2030c06b00c207d2033c07300ce07d2185c36706be1062072c45516720da404484c7067e27f41088850812f08e40df4041847a0c02007c8c1117e003c10f804107022ccc57c82ed0be20f145974041917e23041ff8f6101ca2cb418588bf1182003c1d2809712ca09ec45b8bf716662be402083b9154a2cba1dccb2f15ba2a6428983b9189e2cda1ffcb2916660bb45978af90e7e1f7c0e340a5814a0b1a183c511070e0d6a020c21f1ec22ccc2f882ed15f2012c59c827b165a056422b896506ca2cc43cb8be9147221ac5908a2f090e323c59b83fd04b227d404484db060e01cc033804113ea136c12c88910aae19cc4b98793190a100a020c2e500b6010459e87c5165d0c2e45f88c116560e545998af9188e2cba020cb2d1ec211fc3268495089a262a007c0e5165a025c4b28f61116e23045fb88bf020e091c185800f117e23040838b3315f20bb46568b2e801f2ccc57c82ed0ea2071c1ff8213167209ec5948b3306ca115c0ac804b0082004c007822d126a25cc225815901162c9c597892d15321d54051854288970c1c05c875512522cba020cb2906ca10043e087fd00810ffe5958c51165d0c2e4b28f6116722ccc57c8751016a249454c8aa5165d039604b8965116e2ce41b288c117ee22fc7b0829507fe091c5998af90ffe1d44455838f1332084c05a8b290ffa0c2c072891d165d0ffe45f88c1052a2cbc5998af914b10e9645f88b717ee230404b83a516522ccc57c82ed07fe1cfc59743ff9666112c0e343a592ca2cbc5528b330e7e3d8457c82ed074a144c54c4097966622dc59c8b3b04763d84229827b06ca23045fb88bf15f20bb404b88c1117e0bb457c8b2f0e7e1f7c0e3409796522cbc39f83a3074a113462381c71656084c0258797163a25cc494809717c600cc65182210cbe28dc0518592874b2ce411d8365165e1cfc229827b07fe02d43898b45188e084c5968b2b0bb61dec025879702ea2d0c51b8ca287473d8422483a50746318a65ac73f154a2a62659c283166d1ff60438b2705161ff454c465f9672131c043808904360884113897505ba28da1e9c3d702320f4c4b689f51241167e32f859e90a3142c42840ab96720da40438cb101d20c1403880aa99632ce41b48087060132be2a382228d8321ac17686c0995b2ccc3ef892b038d326e64d8b3c98cb14cc0ce805718c9322612b840c97bf06740148194878b0f145ef838e944f32245134cab8de232a65bd8196994f0ca41824ca5947628e4595804b16692d064b28b4098af315c4f84ca393ea2f8c1844841965e1cfc597866b0fba21022a1c543043532863358aa50d05164e4bf89650b262cea17fcb3707060bfa64fcaf91665327659e87591937092c51f481b8d6e206a64cced50e1e181c38c872304c20fec2df8f591e92260c4df8bcf86563b9a34ec60108761a7404581bd060115ae51c856a95772ccc2f28aba8d8b1b145994a679ab22cb45958d450c8e2f3a48fca670815245e48b891f1695306659a82d5183131be59e8c6f044129a659e825514d1325e3a8842e992b31e45cf4b7797760fcc3978b770b39324e38c8c2099233b9428241b7836e065a4a5c73f1295254e4a98b2e8b47168c597429d8baa0a724aacb3508ae005400b8954867319ac48541b9867206e2036cb39065201b418249eb82b2))) (q (q (ReplayFast.packedGroup 6 0x2cec55b871b150e16224f5c9171db9271605c80ea93470e0c5df4999965224fc32f85270c9d05ce59b827102e5128627d84a08f572b7c25845f395be17cc3d547c98d86295c5114499927e12622d8c5b116011d3e0728b1e8dbb25f416e84b30f9119e62ed8b2f09aa0b722edc4db09a61e5203ec12700f9174659a837500961d3a1c4c23b0ba108c61188c34838b0e0c0e240ad8ac219e2002c2f31b2a1b6448d85db0d422cbc36e838916b61eac00280ac848b08ac122498b97962cd23d7c23d047619ca2facd6f1ada37046e18b5b0f5e17d24b8c487131114e659986b70a7124d659c84d3108d24b659c8089194d24966348b3091db3b4c61048b3966a08ec60c48b1812208fa457cb330d6e210a44fcd950dae226648d8c0c908331b459947eb9e921c7463b4235846a0a7a055cc5716662cbc56980ab18191f9e6ad834b18ae369447c47b9965a1dac34847878a8a10ac56147578a161d5a2eac993043608bc5c7445989d6116214ec5d5113e0a72374cb330fbe24ac57f45cd966a2cdc41e8aa50cd625944cd867f072a2ccc3ee8b6116b202d43748b3315f20e544b2894b16c2121c4d08b3d0842267c2e646e989ba144c097439596662be43ee873f117622f41ca81c68d572ca435587eb0b6e2f0c63346b192be2c6a05dc9710f7102de05d80b706011a46596819d16c6067a333cb330e822abc0e341f580c601bc0fa464592de295c515464380d2190c3d1449b92ca126a040c08102520882317c8bb1161126e5528794812f126c04b433994920ce2097c283025d05f60d1811902f9162e292821a8927196c24986e889b333ac3178ce889af1b242438bd91101076659d866b1476076223ec8b3044106ce420866b0366220a19cc339167511c61958ee2870b2cec1cd8097967608842a2809686fb301c58940c5817e0314180435396561ac433c430d927e2ac452387e70ccd0bbe57c82dd10350b9639f87df0f150a2e27b8ac682f30b9432740c1917a162a051c5e5187e2ca2043c5ab1601014e5968479115d014621d8b01009f014459a403f82f21adc3618b2d16561b2422a80e916720bbc1b4882f00a61adc595845514361b243618b2d17b6136c26984d717161364597873f146e1e5427d803f09f61b0c596851108fa0e140278217166100fe1868b8b06d220bc5958455016202cc322828b06d22cac0d1876b034a23b40608b3911b6021c26c8b8b09ae0da44178b2b104e00fc0d489fd03ae30fc1be80a318450a2e449811502320a2c3e0824504410c3661f89fd1126046c08c88ed0442022c0438a5f007d0bbe1b4884685c713c42bf417980a62ce2074cb2b0232068c449405386d21adc59584551406288436486c3165a069c61d889306a6045402986b716561b2422a86c3165a069c4498115165e011450d8bdb09b61cfc3c38c3702ce0bb400087c110b60e0c59b405382f2014c288847d070a114444c835680a70454107821108aa099c23880e9010e0bbc060828b10b6014c18689c482f30da446d8309010e0304118828b00a6086a074c11506d224041808b35047a08c41eb87c1036a0b8c01886910cca2ecc074403f965611540bc81750786045401f828b1719241e47889c6918b12cc2b44733967a095439942ff99660bfa0dfc91b037d0bce46282f316551f9609d81370c691cb62b087e50c111cae0418b3086970d2c6b682bb1226351c6a28b7d1add06ae5968b2b03561caa345cb2d165606ac39644f9967a13e4571446b966a1a2c2354313966a014418943159652013418a415186da05420c3c1871671111e2238b2891733194596415f82be2cb21c4c38907b30f6463c48b587b23252091c1210245212e086884a91372adc5b440e58e7e03921d2c10f07491b0608286c09107328459d488198e62cb2429cc8f165921461418c7c9093121462e4843988e2cca2c8c5e50b2120c65d18b32903f115c424480198962cda1bcc37911351ff65228b3a866b0cd459c439387262cca3facc2d16711f366128b388e53207c59943f38e520fca3e5c45717ad1ee645a88308f6f22dc5b547a9890e29823cbc3b30392241a3caca9917ee2a4a1e2c3c516651dee35e8c968eaf084463846ff850a2002378caf90e25071e0e38b328cbf2a843ca437787620dda326caf91805171e45c85c68bb7214c4f841d783ae2fca297c109021e2b3c297459f80320054056459b803e006c056459996661cfc3ef81c68b272cf442a85d68a77136c553853b16722e84570455792de2cec589884315461b345d689a113461bfc4fd4543949e1eda225caa5165d106e27a84e513f91046240831c8807173c5d743ff8fea2cca1e9c9650ad50ede4b78b3c8747190459e402b859600ac160435f92ca2c6a172c44f15f90a563ab8b2a84872cec4af8aa50f8908e61178c34837f220c533417387fa03aa040c19d17be0202075cb3705922d8c16540ab8d623142007c8bf1182003c14a88b701562cba072caf901d502ae7b08b3716722ccc57c8b73168a2ca405a836907060d5a052cb330e7e2ba203bcb3d0d122de4208400f801e2cd459888b71672230445f8f61165a2cdc141847f16662be4176840302b202944bf8a1912de0b744be896515162cf41138b3b0266272c22a835f16520da438b8775185229e41ff87b9009a10040b980770bd102967b08b371662) (ReplayFast.packedGroup 6 0x17bc54280b505da28c459a80b516622b3c4ff82470ada12e44058b3914fe2a142f7851305da071c284850f094e12dc1c18bc70be22a0c53b8bff159213ec5c386411376293c596836b0236100c1438359037a212c29f85bd0c3e08f45c783eb07da037c59783931082001c59583730dfe2e92201c0b5166227fc123856d0972202c2f785f1080629fc5428bff0a262e1c17689bb165e071c3b6836a88072ce44ff8247070617bc2f88a8314fe29dc5ff80b50b7a216c5678383178e17bc5988a8314fe2a145ff8ac909f6024c0e5823f165e04bc49385130a860bb420181c690b718f440a8513096e0d644ca82ef037a2cb4595853f0dfe08f45c845e98dfe043c48885e90eb62cec08d885a922300041c1880b158e2ce412b881c90b728e4437484b8eda2cba405c3831146149440a456d87062cc409781cb0c7904be5e385ef0be22b3c5418a7f150a29dc5ff8ac909f602d446f83510ada2ce41438b35166e04bc35e828504fe0bbc2ab8543165a2cac1d48815158e024c0418257047e2cbc5fc881d0f86249c455840387261f6420147ab897207240e5863d166d1da62898af918bd183e59986cd0b3117f635b8af91085169e6ad834b00160b646d286fd123630346d085e717da0f6c38287071d323a0c3f686a1173d161e55b85868abb08f441e83e28a3f0e0c42d449f821e12cc42544719d8e0baa1e0c6df122229bc3d541cf9d662ce4377847082cf059c24f41c196521f04646414d966a15740a685fc83032ca42b081808377147c59e417996a639dc37041059762303c610405f965e12e402f81bb166a04145998741050e0e0c42f876913e60d6c5948b39037a16ac3ef8aa702f10416082810b11e22b820ddcb3315f2017c086810b09721d0414385ef12062cb40dd8b2914a614e450b8a0f1656056c5988b2f09aa16ac3ef82e51602159c1c181c50c1e18a406085a7167229ec5418b99160e220402b81a7090a073c0cf41bb89720a1c42f405f850e2ccc57c880b00be2f5c5108b33050e283c50082ed038221a40dd8aff166a12e452f84b9165e0f04047838306b5297e52f8b2890170e0c4054aff83922cc2188c48505f9017e59984b900be0bb443489f31669017e5eb8b3315f212e4143805f16662be425c82871596091c5a18a531651017e59a831100be294c5988b2903922bfa5ebc4b9050e2f5c599800105da2be43a085e50d321f7c5974bd790be2ca2510ca2116662be414383831015294e2cc8b2e901712e42f08b290b322cba3fecb3d04a228fa281ca25050e0bf21a0cec70e7226fc4c18f4918423d6460785bf0dbe13044058adf04c2140c5dd8ee314a50cf61a0833d13f91afe59d8aa30ff9114613d851308a10ba659e812b083e0ba22accb330d7e1d445354353965604240828a490ab20d4a518c9cd06da28c2517c0b5071d22a65278a33145d1e3e73b88a8897725fc3a084bb0f1d272645b89c8979b32a40ca4bc39cee2cdc381870516da1232454c7ed115115ae14382710ad62cd25d9c81500552ebe5d88eba91533a0c45447eb93061faa17ecb3707060bf2338c67116690a0659b824f05020b02323cb2d1ab2191c590463391f22fb22efc6330bbd2e8e3ee87df18162caa548c4fb095e2a42014c1bd0fd10096012802902e92e862a38242837f06fc36c4b9994f22e6203ec07d166120064008220973313c45df40659662024403281f8971b29e45964b8b849e0c724adc95b16552df63618a57145d2de6015822096e72e6c3444b2396462cea5b5cb2d167a175c24880a7010127ae4f58eda96d3257c4a54b6388c61adc5954b49967a092c20e807696870da463147038e0639dc7414b41912a217a530cb9904351b4648d86d093af04cc53043d78a12143c5a443cd879a0f5c4494839967620e44eb806e8a0314045cf4b219ac62f8257fc8e114bf0db4631406f80de2cea4b6cb3904ce25b2404ca25144e0ed2321cb37003a007c57f4385803a007c00c8b3b09a60e12073c0e70bf2190a1c5c50f07151f4e7638eb31d763b545e783cf05d60fd44c1871d18411af61418271166a1a9e57c896f0c81195632a8b3a805f039c034802e8c9b2ccc39f87ff016a2be41a6864d0b761af435a816111e220243e946a3967a1a8c5fe86a683a32cd42b081d0801b2cf4242800c8cdb0a1c33640739472297a032c06500e60c6a4c5c28313152c6e1768acb16252c6657c8b4095ff0e0c0b9424384862ca257ec5b70c112ba653a817295c7016c1438255070612141604ae193e62ce240ccb2f0e7e20622a5c54b0b612b760488b3093f723d44fd4ad58fe63102558c66d177d2abe59d8aa317592a4e143827317b906ce59d8b2f154a2cac51d81d90fba06ca545c48708fe13723c0c24f0f012a1e27d84f1153129e609381a30d21090e12186270b61297e6528a3514be2cd2533c9a50d050206598813317be23f462a80650101256e02481a702e919ce337895b0ce628d414a45b18fbe16c2530ca61165902b60568b2a94c312140ca4a5f963207f2523cb3707fa121462c847c93170a1c138898a8d0b04d434842cf8a320d0a11ac2cf04690a6647a862083fb28d4652829880df19cc5e6868480c72cb4348875500c601bc0fe4a459b2a2d920f9c1f303f601943aa4067965a1a44033875494332a04651466195aa200c52a866093f7)) (q (ReplayFast.packedGroup 6 0x28d407787e90972225404283810eaa08842148045026a05c2055cb370c3e15b47b08c3d166e30bc72f8b2d0dfe0e0c6a389130576002c16c8da50dfa39dc176812f04c620b452a8a4f090e356c0038c290cba091c0838eef1d8e2d0442f835911460e043fb84b9096e12bc28788650dd206f41b18eb1166236b447c8dd70fc233145f687010aee246c5e18c0d0156141c5cf87090f1e39a45a88e7f1da63b9c4df83f9006a2b1c10d82550e5610a479f8d95019a04d40938cd90db233a41b586c718620f043b18f2f17a61b846e189830dc60ac47a485ed0e420342115ccad165107962c2826d05da2cd40f2846908c61f2c59d86630d8e26942c441e59d8e08ac1768dad1cc22cd41238107000e351c48982bb00163bbc59487130f8230a4602804b12361f843ec8dd714d609dc14a880313e202ac3f38be9023636945558b9f047a08b4117865b0dfa0f6c2468e691d622cec7968b230d521c0c46a850716a214d40f289af1da615dc79f870f1dce302430389bf1d761c644c18ecf1e923b8c7ac85051e663d147aa85cb098209845dd859d1ec215b459b4585966a16146178b368b0b041c6568b2884db1774596422b820e32b2103c127032d03be40a827f0dfe0e0c2788ac70ef2020c04682a50572033406b85e881a314141f94035966e0e0c0328b31049e30d4122831d01d600ac11e803481672ccc45d88bd05da091c083800707962a345478a89116e2fd459884f10b1e1f0460280b114d60e04596826d097212dc25385130a1e14241a6834f016630f403288c7090e04bc1228b370eaa093c45c831d01d600ac160818501a22edc11081fb0b0a046410380ef0d66198c1f840b3917622f41768a8f151230141c080b30162001c1e58c29048e1f0445b8b3109e219742258a8d17ea12e425b85130a1e14241a6834f187a0194243812f166e17541278c35130e0c74075802b047a08ac068803484db18f459b4035806a08841368127023202a42c2804d01de0a522c7ccad1651152659785b712a5117e2e18c0e88972a2445e88bb10822cba1e5cb2b151222f445d8841165d0746675863f19d1064e1b48277009610020c0cb2b166a2ca40c0819303a2088a1b8c7dd16b10d265968381026a32aa097cb3b136a198c5528a3914cd03c659d8b35167208ec2a440db90362cd2054c6251669001e0038b3080732cec51c890a800f02d42f28b29166e30bc59a856d15f20e0c35e85ef0be2117c00384f107960bbc59586ff01e20da459c80db0bca2ca40788369167206f435e8b370ada17bc2f883cb016a30bc59a82ef16561bfc66c814108be187c60684f11cbe2be462b8d5b07063bbc6628bc7000e12dc1a4844b0152143c25c81410dda0aec0058da50dfa0bbc5958dd707a236842f38bed091a1c0c1b48eb10a0e2ce41b18371037a20b46a38af908be150c7b08083165e1a840458961154e2e7c47d88bb187a39a436588ab14aa23545898b51007236b2054c21b000230d412789ff05da2e1c455823d01d628945898487042602a451a8b3b00562cbc55387b70cba0c7453a8035044209b408c8ac10529036e42f827f0ef2036c57c8247075223c42ab40db902a024c0468083165e035c06680db12c21edc45d83170abe0bb415c82a50eaa28945898075146a2cec097822081e302d42f28b29166e30bc72f8cd902821bb415d800b0bde17c422f861f18ae369437e856d07962cd41778dd707a230346d085e717da12343818af90a8613c47b083831dde2f1c00387e906b212e459786a10e7e2e7c73488d50e0e112c40a880b0126023459c8eb112c21edc5a888bb187a3b1c18b831b05da22ac52a8ed304aa0a9458983931cee1f643878f3f1d162cec7978e7f0aee181c5e98ee71d7626fc76789831dc63d2428287211e6621647a285bf098209845dd859d1eaa3d442c784350fe203c43f1825d01ea0f5a225c4b7097217945948b370ada17bc2f883cb016a30bc59a82ef16561af4123815507521d6c4ff8b3b023620cc2258a390ca915b62898860879715b41e585fd165d15b659585fd165d0f2e05a8b3707061794594828711463ac41ac836d1cbe33640a086ed0576002c2f785f108be187c62b8da50dfa217c6eb83d10a2630346d085e717da2f0c2838d470d7a20b45e38649166a2b2c365886911562e1c52a8bf10c423d8459c83630a12143c6ad8eef198a36b45698b9f0f1e2d4401c80b5166e0e0c2f28b29050e228c1ac885f0a2617bc2f8845f06da2cd43248869170e2b2c3658bf116722a8c41e8b2f0d8e198c3d540399e5e1b2c3a88e771bae2cbc6ca83930cba1edc3ec86d91d8e15dc1e08ed30e123b9c5d886e10c0e26fc75d89831d9e3b8c2828f331e961c842b687250dca1b8c4d38735007218d41e547ab934a266a35ec5ef0be2117c2f28b29016a2cb459b861f87061af4324885f06b2144c1b68641166917a63aa8075044116f608a88928adb2cec7978f3310b216fc2608b7704c114fe59c832512e9100e377891487db1c640824007800e179459443eb80ca0882003c007166d039e073812f82320a52003cacf178e17bc2f88b3114ee13ec05a8383000e1eac0978513096e0fac36186b7165a2cac36485e9185e2cd21f5cb310f5629fc5428bff14622cd44348641095218e41778b2d167626e459583a9103a202c59c4007978e) (ReplayFast.packedGroup 6 0x25dc37f8b2a885310a45e089b1109d1a8659486b90cae1f1c580468188f2105a0b1c1630d8a2cb2228c45708a119862758c7e8b5b293459a8605166d04e609c8b36858f0b1c28145918bca1e4459687ff0b2216b4595465b8bca1f6c3ae44a7894e178220fc41f0cb5011e1b680468cb704ac206458f9ab2163a32ac56b058f39dc73f42c3858e2e5c161464d8e12161a324c6cf105107e604884e5041207e2106c267063901de1418383167a09541cc8077041a151423b802a841b2cf427b80fd165a08343618b32841b2ccc1c18b3d050613dc07e8b2d19060e6443a81350ffe08345048af90c922cbc55385990e7e2ca42b687951901192659e8ae5167102b65958a49015915964d58b2481b70a1c13880da809f159402743e787ce2f845a78a1f0da1191e59986c3168918fe1388b368c67121c299462f842624a451a84de8c4b3ac459c8f41058918865e68b2c8c3f36542348dad178117f65958463186d13a6065807489c3138427488c2808f011c3d143bb99b223641dd45f797c220142cb45f387c2227446645e98706006412484108bab024c40a45cf870609c43cf446d8dea2ca21dfc5cf09de2a621decbaf19310ca61158b2e813f1bfc1c1836916662be44b2821b102a000404f8b8b03fa0ca4192876b077a1d4436585cb11721ffc51785f6877b1dac192832903fa2ccc57c8965077a1b342e588b914b22cba1decb2703fa2ccc57c8965097a240c54388890d222e3445c844902662efc2438a8b08ea0ef402288e5125e2c3c1df817510f611b407f846a8b97121c23f8a2a8b63069c0d189a2875b0eb4128887280ef2cf423b807686672924406432d8eaa0cb419989fc8b5f1a0459545a197da2f0a2b1c2bb11f10e3e3688bc0813b2cf404f809d12f208b404f8b351486102a100c56314c6248207ec0fd167907c6361838e83df23cc59c41ed95ea07c40f781ed040213bc5b4459782822f845a78a1f1709163e0b88d63169e191c6a38b8482fb1bdc0be418f88620aec37e88f9031d161e3e98b388b0b2e6459640ab81562cca2b5ce9b16a114ee74d8b7e8a073a6c383449f9d322dfa1aec35d16a512663f6870289271fb4742448d891a1c0a23ecdcd155511a66e68b9e86970d2c6d1444b86963692005c34b00150aee15d8da488630aec00542f385e61b5a214c2f30db10fc61798da087cf246c36943d992361bb20a0c1410da50f5e3a18492830f0da40c343cb8b2e140a1d2cb6b166102060408b2c87170f6452241c188fa2cda009c013038105360a68b2884eb09d42ea43718a762cea1b1c3d916c90d7e2d08b2e816713c4059434f8b0e2ce219cc2830ad50bf6245838a83fb28e40fe42e189322cd213ec5b1165109de559898084db0ce459d410d821a18ba051c0b5014508fe1b88b32845717f459942078212127a102caf70cc102ee43480ba8407042436041ff82160e92097c2d91ab60d2c097891b1819079657c835e81eb356c1a582d901ea375c5548bed113204ba0dacb3704e20bf20c9cb330bfa351c48982bb1bae246c4f880f51b4a2aa45f688f882fb1bf40be418f97da2aa20bec633155105c60a086ec825f36946d085e681fb04cc17340f796b6167c39385f281eb002c6d286fc81df118c0be40d7967a0e645a440d18c361f02066ca8709ee31aa059c4fb07cd021610981c6807709f40c94035965e2ccc45d88bd05da22dc01a8b3d09d62cdc1c18255151202cc1238085096e144c3a78b29166219445628b2d102a19346178b35187a121c01d802b123e2e6a059cb33117622f417688b7006a0f2c5478a8911e227fc06884b70b762c7a042c247167a13ac1c18255062e1664594863d01262cc201acb3307962a3c54488b71176001c04288f10d9a2cbc59b8383016605c425c84b7095e129c28785090b5e219444a85bb1652084c1c08b2d166200d41a780cd0032007c09740cd816222dc59b838300ca2cc459688f1044e0f2c54488bd11761d54077812714f201f403c815302aa08140ff87c1049e03ac18f894911860fc458d8b34806b12bc25c88b7166e0e0c0328b31117623c43668a8f0b5e2ca4284850f096e089c22583cb15062a345448bf5117a30bc59a8acb163630f45128b3b090e28d41d4880b006a2cc41d4838300ca09fc40a8ac7012624942148257054a0ae4124823f03f204d409386a30eaa088407e804500ea03d407b83d7086206d201ac359037a0d8c01a8363070601945988083012610a404580d7019a08fc0fc855f024e0a5407e87550442046c02b807505c2080c35940358436093c01a824500562fba0b8c6cd000e0342097c249138a15fa077cb2d07961d5459b822100ae03bc127812f043503be59b838302e60b040778b34825f0554096819e81df121c61e40d18706089c30785bb071e2ca45968b310702217c278827f10a21de459d83a9102a222456387c10852092409380ee816715b43078b2881572cbc2cc85b70fbe063a042cb2f166622ec45e82ed000e112c1e58a8d151e2a2445b8bf503ca22f45448b3311760bb4083822b016622f45448a8f166622ec598844b07962a3445b8bf501560bb4123808509e2091c59b838304fe0a141248ac6810b021459b801b09e2001c1c1861f04fe0a145638b2d056e0ae43ba8755040d02161768b37050e001c61482470506187c40a8a25165a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1437084990a0e0a9c4628ec70e12181c59b8e77031617a460a8f3f0ad63b4c77389bf13063d2439080dd198609f42e1875d17623d642388856854f0d7c59b419595f2166206ec38316562ce41b4882f0442011415340d9863e2ce41958eb319b205c437c8d5b1ac617dc2b18dad1662184446c8bc70fee200c0788f2f167600fc57c8eef07021f7c02d851310ca142428784d31ec2051435b86cb1bae03d45958d4717da20b40ad8b850c96065459e8f3f0dc2126428380d51986021c580827d0b86022c3ae8e6b12022d3432a8e5f1d761c2c76a8bcf0c0e26fc38c89831e923d642df84c104c22eec2ce8f551e8a3ccc2828471080612cc0e1865f166e2a7c73b854d16cd035659c83691672134c3d88b2b126a1e0c61d80450332035406e820f01b2099c46d431f8c222f1c0788af90d8e04fc18f83c900b61be401f80f10c222f1c363813f0b6e24fc3968b2b063e013c3278b3116760e043ef886509e20ea4365815b0c960f1c1c18b36878f2cdc37f83a7078e0a9c50985d50abd0f2662f874f11761b2c65642a796561d5411088270332038406a80c900ea0a9c1ac43c7966213c456e8065039629821d3c5c70a590c7e5988b3b06be2cda189ce771cd62ec41638e7f0a763b4c38788d10dd90ace203851d09d60cb418f40f196762cc459b835f0706016c59a8271175200fc57c86f9070225bc1158b2b08c603c4595846312de2cc457c8aa70f6e287454385990c1e1b2c0ad89070c961d2c25c83ea81e32ce4078823b05660c4c0a286cb02b62314104435f967a13dc07e434797d2111a189caf90b310b3e32e822284132ce432589a30942174a078c4b701e1062e09984850c4100fe167803f05ce28e45988bc703162ce437c838100b62be455280cd04122cdc1c1859902b60514365864b13ae2cf422e85b11346067c001812d04860da44444209966200fc5528af9019a0b3c1738611178e062c59c86f90702016c59b835f01fa056c0a286cb08ba192c2d889a30812135c5878bd1180e021a01fc6f91ab6002c66c81711ac617dc22586fd0ac6062c59c8b37070627a472f87011cee36b402d8381059e2f1c3088b3b0626351c5c28b2b105a3cbc598832b1d663bbc57c803f059e197c57c86f91ab6002c66c81711ac617dc22586fd0ac6062c59c8b37070627a472f87011cee36b402d8381178e184459d83131a8e2e14595882d1e5e2cc446c87f710060cac7598eef0fbe13c422080fd1ec216640ad81450d96192c4eb8dd70dc2082479f8bed093230547348cc304fa021c283856b1cfe170c3ae870b02f2181c75d87191daa2f3c4df89831e923d642df84c1078e2eec2ce8f551e8a3ccc2828471039e12cc5b381c3153e153201fcf8b06be056c0a286cb0c96275c6eb86e1167a3cfc5f68499182a39a446285070ad639fc763870b1da6181c77389bf13060e9c46c87df007e0d1c14181c518810e9e7b083c9086e14147a88f5308e2279c619435f95f216621a3cec719b22ce41958eb31dde356c24a803f1e7e330c13e85c30a1a39ac38c86551da63b9c4df89831e923d645ab8f551e8a3ccc28284710f1e2d32104cb3909a62cac1b482630a7e24d43c18c3b008a066406e80c901aa083c46d88df01b22a520cacb310c9604cc28e81950906069c59c876b166204cc59d838504422b7403088d7098e082403543138fbe2d62173cb2b0cd6125a118c3a704610b3e0c58b39166a27cc59b426982b616620c5c6f90b6e0b9c5e38611062624fc363872d027e0b3c13483470fbe16dc5808c07156e06b42db87df04d624fc01a85711386062c491434795f21d3a189c7df178e184459a879f0a361be41af8313166a2dc459b43138c0204fc189856f0a320d0a167c5b7127e1f7c0918af9154e152405581ad068e0b3c33a457196e22cda28dcb350c222f1c3ef879f0f56180409f8aa70fbe15240d6851b154e2be4055451b84560c4c1a3851b0ae11eae59a8b71166d1e7e0a4860116e22cda12fc8a71466293c4ee825e85cf0b9c59e86f907021f7c02d8b3102660d7c5958621090a2cda173cb3d16762cc409984f705ce2cda3c7c9f3166d195624986548c1316ac30446c7927e1b1a3aecf511ea6277c4d689e315a91d3e4788c5e8e8722f462f40f79b5a36d45988c4508fa03dc39bcd95178102b6595866b01591cd60f28b3a89bb052426e834317060c4a191c95f196902be5988091064607d40574061966213c4030472b967208ec26983088db721fc44b44dd8db61372393ca4b131113164b189b4881305642624301967208ec2698300880f101c20486208e0f001c7c5470384e22cda371ced50dc5110614184408def1ffc39b8d4707cd05060b881411ac6351c6ad87ff0e6d1bd62b98035153915ae19888a50ad51bbe6da861e8c4b3d0424f86251da60cac3858ee70ddb181c4df87ea8dd308ec15140d7967a11dc06b46e39e5e2cec20186ef0a0a3ba47998c128bf717ec7638ece8dc3375c5968b2b105a0b645e4889f0c3d1b660038a968daf2cac22a80e88da71b2c51240878fbe021a367c1a700ae01d2363c7df15f907e659883fd03f2230a362c82f007e021441346c1965e1cfc2a446bd96661cfc41840f1966a2cec59c84d306ca03c22a5c54b16511ae673585c88d672d9c2c3466582921992201c403039d08d611a8b348d47) (q (ReplayFast.packedGroup 6 0x4460888b36827f061c3de8b370b8e1fa40148acb027d061e45b87cd166e2cc409984ed16622be44a88823147e21c412b881d030d06861cd84ed090a13241ea8af912a2175a0c3c57502c1060e59884ed1672061c4b28aa5030606cc5948b37167204441d883b301c1060e59587dd0cd609941a988330305061e1cd874c830724ac0c1411196622594552873f0222091c3658663136a28144d787fd01c10446598885d099a13442768af90e7e1bfc2428965154a0da40998a3900b61fa405a80b10c8e062c3ba814508ba12cc2098c9b0ffa252c598813302ae086c08881a113da10943c2878b04ba1f643f084aa827f0db40c3813f0ce1060e59587dd0cd6060c0ec41b383660e6c22c83d51662212459b41b3954a0dbc51c873f15f225940d98aaf0dea26ac0f382ff07a628a40f181eb09f22b9c2dc87a885ff016c17f41b392ca0dbc51c8af90912016c59c81b316620f1c02d82fe878f2c4c1e9815b054e2cda0d9c96516561adc0d943a782b211421d0c05b090e1bec31041a18f1a06820eccb3b16561adc51d866b03b23182188c311166d0dbe5718b36864317941904363959e29c2190c2010fbe1cfc134431f8d96241a180cebb0dc5090e59d8a4904850bd66a3891305762cac4168cd9170a2f242f388d908621bf459c832b1d66330c06383db0e0a141c384860702c61c643758f591e92260c4df8ee71da60cc460a8d9506c50b9e440841082c73d447a981630a190b5e294861e82c727944f3854a815b058c0ac80ac854f13c4147c5b10a6505e60bc8eba84fb2be424d426b8276152a0b8c15b0789048609081370f89013e6d6804e808f2cd413882d5008d03de0b88563018e20b45958d4507e203da134caf90d3509663a08566848324c43d0422587f217ca063cbc9018d080601f873e83e70a0c28983a083732cc410d8157025a07cc0cf41ad824e0ff205ecb3b1672134c231823b06ca1cac05e827114c60ff410080490545066636588c4832b3bbc17a413f827e10120bfc283081d059e3ef8af11542090208fcb3b107a1e6a020c06f09b6010208ec93b09fd03863e08c2a81b302d434c40d5889a1252063cdad1b6a1cdc23e40bd8476134c4fa40af982a15aa028ce690ca9013e5e486ee807f1be43ef805b007e2be406c8bc70c222cc402882e700ea013c59c80af02ce036405787df007e2be402882e700ea013c59c86f907022cc402d864b0c222f1c28988650a12143c27881450d6e1b2c59b80c7166e257459c82e706ca09c405e848701c225c2063c0c70b620522063cb3707062ce40cc819f090e11d4096898b17a2021c06a88a30192031c0bd817508d611bc08f811c82cf126c19184fb02ce16c459b416795f20c8c27d8329154a257459c838105ce192c51c8199033e121c222812d179618e45e88b37050e08cc0438383177e17a41b480dd114613cc02280c9049e018404f823d044903860cc828f05a2286205ec7df17962f4436d887d0c1102be3ef8af901b20144173807516621be41c0805b167a275c59b407582b6071a027cbc700a21844363804f027e16dc49f872d166203643ef8b01007e1be41c0805b00ea2cc437c838100b6275c59b4075967a02bc4ae82e70c962adc059883d127e16dc51c87df10ca142428786cb166e0e9c1c180610b62069c03a834e815f257457c89070d96166203ac1b905c501860cc82b5090e0384064898b06b1014657c822b165609a406c8bc70c222cd402881e50702185c0308b3904562cac57c8b3112ca2a94543849b0df21f7c02d80af0c962cdc1c182710b9e16c45df82d515621bc420484d7009201d4307881f0d9602f426e8167087502be1c08b310df2016c59e89d7166d018657c81e5082a22ec176859880a32cc406c803f15f21f7c43284f1028a1adc3658b2b015e014459c8061166e16c40a440618df2356c0058cd902e2358c2fb844b0dfa158c7308701007e375c5f6848d0fbe219435b8d47170a2cc457c8dad165620b43708e6909260b1c0288eb30caa2ce4195870b166a0d9406c80af0a6a25741c0805b02b61b2c0a285131ec2184446c8bc71dde14740cc819f1e7e121c0968b370ff2173c75d8ed5179e26fc1fc871902fe022c2d5830105da3cb400087c119862a9422e806082ff2cd459b82710a2612dc26e87810f8210ea0a4caa508b901862e1810480a32cd437c803f0fbe219435b8b31165602bc1c0805b02b6192c278850f0a1218445e380d90b6e2adc0ca8b3704e22ea413e8051035206940d3875511ce096456e806105c60c840d6817f025a093c4c487c105ae18040a4867680a32f1c3088b3704e209f402d8ba907021be406c803f0fbe219435b8b2b02b609ac2db8051156e2574598864b0fee200c57c8199033e17f45ea8487026a04b451a87ef0e360a9c12c81ad0cae088c08d8149133a032421d42a782e6088412b824f0006138c3e0879309fe24e42d9427d86b20dbc1b6864e84d72cc40c58b36832b0e0c59b405180960142057c6f9007e1f7c43286b716622cac1c0805b167a062c59b4061966213c44738061015e09aa078c9d313aa14dc3f9827681b32be477786f91ab60e043ef805b16763cbc07888030fee2f1c46c861119b22cc46d681711ac617dc2b1831f16723acc19580d91f1606540a286b70d96375c07a8b2b1a8e2fb4416815b0c96) (ReplayFast.packedGroup 6 0x155c1d48815158e08cc12b87c280770f646a383e705762cac41680fd1652016c39f8af91d8e064c598803b0426083c108808500ea375c6ca86c31b3e23e46ad889f17da1b4430f849901062ce4759832b0a0e1c2459b8e77036a0e0c37f8271182a3cfc5d4856b1da63b9c0818b3b1e5a2a9429a80e1019a0f3c2d887190a660c542458475000e12dc25c8a6d0f161e0404981b8820709c459c836d1656118c41780e9047618da077cd47165620b466c813e81071cfc57c8b2b165200ec04286cd0d861b2c10980750422083c07e8b31009625bc02d8aa711e2241c54386d9060a1e2c176864b00022cdc0da83830dfe09c417e8ba90ef201940dc81f90eaa0dbc05884e9010500ee5948b2b00960db407e896f00b62be408187030efa03bc59c803b02aa0cf42008b370706093c1608487183a18e414b403b81de2ce407e8af912de040c5988b291656012c02d873f00762cec55280cd166e16c40ba8a351496191429940ef9652016c59580fd15f225bc08187031662012c0c9836d198a0f646a383e7057620b439f8f611d8e2a9c6d688f9150e08240aa828f1bae33ac5f68b371cee0c445e183831e7e03bc59b838316522cac0258463052a0464624824f15d103be59d8f2d0a6a03840778af912de2a1c595805b000e12e43ba806500fa1f2c39381ad074103be7c58c5f0e8622ec777826519b2356c45a80ee841303f44b78af90e7e2a9c37a8ac916622a1c66283d91a8e0f9c15d88f91b5a2ca402d8b2b02061c0c0c9882d1ec23b1c59b8e7706220e0c30287051e7e2ea40178b3b1e5a14d41048b2900b62cac07e8af912de040c3818b310e7e2a9c5438b3707062ea40178b3b01c20c440258007006a12e43ba85dd058a01941b742099f16317c3a188bb1dde30bc1328cd9016a1c4c6eb87731ab61f845f686d10532013c077407d852a046c03e867f0a8103be2e18c15062500be1c18b291656012c0778827005e093c53a410381fa2cc45948b2b00960db44b7805b0e7e2be40ad86c3065a2ce401d8b3b154a03840668b37070609c42d88533133a05d4243810308ea046c51a80ff103e14f411e887b053e23941568209042a2fca01dcb3916522cac025836d162e30ec0778b15068600ec423877d078608a4200432d86921b343618b2b02b61b2c07e8b311652012c4b7805b0e7e2be4553874f11e22a1c003832d1676038425c8b3707060b141388ba9178a0dbe595873f15f208843aa81270a6624cc317823d184d0c6e595817503522ca452e87ad18f60244473834d06350cb63658af90d9a03f43a78b2b02b62cc4594804b08c630ec07787b504c629740d48b3707060b8e17e82e311ce0cb21a4c05b03690d0e59587830f6903f657c80fd0d6e210a17fc8f1138103f659e805b15f20bfc59d896506862be417f8b3b12ca1cfc59e8aa514e62cac02d815b0d8603f459c8349167a016c0da4349966a290c59885330b622cda1a1c3cb147206d459a433d96520db41168400862b3d847c586eb1dde261207ec6cd0d960bfc59d80e111e22cc407e8b36860b17bc4e086170ebd06d659b848503690bfe598835f166d039e5958b29166a0db4025863f01cd00be5958b2906da012c2318b1d0f8200ba14ccabd12de074414c85fe858b2cac0d3888112b6026c51a823d09bd03f659e84f70ca203f425b8734857b222c162401d803e007409c413b827604f42d64015802a005c09c4145890e1b9a070c0e1028a05641158b2a828b03845948af9028a2cac0ad837d16522cd45b88b36851f1834308817081c30384595822a828b2c6459b828710bd03865988b2901c22cdc430805b154a1cfc0f28af912ca0894059885f16e20a1c4288339166a0514365880f11e2121c1478b38854f336409f427d8e7e22ec45e88f105da26d2132c6f30af61272112c73f04f9004619e801083d7397c5a685c90a75038659b80e116522cc40e581c90c79079e59c89fd15021d5404483450609078e4ed8ac28367119c1bc41ab8842175a070cb2901c22cd459b827110bd06863ac87bd0a49061e2cd84b0828f08f44b6413f998a1b445948bc1078104463e0858a821f2cd40258375047617445c98b0c821711e41d583a681c3038459e813f166e2ca45ca895d1472042c0a28a2515f1042e0708b3d027e042c5948b3710be2e54087898b0df628e441e827102220e0c1a1858107222cc42e68b2b062a0ea4338828d1111043e59b898b149e295437d8a39107a09c40888ab712ba285433e8bad024227540878145144a2be2087ca39107a04441a18581072213f418a81ab0ce224f42ca86310fb21e943fb86ae82172ce459b8b29021e2ce40708b3d166e2ca402d8c2b0162061c5948b3901c22cf409f8b37185602c41b486ff12ba016c598810b0752264c39f8aa515f2205410d88890c822514000877711822c6c15e82ed0cc60dac1a48c048217038459e813f1472042c0a38145144e2be20c3c85f0c7a262c0aa84870df60a9c598410f965630ac05a823e8217038459e813f12ba28e439f8aa515f20524085810f0cc60dac5f38183934a28120a5ced30a0a2f3c4df8224827f2ca44308b368223052c33240e18366060c0708b3103422cda070c965030620f455b81b314722ca433f8bad035e198c09f8183107a2adc4b28265165606cc594811107620ecc59b80e11651))) (q (q (ReplayFast.packedGroup 6 0x11d421c8f3f17f60f347718f510a0a1c641f08f4907e61c9437280ef16cd07e61c18249048a2b1a0dcc6ff070630bc0eb80b100ca05cc124824f0442015c0dc41f79676155c33f8bad107a21a440389d30b2a2a6a0bac1a302e904165988cd90e7e033c3658af916721b343a7800716520e043af8eef1d8e3ac436186b701ea20b41ec82d9057623e46ad8d470da2031c5e185071cee375c0278c15166e15ac769870d05fa23c41c18dad12de2a9c059827116e20db4025802f058a12dc2848b3b1e5a14d43038105090a1984424868d0381041679f8719020a155c33f883d10d221f44038a9a820b2cec29a8f2d1a8e33144b78aa71ec20c6c0828a350b861c6c469863483af0e0c3bc81c9049e02440b9402f805e06761248642819f2cc439f8b39154e02cc59b8af9167a121412a8133081a033c3ef80e50bca01d43c58bdf094a0e0c0ea40cf96622cdc59c8b3d0266121439f8aa701660954206865112fe0d7c7968b3b1d6220b473b8af91ec23b1c5948cc507b20e0c4368c810dfe0c5c66c80cf01261d647c587491dde0e5445d88bd1a8e0bb42cb8851010a0aec188802b08562fac5578b351cc218140c9804b025223e46eb87050ce606345f685071076356c56884cf071606720eacc81141906763fc8624832b032c61d417786d216c40d381a3094224b4079402196760e0c59c8aa7166a00843a580650afe12e419d89ef06b5040611981d505fd029e05a88a281372cec31386290c5a18ac3c989fa80432cac1d48b350e96029c3aa822102ee09e4093864b10a6008457681fb013608bc3bc40a7966a08dc1f480cf0186029c14e8c1b0631037e035829080ff2cec5f58b311bae085c10a8965154a3cb46a3891308622cac19584f70e7e2be47b08ec707ee10ac03f84270f0e037c55781d7047a20cc759821101fe04044ff817b19621e2c5d187591f160652012c38116762a945958b3d09ee04cc39f87550a66224c08d868310de08cc2f7878b0ebe24a40128ba3044210ac0898be50819061e0ce892902c9051610182ee82532cf4595804b02e61a34094840c81fb2ec4175405f9b6a0fc40c38bc8807f2cfc15a403b8e7e2be401d803f0fbe179434d403b95f200ec35b8842807703f44b783d908622ca402d8af91ec23b1c5958d47105a0f9c15d86fd00762cd472f86411ab61b445e485e70e02017c59c8eb306560da459b8e77070605140ad8155051e375c31c8ceb17da121c2468ad10a0e1c2459881f71bae2cac5948b3716720cac7598cc51a8e356c368882d1d8e09fc42888151dde1f0479785251b2a1b8430381cb1f16228466c8c0083ef0b0412784f2828b2cdc594805f16720cac7598cc507b210c46a383e705761bf401d8e5f165620b457c80fd12de2cd43208d5b0da22f242f3870100b61cfc7b08ec7166206b41888f3f017e2cec7968aa50a6a28e446988390c6a3bbc66c8dd717da22d42468e6900a2141c76987091dce181c4df871913063d247ac85bf098209845dd859d1eaa3d14799850505d62d346ca8c00817f2ce41b48b2b105e02fc10980850d96032c0798127034605142738932817f2ce41b4882f07062cac61d80f3003e03a4325834308b6118410a821704ce228c05f88da81972d74108820f07062ce4440848b08ea099c46d831d01960ab436741ad96722cac4b7873f15f206b4143838316720da4595882f028a17a407988271102083c108848b08ea0adc10641ad96762a94066898b0b6218ca0a2cb2b024e068c0748145033503ce2f4822080bf0f642188d4707ce0aec37e803b1cbe2cac4168af901fa25bc59a86411ab61b445e485e70e02016c39f8f611d8e2a9c37a8b311b5a031c5438ac9157a123459b8e7707062b4402f815b00ea0a3c6eb86e10c721f643f08e69090e293c4de89a10aee153427782c71cfe165479f8f5317a61c2424f8ed301e621447778f2f0c0e365464982a716cd03ce4b882c1115a093c0ab809306e6249c34986190c2a1d8202fcb2b105a33141ec8d4707ce0aec57c80fd12de00ec59a86411ab61b445e485e7018e397c73b8ad116522cdc37f838308621bf4380848d16621cfc5538a8700b606b407986cb0d9a017c3a788f10426001c182878b14260bb43e1800104ae1de456281b880bf016c59480fd00762cd41ec84311a8e0f9c15d86fd1cbe2cac4168af912de19046ad86d11792179c38080c7091a2cdc73b8ad1035a0c4437f838316621cfc5538a870d961b343a788f11426017c5988b2b075202444138755024e03a432581190a6628d42438439145a0f345658153046606d202fcb3b0aae19fc0708acb00be046c25b823305fe1d6c0ea40f3966e06b41888b2b0706351c4168af912de19046ad86d116621cfc5538a870dea3d8431c8487137226ec4d085330a56220440e8bad034616c407981751d623e2c3a185071dde33646eb86e11b2a300441489b51635075604a8a60836b07545304091966202444988a61039607da0d6cb2b0dfe0e0c57c8b310e7e25bc5538a870dea19047b08ec7050e3bbc041863910a2289c24389bd13422cec7978a350a66220479f8f5301d216c44ec8eb10a0e1c24303871902ea3e2c3758f591e92260c4df8ee71da60cc474582a5102d05d60d281a90706098c171408384fe0a1c1c18af916621cfc4b78aa7150e1b2c36688f1120e) (ReplayFast.packedGroup 6 0x1c7446683150a0a3cfc175848504aa04cc3fc818705260b2a032caf902b61adc0818b3b154a1cfc066838304e2029c01d896f02ee012c1ba86c313d2273425384b7097201b43c08c49025a1e9c34881130702268c1fe875f0d9e00fc11e80b68077056c36186b70e7e2be459e848504aa04cc27b83830b6209c457281290d22029c3a340218096056c36686c30d6e1b2c0028b3716621cfc57c8aa711e202cc010896f0e9e1b641c185b104e227a425b84b90f02312409687a70d22044c1c089a30ebe0b12010c005166e2cc457c8b3d06be194459d84bb0dfe06840f24005966e2cc439f8af916722a9c05980cf12de1bd41c180050fbe03942f285b705ca01d45c68021166a197c49f812300ca2ce40028021166a24fc2db87df024600ec1018aa70d9623c40e940658c72121c52788810a4e15fc3638919159a223c43c8a2680432be4002859900f22ce400285b7019e17943ef8af90e7e2a9c4b786f50d961b34478802113321fd443b854280432ce457c80cf000a2cc459b85e505ca01e436586cd0e9e09c439f87df00ea03945c68383154e25bc37a8abd159202cc0328b3915f2033c0028b31166e179417286b70d961b343a788f1033a09c439f87df00ea03945c685b707062a9c0598a1d16c600843a5857f1672088419d86c1131a1a5a032cb3b0136193c49c808f12860d6c32d84b911ea13fc032806f07fa01f2048c3fd0d9e088203ec23d054101e657c80050b322cdc57c873f1662033c00287df00ea179417280e5171a2ce455380b30d961b340dc874e800b2be40678b39166e1cfc553896f0dea2af45648dad1d6220b473b8f611d8e33141ec800502b601d43ec87dd0fc2375c6a383e7057623e40c78bed1786141c0808eb1000a375c59c8af9019e33141ec873f16622cdc03a87dd1a8e0f9c0c782bb11f22fb45e185070fc21f64594815b010a05541c18dad154e25bc37a80b3105a39dc7638271009603ac002815502b62ca457c80cf16722cdc39f8aa712de1bd403c863913422dc46248aaf096e08e203ccec71d6200146eb8b3915f2033c1ec873f16622cdc03a87dd1a8e0f9c0c782bb11f22fb45e185071cee20b400386471ab61b440278c150ad63b4c3868aa701662ca437f838302aa0244025836d0c0a056c07780851b5a25bc7b08e610ff23aec39c8ecf00f22ca437f846304ea02c4073407996763cb429a83cf00fa2b7c6ca8bc10dbe2d9c2f683f513061c747778b7118920d0425b84b9049e3cfc03c8485082d03ae7c58eef185e312405a824f19b2191c53a817301d6356c368804f182a15ac769870d010618e414989a1052a04645574101966a397c32086390a9a2b446ad8a4f137a268477783310da217fc2bb8f3f1ea63b4c02787091dce39a44df8e7f07f22f4c38c8ebb1d9e3b8c28283e11e920fcc39286e516ce33642e1408395923d8476387f901062cec0ee829908bd020e0258463045e2d7a03ec2710706075c0b9807d0492292c400400596522be40678b39166e0e0c598873f154e25bc37a80b31d6220b4041808501de00144168b391d62033c5988b3715f2020c077873f165202146628383154e25bc37a8ac91b5a02cc73b8f611d8e181413881930e0a3bbc61780b51bae1c4c66c88af0ee6191c3f08d47005e356c16c812f171a2cec79686d117da06e429a8299009e3e2c2e18c1506263cfc6408a46800b2cd472f86410c722e3424389a111022abc2bf80050dfe0e0c1d488af0122209c12480b9158a2054075400586522be43a18f8b1dde0f64218896f0c82356c6b18be105761bf447c87010e7e2a9c37a863913423d4c4dc881d137a3cfc4dd8a4f1b5a39dc59b8b3100763d846a386d1018e2f0c568850719b20404083886b1636289451e85ff0be2351c662855304163654002864882032be466283d912de19046ad8d6317c20aec47c86d1018e2b4462f8f8b16523d843a7827d0cba3cbc61884b106620e2c15e40ef998a0f645948af90e7e2a9c4b786f5157a2b246d68e77166e3d841c08775145e0e4c32c8cd91bae22bc0a087070bde17c436c8eef185e1f646a38be111762cd472f82bb11f2063c5c386410a9a2fb43828a4f137a26ec6ad8ad10a0e17fc13e838b0b8620a2041c3d9166e2ca437f8af9019e2ce41c18b310e7e2a9c4b786f5157a2b246d680b31d6220b473b8ec70d961adc36186cd1a8e0b646ad874f11e21b4415d88f9000e031c6eb877301ea2f0c0278507182a15ac769870d1dde03bc06786cb15f22ce4366874f000e1cfc3b988f1154e25bc37a8abd1592041459a81f71d8e3ac436186b716622ca43658af91672033c366874f01ea20b466283d905b20aec47c8d5b1a8e1b440638bc30a0e39dc6eb804f182a2cdc2b58ed30e1a1cfc553896f0dea2b24003878b0fc22af43b98105166a153472f8e691cfe2f4c39c8eef137e0fe437f808310be33641c0875f11e20e0c6d680b3075230ec0808b31026625bc39f8af91522317c4cf84b9109209042a2410181223cfc21a81750f6a013409c8101159504e672f8b35157a2b244b78f610a8617fc2ca85c30ce22d9c7978c9281df2e340dc8b351cbe020c734885f1cfe12dc28484b900ca04e45e98ebb0e723b3c4df83f903ee2e3409c8b291bae0bf46ad86ff07063d8476383a903f2209c1108755041e015c4408d950566)) (q (ReplayFast.packedGroup 6 0x4bc5f6882d0c72293c52a80650fc21f641df81d11ab6351c6628f611e5e055407a8bc306563b1c10c854d0b4e1c2404286ff090e01540368cd9116a305400d84351dde181c7c5836907060d640688dad1e7e170c45083131d6501fe1c1827f05722b1a02acb2906d2011402a827f080101f67778d5b165201947c586ff06d20e0c0428cc5105a39dc76383810eea28bc66c80a7185e202c45a827f102a397c0f081cd182a39a42008013158e37046d68d951cfe011464382550b8620ac1ae84351e7e0c4c0f5858680f3043c31c84870c8201941c18085110201b40d18b8d02321dd423280a7050e289a036c369134603cc27d8573105d0156594836907060114015824f080100fe594800506d22cdc1c1803912de00945988cc5065620b473b873f15f23d847638aa50a6a033442880a70eea00fc0aa80750ec236b43ec87dd0fc2375c32388031a8e356c16c812f01ea1b445f6804f17863054777835b09e633641278055162618e451c886b090e0b04015818500da268c12d8383049e0c741928c17064e29d46ad8dad16523314195882d1d8e0bf403284b70a1212e479688390f0230d45db87891b2a18d472f82f110920b7c09f882b1cd23cfc61c8bb103d61932036cf8b0d6232d455e8299137a26ec2a685c31e7e09f461c8e6b17623acc384865505d6052a02acaf910a225bc1958ec7166a1fe43028781093e30e425b8ed30e123e2c0418cb4807f2cc457c873f004a001459b8b29070621440538775154a03342d8803912de1a643238b8d134622040228a4b125100ee4408a4b12b500e60128b3716622ca4002882d1cee1cfc57c8f61167a3d041af8651090a095409984f716763cb44bf840d19b20e0c1b486ff15ca2044428802b01260c445f5842b0eb23e2c0f2803900ea055c0c68dad0fba375c07a809d1ab60b640978d4703fa1b445f6806f009e2f0c4658c151dde3654759813f0ad6141c1de4039966e2cc41af8b3b15f22cf459484f7000a1cfc012838310a2029c3ba886d0266191c3dc402587b210c45948005105a2cdc598873f15f21b2c35b86c30d9a056c6a382d91ab61b4415d8bc90dfa179c01d8b351cbe1c041b4802512de00e43a7817700aa2be45988b2907b21b0c35b82d9057620b46ad8d470da22f2401d8b351cbe009400286cd0d9600e43a78eb31f163bbc2f384310dfa1c041958e771ec23b1c66c8dd717da2f0c56885070e1201b4002832b1d8e1b3457c8b29198a0f6436186b705b20aec4168d5b1a8e1b445e4803b166a397c01286cb00721d3c75985e708621bf43808b311bae2fb45e185070e1239dc5688cd91f16056c777896f166e1cfc7b08aa5019a28e46d6804f0ad63b4c77389bf07f201e410b8215007e03a40ca89a280f33cb44698839130618d446685c301fa1412036cf2f0c0e36b402788a11b2a04fa02acb8d0d2217a40998f3f00aa1b3457c86cb0e9e3acc35b86c302b63bbc4b782d9166e2cc4002832b105a39dc39f8ec7154a14d406689a3018e005402b8bc315a230e419881ad0e123b4c05f8ee71e5a2d5418a4055967620bc41380cb01e500fe230845b07be0f744b6403996521b2c35b86c30d9a056c01d8b3507b20b6415d882d1ab6351c3688bc91cbe00940028369166e0e0c59884f105fa16c403688f100aa1b34365806d11e200ec59a8b31166e00145948065167628e455284f10b620bf41ec86c30d6e0b6415d882d1ab6351c3688bc91cbe0094003815b12de1bfc1b483830e7e2be41c08b75042a1d7c01c8e770076397c4168b31166e0014594806516762a9466283d90d861adc16c82bb1ab6351c3688bc9166a009451c88d312de20e431a8dd719b222d47348e7f0bce2fb456886cd0d9601b44788eb30ad60cac76384310dfa1c045e185070e1214d479684f102b63bbc37f838315f23d8413f898b035a0aa426b82b91d16268c5638bd302261e5c6d68f3f00f100e61ac835b094e02c425b8509097200e4440892f08ea051a01cc9a3007e031411e80391586046c4ed875b036a054a02ac6910b0a04d4099812d00ae220426b8055111206b423a82570a120c5c1648bf303b600c410e403f82f600fc089823d186a086a03cc5c30d6501b65988b37000a2ca403283d90d861adc16c82bb105a356c6a386d1179200ec59a8e5f004a25bc59d8a3910722a94469838302b601b459486b70d8600ec59a8cc507b20b6415d882d1ab6351c3688bc91cbe00947778b31166e00140328f2d06563b1c2f384310dfa1c046eb8bed178639dc5688b3b154a2be439f804f1cd20b1c38486071b5a25bc4a58abd03da28e446988390c6a14d4003877309e20e0c7b0878b19b21f842e1854d176207ac5b38ed319263cfc5a38255137a281418b8bd10eda02541bd406d8b0a000c26b82230b522f42032c6ff04620ea43bc8110804b001459b838302b61b3436186b70d962cc473b8af9167a3d041af8651090a095409984f710da2b9459d897f110210342d883250f7228e4208819b004a305c10a8217084601fc5f98e8b01fe0aa42f0403b87b21b0c35b82d9057620b46ad8d470da22f242f3815b165200141958e77166e2cc439f8af91ec23b1c30283750326012c38280211d66141c384803b12de0e0c138817702062cec796853500ca3e2c0638eef139a181c3708c150ad63b4c77389bf1306) (ReplayFast.packedGroup 6 0x1a6c03c8b290fbe179439f81c7167a0184595807d000607cc59b407d8e86317c45d82ec80f32cec2d1873f154e2cec4af86f5157a200c001827b1656115c59d8b290bca280c04d87ef068e193c11e893909fe01ba030cb2900c101b60028b29167a1cfc3ef80030bca16443b98abb0d362cc41c0806d167201e4115800500062cf4594873f0bca1dcc3ef869b166201b455d8381038e16445958049166d01e659d895f154a033403e826d00f2090a03ecb3100062cac0358b3680f322342a34049967208ec0f98049171a01ac2e984fb09b62c0a036c73f00062ca42c885e50fbe16dc553893f0e761aac0368b0501822cac2298c3705ba2cdc0d181a7150e0e0c2bf8b29127e16dc3ef868f160a113c4488adb12322b32002caf91652179459e80051676257c59a873f0fbe1dcc55d869b100601b403c8a491106059c08e8ba080f32ce45988b3b154a1cfc0668b290bca1f7c3c58003015a2cac0358b3680db2ca42f28b3b154a257c39f893f107a0c3437a864f0d7e148a035c38319162e345df400580d6001459485e516562cc459e873f0fbe000c57c896f0c1e03940e3878b14221b2c0368af900061d3c0f98b3680db2ce459b815905060e0c6458b8d06fe0d6c2088bbf06ce095c27d841b0d0a1a7a002cdd719860f646a383e70ac62fb472f8b2b105a1cfc59480030a2e2aec6ad86d1009e063c2468e6909260b1c0028b35007617943ef826910062cf43b9875d0a263e2c0e3853111b205646d68b311e7e3bbc763860f088a1b2c429874f16723acc19580511da63b9c4df83f90e3233642e18b4d05d614141f08f491eb22d5c7aa8f45166e3ccc1c18c8b177e3cbc27d832280d72ca42f2823e80c31cfc29c405599d633a43f2863b01f20be201dcb290bca04dc135403987061bfc5634025966a0ff4595804b12ba08843aa8091117200ec2438c1d01a62a4c14d4021847a276c339401b8a8a212200bc96709510016763870d0e123b4c1958eb100a1000e00183291655000e39f8af900361f7c03a800315f2166400d400380062be4598801b007e001459b838307b210c4195882d1cee1cfc7b08ec70d961adc36186cd1a8e0b646ad8b8d004a161436882bb177e12042088b3d1e7e3e2c3a78bc90dfa13ec0598eb30bce0c8c26d8b3b1e5e3bbc1c48e5f0e02005c1578e8b018e1c14568850706621c2476986071dce26fc2f9850505d62f4c73f86e11cd1005e002800315f22cc400d803f166e1b0c5c684810d9a009459e86cb070616143a7873f177e02cc26d84fb06462cec1c48b3509ca13d42f2896f1dde3cbc54f8aa10822095c7c58f3f1ab61adc16c80210fbe39dc7b08ec7002e1a7c352813503221a44618806b05222c0431482f4802f121c5278a550a66037c23640038036001459b8b3115f2005c01c8b370036005c02b8af9166200fc26c81a7002a000c002802119860f64218832b105a39dc7b08ec70d961adc36186cd1a8e0b646ad8025033e1b4415d8b3d1e7e2f2437e896f0bce3bbc02a85e502c601b45988b37000a005c3618025167a008400d8af9007e069c02b819f0bca3d8466184d909ae1adc6a38d5b07b210c416c82bb0dfa20b43688bc90bce015400181631dde04d479f8015065639dc76384f100f2179459e896f0e7e2f442d580870c4e1e4c0dd84e31506095c030847a80f32cec79780491cbe1c043828cd9018e2b4461c87090c0e1c6472f8e7705b20f6415d8d5b1a8e1b445e485e7018e2b447638dd70dc236b473485c3176207ac5b388ec80db3e2c4838eb300da179432f8b3d12de04d426b86c30d6e000c3ef873f15f22a940668cb517962f4451c8ac9157a16ac043846d10ee189c31580f109c6266c12b86691022088c0ed825f0d161cc42c187b3103101b659d8f2f0092397c38087050a0e1c2430387190dd63d647a48983137e3b9c769833115a2031a01cc0e5007200941db404984e2012416a836504762d8c1514061812a204202aceef1e7e2cf400a832b105a39dc7638b351cc20d943808dd711661c145f68cd916763cb456888b50a6a30e43fc8dad0e12127c2e186071da60fb201fc5e505c900e644084871496288c31c866c8043006c57c859916622cdc002801b01ca2be439f87df00ea17943c58b8d004a2cf44b7836907061b2c366803915f21cfc00d87df166e2cc403a86b701ca00142f2878b171a009459e86cd0d9625bc2f48057007e2cdc0028af90e7e006c3ef8b3100ea1adc07285e50f162e340128b3d00420e0c1b481a700ae067c0968889008a135c4b78aa51472262c5e8806106b213cc119823d107a032461a80bf096e027a01fcb3b00ca241c06e40398b0a268c0798907094224b2010cb31166e001400d80e515f21cfc3ef80750bca1e2c5c68025167a25bc1b48b35021e00841388b3b02ee2a940668691134604b4624822d11c900961c1848504aa0b9a00dc005065620b473b8b3716621cfc57c8f611d8e2ca46628025010a00e44b786ff007e2cec797810f00ca190431c8f8b1ab6121c5278a551dde01e45bd815500ea1f643ee87e11bae03d41df8d47025e08640e88bed0a9a2f0c2d387090c0e01f402a806d024e065c66c88b5182a006c03f84fb1b2a15cc6d6813f1d66228200dce7715f21cfc5988b37000a2ca4012803912de00fc59d80791bae043c32080750fba)))) (q (q (ReplayFast.packedGroup 6 0x10844cd403984a613dc12a8651075e00e2024c22b15f2012459b800310c20012024c061167201240018b2b02b201ac4af8aa5005e1cfc0028513064626ac02a802f00d6000c2898323135610f40308b3900922cac0ac895f154a2cc439f8005140a046c4498177166d015659a83e3047a1ebc337805480c32be45958003000a01ac2ae804902b2257c552802f0e7e1bd44d586a900de046c02aca03010a255a024c003166200bc39f800500aa2be4024806080d708ac57c8b3b0092000c598802f00aa1cfc002806196722cac0ac86d706d21b1202ac39909ee093420e86808093000c5958455005e0e640248aa70006001459581590dae00bc1cc8b31026613dc39f85130ed21d0c45d82ed010a30ec59b825507060754532404982fe2cda017c22b15f22cdc0308aa50e7e2cc4066802f16722cf44af8055000a2cac025800308ae056403f817712521e2c55c806a805f2be459b8055000a00bc05a8c2e805f0154001827300c22a9439f8b31019a00bc5958159000a115c0258a5d167a15b41b683e307061d0c358829b12aa217c18388bb05a6142c03e804904261e2c5c68c4c80932cac0ac807b14ba1efc3d688ef116100be02a8005005e02d46178b36805f2be459b802f167a01844af873f154a000c0028b2b00aa05642b6867f0092046c109896a805f00bc59b406196762cdc017c055000600145958159167a2cc439f810303e62be4553874318be22ec17680b30b320214017405584562be459b800300da2ce400283830506029c02a86471ab5015679f8b3d00f214d40308f2d1dde01b459c832b1d8e3acc6eb8e5f1a8e244c218873f007e0aec37e83d1000600142b18bed091a141c38486071b5a0e0c14180a70ada3e2c1b48cd9154a2cc4066895f165605644168b35170a013c73480511da63b9c4df89590a0a0bac4f08a390c8e015403585c305ca3312030c00300da001439f8b3100c22cda036cb3700f22cd459e806d000a000c430856d0ed21d0c45d80830be228e408f4083967a000c00288610ed222ec2b6874300f22cd441e895f00da1afc7968dd71cbe351c48984310e7e00fc15d86fd07a2158c5f6848d154a1bd45648abd1dde2cac4168ec70ee601f42ca8d5b04ee15dc041873f00f22a9459e8003000a21843b488bb0ada1d0c03e8b31019a2cac0ac806b05da1dd2041ceb10a0e1c243038083009e33645c240839e7e2cf429a8f8b1cbe2cd473480511da63b9c4df89590a0a3b8c76780871d7501b659b8003000a1cfc03c8b3d154a257c37a8b35107a21843b488bb00da17c44ff86631472316c13e406d9bae397c6a3891308621cfc01f82bb0dfa0f4403c8b3d0ac62fb42468003000a2cc455288610ed201b47588507117615b43a18f8b08fe2cac0ac86d712be1bd45648abd1b5a14d4777882d166a3cfc763877300fa356c44089d90e12020c02780511da63b9c4df83f90e32024472f8dd700f22cf439f803f165620b4001800502b221843b488bb0ada1d0c03e8d5b0106013c73486d7166211fc44089d90ee62a940368eb112be1bd45648abd166a3b1c7718ecf010e3aea048c50507c23d241dc82ed00921c9473b85990fc21b94662854d16ce024467587e509620bec44d409199b2170a043c0491cee1f8473f86228107351c36840798006001439f8b31167601e459b80619672018403fc0b50a3d01f635a85dc80f32cf4553800316562cec22a800502b21b5c7978dd71cbe351c48984310e7e00fc15d86fd07a23bbc4168b351e7e2cc47638b371cee1a8c430856d07060a0c3b485110a163e2c3a188bb00da3ac44b78b0305da02cc2248dad0ac62af45648bed091a2b4403c8599038e021428380a313fe33143ec87e11876209438482470cba15342bf860703f212c41988221182e3b4c19b8ee713fa26fc1eb8cd91b2a1a1c4d485a510560fc41798d5b1ea611a41e089591cd22d341f7407980062cf40028b3710c211245988aa70e7e02cc3b488bb0ada1d0c176896f0a16144414183830d4611fc5958b3b08aa056436b8b350c8e012403c888104261dd4565857f048e07e41108067065e0cdc09a89fd07ad01e639f8773000600145988b3b154e2cdc59e88610ed201b475888bb0ada1d0c7c5850b0a220e0c23f8e771656056436b8f2f007e3bbc6a38913105a397c59a8f3f1bae3b1c323804912de2c0c17680b30ac6356c44082130fc22af4564877511522fb44ec857f0a9a0efc56886d10b4e0974198804f0e123b4c73486071dce39fc4df8bd31d763b3c771850512b23d4421a8433162201c4221406d965611540ac851f0b1a233c3e08117112602cc2d8406196722cac0ac86d706d217a441780f3104e322c3ff875e807f1bdc16c4005845600fc59c8b290bca1cfc3ef8005127e0184060856680c300fc59c8aa7165216dc39f873b03de2be4055400580062cac01f8b3916521794002873f0fbe2cd457c810b009100fe1158af91656000c0028b3109ee056459485e50e7e1f7c329803f00d62cda024c69911d21b3418f400595f22ca439f87df00c21794329869b070201b4030873f16521f7c00285e50ca61a6c34c822b1652000c2f28b3107021cfc3c88b3d1656012459b406d84562ce45988b3b154a1cfc0668b29000617943c88b2b00d62cda030c06d000a2ca459e873f0fbe16dc2f28773038e) (q (ReplayFast.packedGroup 6 0x2ce402a810f0652351c1f383d90576375c5678b03038e36540be88f917da02140098e5f091a141c5508205153e1f642a687710ece002479f83690bb63bbc7978d5b0da21b847348051001e056436b8846801f1cfc5678b0315422be42b488c112de14bc176800f0f6e3acc1028f8b0c7239dc5278e7f077e2f4c75d80110b8212fc2ef401396720da4138804b08c608ec4b982a3012a0a52004c003004a013457c873f12de331459b800516761edc59c8055021e0ca441685db16623bbc03186ff16722cec0ac845500120e643ab80970112236c19f834500e227f42de801280c733646a38af912de19046ad86d10dc21edc7598dd707b20f9c15d873f159e2c0c57c8569118225bc29782ed038e365447c8bed02fa126428387671b862a841028a9f0fb215340078f8b1e5e18e473b8a4f015e01b41df870b03a2181c6008dad17620bdc180405595f21cfc0488b2a809b2cc40028b3b06be2cda012c003004a1edc0028b3b16620d7c59b40499a8e0f9a014c7e1147a26ca009c3690c36004a012c005166e2cec59c8af9115e2cac0328b3080232ce464c882f05b50016001800500222be42cc860f0d9600a2008c003000a1edc0268b370dfe00441438003044a2cc40028b3906d221140248a35147228ec6528a0100e617e414d8b35045a1de402a80b1016a1f040ab8647078a04b452e8381171a018c01280890f1a038c10884e080ab012451c8b35166e173c59c40499cee000c03e8225009a2cc46eb8b370dfe00144ae88450126356c04380b119b2026459a8b3900220a1c6d6809b00aa0f644168d6317c20aec47c8bed1cc23acc6a386d1009e01447348193091a141c0878f2d0c0a02d429a8f611cfe2f4c75d8ed5179e1c3c1e78b67039e0fd44c1871d0e7e2a944a288c1117e3bbc17685050eea172c79980491e963cfc60f4055905a015204dc8450d6e210a024cb35009625340ab8048813301f400288450006004404c886910d624ac4ae8aa5128a00a446086630d9613140c18c428133000c112804d16622ce40328b36812b04641fe409394ae1b0c51540918fba1adc0e3408780222ce459b828706d20e0c1ac4011800a000c00887b680ab351c6ca813e8023001403e800312ba02540268b37000601f41128b3906d20014598895d009609c402a80b1108a1f2404380990a12143c1a68091012628d4039829b045a0b442798011025a24a434881650e7d026659b800300fa0894026800512ba2114138804b16721bfc1b481b313d20dfc1c380110e7e2a944a288c1117e0bb451281c7010a28d4039833d02aa24a204acb3514722be43698a250d9a00a2049c95d0da62894366802881231b240ab8a25045a01ca043c00300fa00144ae884514721b4c51286cd0051015659b85cf167100460088b3880531cfc0a4400d95f21662002c003001a2adc59e804d00fa089459b86ff090a024459a8a39166204cc04187790b8e0154014851501262bec0028808805301f40018225001a2cf459b848501222cd459885c700aa04cc2768af912ca22dc0498b130f8600a4176839b1099001636586cd080a2cf427686cd05da135c5038005010e2134046875880ab21ac56585550cc60152014c00301222cd40068225166e2cc46158029107a28e459e8485156e02640de87cf012a25fc2eb88b70f76054204cc7e9166d02560d781de81232cdc4228b310122024e001800d0b8e013437f822501061de459e813309da2adc05880b50f7a1f0464e81570c8e00e451f824707521e5c09282570236088404983c50d9a0bb42aa8405106a1ab4500853c81270e043c64091985e2cda043c2ed106a1b342aa8b3d0f861e1c6444055907a28e455b8b3d16de01542c940138026086a006c003044a2cdc5988083010e00343e040878006089459b8b31167230ac25b865081072cf41d887fc8023079c540801080f3118c374406d8fb21f844f5404d809a000c3db8b2b0d6e000c112806d0a2a210a036cb3716720da43f48b2b0fba02d45ac404d800608940268515166e2cf42428b2b14761adc2d787dd166213b4099806d12fe259c4b485d71936199c52c89ff012212d2036cb31000601f4112804d0a2a021c55b8b37167a121459586b7123a28ec33587dd18ea050c04a8864809b2cf459881330006089459b83b515f22cc40438ab7166e2cf4242807d16561adc48e8a3b0cd6000c1128c7502860254001807d044a2cac51d87dd0cd61adc0a78b37167a1214043808316622be402688b70125013659a836d01b601b455b891d009a1c4c03c8354812b24ac41a853d13360e6c0d54079967a121459587dd00060e3403c81d907361e8c155849081272adc33585930f9a21c419940879662000c1128b3d166e021c3de8650810f2ce4001807d044a020c28a8369166e2cac35b866b0fba219439e808707060d62048c3810f1a23f404c822100ae06da043cb2b04e2036c59a83530aa9020e59b8b2b0fba30ac05a8b5880ff245c349407d80062cdc2b6822480f72bd4401869a80f316d42e0877f03121872036c32101c100a648785b500520d3a035cb3d0eb21ff410d40619662275c04080590ef101265988b3506ea253411a87790101010602086828073121402b888103160e040b8402f80b2062a002c6cb080a1f0a001c22b00060014598802f00922cac01c8b3680ab) (ReplayFast.packedGroup 6 0x159c6d68d471dde39a4028848d0402170c2838b4d1d7600cc06484b880672cb40018b3d0096016401980830ef100ce1128b3b1e5e00ca02bc5e50f1500ce59e8f4109860242009cb3300261b0c5948b2f0fbe006c3a0871080272ccc597801b165200cc0098b310396072440a85e5038a01ba009cb2d166600cc0098b3500362cbc59c8b2916662cb4001803316621f7c3a085e50ace0e040208b3d0402080c0294013965e2ca4010800316722cd457c80130019014e57c8aa501821172020c1c903962cb4242804b00b201ac3bc875912de186c1bb8251167608f46298aa503c500ce5968b2916662cbc0018b31044a2cec57c801b0e820034307806306bd00860108b29166617945958b2f047d00865948b2f16661f7c00d87410066015c28985e50ace0e0447482830ffe200c5988b2d1702072c0e481f31676010459d8b2d02b20eac0af8133110e014c5528083136e0944532816f02da0082020caa5165e2cd459d8a39167a20e400d8b290fbe1d0409086a100fe022c2d5808f128e24ec020405796661d040018b2d0d8620c2019c03316522cbc59985e5014900ce0198b2916562cbc59985e5047d00ce59880cb00ae2cec59c8b2f00361d0459a8b29019e00cc285851116762cb45998af902b2115464587df073204cc00680b70a62135433c8a1b05da018c06a8053012e22fc06b81a51522019c43981b103ea0afc157841906160e5a019cb3300662cba067cb2d16660a0c59788630065032e5978b3300062cb459485e50149015e5948b2f1666015c59685e50149015e5978b33044a000a02ac82d071d006e5978b3300362ca400180e51659006e59b8b2f1666006c0728b2880372cc45968b2f00aa006c599822516762cd4594865f0e7e1f7c57c85e509aa1e2c02b80cf12de0b7459e80cb0405033e3ca8a9f06be15a4297820511ee23fc17686390fae293c10088670c39032e02d804a80af1cfc57c8b2b03fe1e6456582010289006e59b805516662cbc5948b350036039439d8b290b6e2a9c2f2873f165a2be400186dd0f29006e5948b33165e03945978b3300aa006c019cb2d00061cfc57c8b3d12de14bc59484d505da166200dc0cb165e2ccc59c8b290bca2cc439f8b3b165a04cc1cc847f05060e0c572801b00ae0b34019819b032e0e042a840cd94722df2065c0cb16662cbc0018b2d01ca2ca2065cb3300aa089459740c98406018a055c255005500761988051003a04ec5d3804e80ab2ccc02a8af880ff00ec657406f96521f7c59a8c41165607fc03f818080832cec51c8b3d10720c8410181690fee13fc037804110661fea01bcb3516522cac2b087df127e1cec01b80aa817717d436f405580aa2cda05bc7df0bd61b3410182010969020659c843f04462a9c579405596662cbc02a8b31166a02ec59480b70fbe1edc59e839b01ca1edc39f8b2d147e095c40e808081772cbc02a8b29166a24fc01a85b7167623ac59987df01762cd459d883d165224fc2db84a3029a10fa05dcb2f16522ccc3ef8003165a179455c40b78006039459640ab966a2cac2b081ff148202dc10f40818b8e0bb40e3406581761cec59487df127e16dc091803b059e058202acb2900aa2cbc0728b3280ab2cb459780ab165201545968b2f166a02040328b3a8157000c5994065966601942cc408196522cb40408b2f03e608fc59540818bca2cca02ac055166501fe56585ab095901565978b2900fe2ca4597805501ca2cb203fc003165a039202acb2f00aa2cbc59c8b29166a01940094055801a2ca2009c6b716561b2436686cb09661b0c594873f0fbe179426a82e505da2b2c0008b2909aa0b7459d84d30cbe004c02a807f070a018203fcb3d040e070c2a1823d153e1fcc5a5886708da1a744a780ab110a01fa032c6b716561b2436686cb09661b0c39f8a3912ca2a944a5845d09f62cc459e8485026622042f284d505ca0bb41d280810f1a20cc1cd824b00ca01ba04ec09d1e59031e366886b144903161958a0a81832be43a886cb0d3102fe3668062816f2cd443482e081630e6c1d140af890e27dc4e740ad873e27e2055c23d0116237418140a799860eec59440a380b6123a04fc01d02762e9a044cf3501110276261857c813720541c18358813301b4130409381260f9a04acf610b7d0246195870b14160f3c0484093900a2c82048c719137e01c457582611eb216fc036408987c23d2a043c9830e3901f676a8ee880f73b4c386407388621bf2005c00b0df901c67c5872280db3e2c1fd4061890a0182020c589008100e601c8b2c80cb13ec2b2406397b60662006c00d1665015603d8b32809b0244599403f807e2cca025c18b1659011600f85e8804b2a941b84015875a2cf2009c65b166500461378780801f04240864009815e2cda002ceef000a3cbc59d8003004a1cfc57c804d0f6e2b3c4b785690a5e2ce47598b0311820bb41b480090b3e005459b8e77008e0ca45958d470dfe069c02280850f6a05640aa80751bae01242cc86410fb21d9c3b885a7002610046ad812f1b2a1b4472f827f13962fb46cf82d71e7e39a4028800e8013009439f804d00062be42b488c112de14bc176800d0006009457c873f009a15a4460896f0a5e0bb45678b03038e1dbc004842f14b100260128003009a1edc7598af90e7e15a4460896f0a5e0bb459b80051676))) (q (q (ReplayFast.packedGroup 6 0x2d1438b856317da12345958eb10d7a33143688e7715a2007459b873f07fe2cd41468029006a258401e883f004a33646d6863914a2296c0e386a7167a3bbc19a898f157e27bc305852115b215343b28b3b1e5e20dc6ca80371b86130c30387150b8a0f941588043002d00c6436803103d2178a018cb3d166e09541c18ac506d22ce4146860b0d2a2cec42a8050802f29f40274001966e2ccc39f8005165a01540388031166e00040358b33000a2cb402b8b350d4e095459e400180d62ccc57c8005165a015c59a86c3002e2cec0398001168a1c5c31c84870e7e071c35e86a700aa000c0368b3080632ccc0358af9000a2cb402b8b350d4e2cf40188b330e7e00145968055166e0a1c1c1835880630f4c59d8b3109da01ac599873f15f200145968903048e015c59a86a7167a015459b807500d62ccc57c8005165a015c59a80730e7e240c12386c30d7a000c5a287170c72294452d8487038e1ffc1c985ef0b761a9c59e805507fe2cdc02c8b3d16662cdc3f1802700620954019405980ca01a413f82511396016203ac38304aa2b1404d4071895e1fa2036cb3d166e2ccc205813100d201943f18027006200ca034cb33042601a45d1877904262ccc0348ba3011a086a02cc40b167204d401a855b00ea0dac49b869480af2ccc001836d165e001439f8b2d00aa2cdc138838306b1015605a806d1665013e64880870112015c02c8f55009e0154038406b8006144c4308b36804705740114051967a2cdc12a83830e662ecc035404d965e00160028002805b00b401880ec801701341fc8c110e3e0144005807080f32ccc57c81f0801b003459e82550a3e11dc5c4891e800b0014599407596661b0c39f82dd07fe12ac4b0407392fe02c201bcbb5006e05e2038cc9f04c100f659980051ab2351c66c8b850b1e2cac5968dd7007901be59b806f193d00f66d6803c80df2ccc0028b2d166a1b0c5a280b5185d01b63618a6a80d72cf427b82e916e5019e5dc802f805e2db45da4061965a295c11380a30f39002e036805900160182010c607137e2cf47a084c30041006e6d6801b1662356459680bb078101964cb8c6e807b00f4280405f81862de200dcd59170a06fc3f2801a807b00f44098b9c80a72cf423b85d8809b3b1c195890c8087282c2fd807c807b33642cb805e80732b2c01d400b80162082009cb330e7e2aea005c09d1e5d001e225800a80072cbc5948b33000e2be400680030e7e02fc4b78acf00261edc59c8365044a2cec51b823b06121f7c06c8703061e0d62003cb33165217940038b2b047d001e59b80391666000c003800d00261edc25b80bc800f2ca45998af900061f7c006873f000e00f4366869880732cdc01c89f3002500f639f80528073000c599800d16721eda001cb3300062cb459480e4805f1ae40bc4025808610b4026402195d6021c0288059013100360068b29165e0394599400d965a00345978003166500365998b29165e1794598802515f200340178b36801b2ccc57c8b2f0e7e2ca43ef85e5165a08ac595807509aa0034176800105ca00940098b3d166213b459681330f1a07ec59b848504e200e43488b8d007a0ff41258c9b014207040d281a901f612dc1d9838706c2008202ec32b0085008659e8b31165a04cc276802100ba1fa2017c7df0392072c4e8802f00422caa031ca57015e2cf2030cf5b012901667ac809480af3ccc39740559ec22ef2028cf6100e1013e7b086ba809b140c03d40438a061c2a01ec0611659006e214801a80772574066403385862cda012cb2f165200cc59980250076327c59c88b70e52271a01dcb371666009464f803a804b0094595822a804b327c5948b330fbe1cfc0198025167222dc5b089090d3200cc5998c9f004a2ce445b89c900aa2d82012cc9f165200cc26a80250c1e0b72012cb2d009e2cf4009805100662ccc594804d0fbe1cfc2988365167608ec2318c9f0f2a0094239811511c2010c01e854e80a3327c5948b330fbe1cfc0198051167222dc4e48b6112121a6402ac97b16522ccc484873f00660bb448287d080a32ca459987df0e7e327c2f2869900262ca459987df0e7e327c5968075006613540278b3b04762cc402b8b3d08c61b2c36682dd0cf212cc5b08795155a009459b836504762cb4099869102d6328c03c404f96660894019404d809a2ca45998033167222dc26a8af90c1e2bba026c01313e62cda025c8bd0e89010612a8383051500ee5948013175602d42e7403396662be45948b330bca00cc5d58b2e806f027c2e1403396662cb40018b2e8027004c59b402f8702179412c401b965a356c02a40138036004c5978037166500865968b3d005e01aa00dcb330042004c597801b167a1eda00dc01b16522ccc597874100661b0c41840338066006c59881c903962ca459a8b3300422cbc3ef80130b6e24fc3a08b2d090a04cc01d85e50246159c1c080410c42020402c813d00ca01aa019c013004222dc5978b3516661cec59485b700361d045b089090db900865978b3300062cb4594801b0e821b0c418401396522cbc00d8b3300262be43a08aba80272cbc00d874116662be4009804d1655004e596882d1652006c3a08b33165e1f7c0098af91662015c66183d91ab6024c15d80731cbe375c1e88b350042000c7b08eb31672336405388d90bca01340e3804f01ee) (ReplayFast.packedGroup 5 0x2cf412a84f70706005c0028af9165a1b0c4be897b14b22cba00bc639090e018c015813111910006598800700ee0004597400796662cbc0018005165a002c0038b390ffe1cfc28f80b500f1001e4b78027000e2cac00e8016804f00143618b2c803b000c598873f00660e0c5538005165a1ffc005828315f229ac52b80290166071c51785bb003a22ec42f88f1091e113422282470ef6016c309860d00c21d8c140860315ae086a00bc0030e7e001459687ff07260e0c553800b000e2cac22a801705062be40138a570052071c51783ff0b7600745648abd1176217c478848f185e0d5c33d844d088a1dec02d857912821b544c48223115a20dc0544005800a2cba01bcb31167a13dc12a841e80430084001401f804a2cba000c001003d004e0008012803b000400e40358002012a019c00106c500c60008cb4805f0004483400f8002003a016c0010f2900a60008b60804f00045814021946a329414d401b8d12247c02f82ca8033000457c80090042006427d857312f625f4597800512062cb200ccb37004e25f44bd80191676008400d8af916620d7c4818b2c804f008400d8b3d15f200245978aa70f2a3202010c73f165d006600c8025165d006600c8b3d147200240008af912ca2a8c0638b0b004221a459b84bd04aa0e0c3ca8a7480432be41e9804d1659007e00488b715f2001439f89c70b8e2cb42dd82dc8037002c5968005165d00660058b2d000a2cba009caa30039002e59986a7004a2cba004c00916562cbc11540098002002457c8b3280132cc45978b33000a2cb43618b37001225f44bd8a588013002459c8b2f166601141128b3b003e006400183690e7e176c4234009801200dc5978b33000a2cb4361873f0bba1c5c31c8487166e004c0e38003010a00f459c83690d4e2cf43f1802d004e09540194009965e08ac599873f007e375c0148d95006e001459680311cee23e45f68013198a351c77786a71d662cc46d68c170faa2ad40048c150016336400d400b9e822ccc7598b39006a2ee4062805d004226fc112800a80433cbc59d8eb3167200bc010403d96661cfc0028b2d0d8602d45354037804a2cba010c05d018a008200dc003000a006a011c289004500be0178b36806b019c59b403191f205f42d040299b2a2cbc0028d59069500960378002803b1d4c45e8a96802f01bc597400784562cba000cb2f166e015c59a806b16662be400180050e7e2cb436183ff0d4e2cf40008369051a2ce401a8aa700522cc42768b45038e1c5c31c8961090e296c528803100ae397c6eb80051ab201ac1158b3315f2012400383d11a8e244c001800106d22ce45538b2d0d86)) (q (ReplayFast.packedGroup 4 0x2cb40058b3d00022cec4b2800716662be419c800d14860022006c003000a2cb40008b3b12ca2ccc57c83390d86002c59e8007166a0db416a802111c62c22004c3830155001e0008b3b1666259457c8007001a2cba003cb310022001c00b8001167625940028b2d16661b0c57c8b3d001228e447184f704aa0e0c19c83511902112400d40079662000459d8965000a2cb459986c315f2004459e80091472238c1c1833904aa0b2c0038aaf09ee0064215840d025626444364009804a2cba003c011167a09541c18b39000e0022008c003000a2cb400580131672007428f8861016a1f0422485590022005459a401d848e00540128b2e802b2ccc57c800116760014596803b007221a43a989028027007c0008b3b16662be40098005165a00e42658b2e801f2cc4599873f00022cec5518005165a00b401880350b76003c27d849d005e04d412384cb002a010459e401780062cc41c18b3d1712095427b8a691736014a006c73f154a00b2003cb31167a104427b800c80032ccc598800700ee001459686c315f2009c00084870c7225f44bd8a59165d00065988007167a13dc12a80770032005c2a2801d00020e0c01b806504420e740208285059602e418e4027804a2cba00ecb31015a2cf200bc0031662011c000800700ee2be40028b2d0d86) (ReplayFast.packedGroup 1 0x2cdc0008af916650006597800300022cec4b28009000e00145968647045602d4595851f0046003c59c4009800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004004000004000008000000000000000088400000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004004000004000008000000000000000088400000410000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004004000004000008000000000000000088400000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 82, 87, 91, 159, 182, 206, 218, 235, 243] 0x8080004004000004000008000000000000000088400000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
