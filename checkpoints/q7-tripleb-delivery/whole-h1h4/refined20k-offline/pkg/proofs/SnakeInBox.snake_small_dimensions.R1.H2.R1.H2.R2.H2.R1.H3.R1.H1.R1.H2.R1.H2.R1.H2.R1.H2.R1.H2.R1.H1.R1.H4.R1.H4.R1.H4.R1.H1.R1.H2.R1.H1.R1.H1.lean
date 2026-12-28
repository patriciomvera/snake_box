import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23646b8d5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x110619268))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2444788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdf5b724c)) (leaf 0x1141bd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x105145) (leaf 0xc2d7e23c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x5d03a)) (.fork (leaf 0x1b62744d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf8dea25a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xda1ac2682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb1d5c2b6)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe95cb252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x20220438841) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c244)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x131832)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d21a433829) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x17a2ec568ab)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16224446889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea394628a5)) (.fork (leaf 0x1021e43b869) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc9d8c240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x18620c21803)) (.fork (leaf 0x17a2844e81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xff5f725e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c6785f)) (.fork (leaf 0xde19c2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb9d6c236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf0dda256)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10ae0e264)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433865) (leaf 0x13583a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee35c5b897)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12781e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ea1d432835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc658523e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb5d64234)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2644b893) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xed5d3254)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d239c54869)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd55a3246)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e891) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1328b4)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c678c7)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16625449883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe6dc6250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x102a03) (leaf 0x13f84e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcdd94242)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4d897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10815f) (leaf 0x1025fd260)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61d439863) (leaf 0x13b846))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11d88a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x20238460881)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf4de2258)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2344580d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10d613424)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe05b924c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239471865)) (.fork (leaf 0xf21d42a835) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc4581300)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x73066)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfadee25c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1121dd)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11a804)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xeb5cf252)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c728c9)) (.fork (leaf 0x18622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x123816)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1422741081d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x105e04406)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61b43582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a22c448889) (leaf 0x1458da))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1288a0)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13466127c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcbd9031e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1005f93f0)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c436831) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbcd722e2)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023e478881)) (.fork (leaf 0x1422644b889) (leaf 0x14a864))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12c828)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2444688b) (leaf 0x142854))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xea1942a845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21a433849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da394568a5)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe2dbe37a)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc7d8830e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744d81d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12f82e)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb7d68236)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeedd63aa)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x124818)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x109e0c264)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xda1ac3284d) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe7dc8250)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce38c53867)) (.fork (leaf 0x2022043f841) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x122814)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13a2540e815)) (.fork (leaf 0x1be27c4d88f) (leaf 0x150870))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff260)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xc0d7a2f2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x87)) (.fork (leaf 0x17627c4e89b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12d8aa)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdd5b324a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10e615428)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 15 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdfdb824c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d432855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10c145) (leaf 0xc357f2fc)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x6a054)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12e82c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xda1942682d) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea5cd252)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd259d338)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105603262)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a432849) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe45c1380)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcad8e240)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1322240c809)) (.fork (leaf 0x13a2544681d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xffdf825e)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021c437831) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbbd702de)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023f478881)) (.fork (leaf 0x110197) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xba15426845)) (.fork (leaf 0x1c629c51883) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda19422825) (leaf 0x133836)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235464859)) (.fork (leaf 0xe21a433829) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x17a2ec4e89b)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144858))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3a472865)) (.fork (leaf 0x108175) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc758723e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4a81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfcdf225c)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb6d66234)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee5d5254)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd5da4346)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x153876))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10960b264)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b43582d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1a233c668cb)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16625c49883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe75c7250)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43d86d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xced96242)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x128649276))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbfd782ee)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x85)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xf5de4258)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2744888d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdcdb224a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x10de14426)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 26 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11f80e)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x79072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef3dc)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10a16d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4d62234)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2744a815) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a8a4)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c72869)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd45a1246)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x106e06262)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61ac3182b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba354668c5)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12e25449883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xe65c5250)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x121892)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbdd742e6)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023c470881)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf3de0258)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744688b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10ce12422)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1d21e434867) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c578a7)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224447889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe35bf37c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x120810)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf625e)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1de1bc35867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb8d6a236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12b8a6)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844f891) (leaf 0x154878))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10a60d264)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2644a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x129822)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043c861) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd0d9a244)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e27c4b81f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e00260)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x11e80c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x5602c)) (.fork (leaf 0x1762744d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf7de825a)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12689c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1348b8)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e2444788b) (leaf 0x144681286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12be50278))) (.fork (.fork (leaf 0x107145) (leaf 0xc357f23c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf95eb25a)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3746689d)) (.fork (leaf 0x1da1b43584d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe9dcc252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x20220430841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd1d9c336)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x151872))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1318b2)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432849) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2ec578ab)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe45c124e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43b859) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xca58d240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x108a0f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc78881)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf15db256)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21a433849) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x14227c4e89b)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x146685508))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12789e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ca38c52865)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x109147) (leaf 0xc6d8623e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfc5f13e0)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3384f) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb6565234)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeddd4254)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd5da4246)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4e821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x108e0a264)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21b43584d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c678c7)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13625c49883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe6dc638a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021f43d875) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xce595242)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2844f89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd3f8)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbf57723a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x5)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf55e3258)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23bc678af)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x10de14266)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21a433865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1da394718c5)) (.fork (leaf 0xfa1d432835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc4d82302)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x7506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x10616d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4561234)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12a824)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x123896)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x14227c1081f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106605262)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe5dc4250)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x121812)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021c434851) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e470881)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12c8a8)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2744688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xde19c27847)) (.fork (leaf 0x15a2a4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10ce12266)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21a433829) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3945a8a5)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16224447889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe35bf24e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc8589310)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfe5f525e)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb8569236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12b826)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x124898)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x109e0c416)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13a2644a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe7dc838e)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043e841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x122894)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1541a815)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1035ff3fc)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc157b2f4)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf75e725a)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19a2b44680d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b452825) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x134838)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d432835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc3d802fe)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x6b056)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x10f1dd)) (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeadce252)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd2d9e33a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04262)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61b435863) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615429813) (leaf 0x128820)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43a859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcb58f240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x15222414809)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xffdf83ee)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c436869) (leaf 0x125643274))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023f470881)) (.fork (leaf 0x13225c4a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf25dd256)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2444688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12581a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xda19426845)) (.fork (leaf 0x1c62cc51883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21c434867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe2dbe24e)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21dc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc758730c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a26c4681d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfcdf23e2)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee5d53a8)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a472869)) (.fork (leaf 0x15226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd65a5348)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10960b414)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728e3)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe75c738c)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021fc3b85f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcf597242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xba1540e815)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc05792f0)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7)) (.fork (leaf 0x13e2744d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12d82a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x10e615266)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 26 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c64859)) (.fork (leaf 0xd219c32829) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1be35c4f897)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe0dba372)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca38c628a5)) (.fork (leaf 0xea1942a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11f88e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfbdf025c)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21bc35867) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb5563234)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xecdd2254)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239c64869)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd4da2246)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xda19416825)) (.fork (leaf 0x14227c4e899) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x107607262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3946a8c5)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13625449883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x101153) (leaf 0xe65c5388)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcd593242)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x101dfc260)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11d80a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023c460881)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf45e1258)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613266)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d21a433849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1622bc568ab)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224446889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe3dc024e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da39462865)) (.fork (leaf 0x106a0b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x120890)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x1422744a81d) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfedf63ea)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb956b236)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf05d9256)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10a60d418)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1298a2)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043c841) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd159b244)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x103e003fe)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc32835) (leaf 0x13c848))) (.fork (.fork (leaf 0x102145) (leaf 0x11e88c)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x5b036)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf85e925a)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x114a27)) (.fork (leaf 0x11318d) (leaf 0x143856))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdedb624c)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b3))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 3 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36e41268dba83b706f40ed4109821225ea081c97b137a040a049c09304c625ea1dacce719f509266a882491aa50ec66ec83b084a309446f143b184a237821d7c865130d0da630b860306d10ea62e38a050b910e4e49d8392874f15dc29c43a58cde19cc4cc4397849a0e5a1cdcd890822362a1cbc4310812113c23643958f5628243d443938e9a1fd21c7c9830f1228d43c342519bba09446ef43898f621ecc4cc438792fa18f450f863a870b24d449c899886f31ff44c341db83b60812110cbfb04422ff21bac7a3146a1e821b9ca19130617c40f387670e4e1e22158c70b0db5024e049897f0ac2261a155c2b10556079219fc2bd067d07563fa81d50ff50db64bf893f0d710da611685ef0bd10d5e0a983fa869725fc0a382108693180c3304347930e1d2c3fa434590fe22040f343438f6a1ebc10243419276263219ac98306560cd419fc2b503c90cf630188810bd10ce63348a1d0cc50cde086810f03d50cd64c1832b073a079413482e286630c9c19181e486570e74194c07d01a90be617e830303d50bde6fe8e0c84d709ac62f42f584d63172179c26b18b50bc61358c5885df09ac62b425584aa2dd216dc25516e50b6612a8b7085af09545b742d584aa2db212dc25b16cd0b4e12d8b6485a3096c5b142cf84b62d82166c25b16bd097612e8b48856709745a342a984ba2d12153c25d16850a9612e8b408547002c59c42a1850a2b8a14fc28515c10a761428ade85370a1456e4299833e2b0213ec27d15610a5e13e8aae85030a04551429185022a8212fca930522097c542429585222a0213dc97304f5010e4b98042851f17fc33342838cda17d43214279820625ea135cc5300023152024c98305c6012417542638abe261a12ecb3d045a2cfa12dcb5b16ba0556304860b12fe05544c44259969627445a6425596d208ec5b540f596522c9c4e48afc81c72c440718b128017002c5918b11162609540058267050a2c8c07a8ad315c62bd40058285033e2c8c07a8b2516122c2c57e8af115c20a54568425595ce271c57440f596262c4456489bf1595002e14b80f5050a2b941338ad705062b1c13e8ab704b6096412e826304d609540058e0b1c12291a005c00b14a9095612a8a6284d709ac536426384c629ea12ec25d1515096612c8a9a84b709e455440f5850a099c0cf827d05022be457d8ae715d22b8c5698ad515922b2c5618ab1154603d412f825b15062a1453f8a73034629c207aca93151a2a3c07a828e852f0a14133819f161a2c3c57e829315ea2b8c56a829595822ae44dc8aba85272bf457389c515d10a461488a6f045229c2148c25b14e50a3e2da897a850b2b641188ada84cf067c1418ac4833f0a14147826704be096c54a8a97151e2a0c5428a7f14e6067c538428f85022a92142c27d15650a0e141828104f22a9a141c27d15690a0654e8003153d09f6555822b155909e612c82671531096612e825915110976131825d14f1098e135826314d509ae13582791c12381c52242798016294a135c25514c1099e12c825f150d096612e825914ed0976131825d14d1098e13182671c0e3814521426780162942131c25514bd097e12c825b14e9096612e825914cd097612e825f1c0a380c520425f8016293a12ec25514b9096e12c8a6504b609747008dff147909760058a4a84b7095452c425984b2096c7018e01147d096e0058a4c84b3296c12ac97714ad002e4b98a48801300244ff800a84a700244fe800a84a300244fd800a849b00244fc800a849300244fb800a800f00244f1800a800b00144d48006847700144d38006846300144d28006800700144d18006800300044d08002845b00044cf8002845700044ce8002845300044cd8002840b25e44ba899483d725dc4b9899283cf25d44bc899083cb25cc4bb898e83c3254c00541df9296002a0eec8690015076e3b1800683ab1d5400341d38c1a001a0e8c573000d06f62b58006837315a400341b58a66000a0d8c52f0005069e2948006834b148400341a389be000a0cfc4dd0005062e00384db0009061600384d90009060e00384d70009060600384d50009059e00384d30009059600384d10009058e00184cf0001058600184cd0001057e00184cb0001057600184c90001056e00184c70001056600184c50001055e00484c10015053e00484bf0015052600484bb0015050600484b9001504fe2598008827b129c004412988ce0022085c465001103ee1dd800881f30ee400440f3854e0012077c2a30009039e150800481a30a7c00240cf853a0012064c29b0009031614c800481830a5400240bf84be000205ec25d0001029612d80008147096400040a184aa002204fc167000902760b1800481370584002409982be001204bc15d000902560ad800481170564002407582ae0012039c129000101c6052800480db028c002406b81420012034c09f0009019e04e800480cb026c002406381320012030c0970009017e04a800480bb01b4002404d80d60012025c069000901260338004805f0194002402b80c60012014c0610009009e0158000804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x321a16bc3af19290b4616882d7094231da16bc4a919090b461d78c9284d709ac16883ff18850b462598c50859f0bd416783ff18810b3e2598c4e854f0bcc15383ff187d0a9e2598c4c85370bc414d83ff18790a6e2598c4a852f0a5c16c80af16a60b4214bc17516fd0a5614a82d7059e0a9c5a8429582ea2df2148c29b093e128c14b8291052a12d21e9c3d310f22622295cdaf050a36c2249c87d0be6095a230c861130d0246115809108c104ae1168177029a04aa149c9810e160a4a213c97d0ce2124a03bc22b0152024403b41f7842e04d40fb846a876f08b41db4357845611820a3c97f028e109a19ec93b131224fc4a0835712fd0a0e141897c83372634493887b12190666116833c820f25f40cc89cd0335040e081810683ab07544c3436991020da2294c6db1301029e11880a687f70fec4c445278c8a25f21a7c34f1309149600087208a4722f44c445219182262228fc8bf1311147645d89888a371b744c045198db2260228bc7fd130d098600082608a1b000c2954505845a04aa1a6c34d13090d461a8898486ab0d544c2435386a62612281c22b00ed0b8e171898288db08a401642e185c2260a1fec3fd1311101620289888807100c4c44401880226220b4c23b02d10936126846c8a0306644be406f800601ba0cac19512f913fe0cd897c833b06744be442f885e262a12bc22d0bd1082e105897e841b08344bf4209841225fa003c00704ad083e107897e85d70bac4c142e985d2260a172c2e5130513f6320897c89f718ec4be44f18c8625f2275c63d12f913a63c4898284a7094c4ae44e78fea261a272c90f1319138e489898c801300244b044e19216263226fc6df1301137648a898c89b724444c644d9921a2632080c10112f503fe07f897a89af171c4bd44d5845614e2269c5cb12f5130e2e0897a88331b844c044138b8a25ea154c6d713010a762098419132d0a064be867311c61902020c8e908f622a201fc041007e260c27d897c815f0aa40578b3116662ca459380f5022a2c4458b8b0105022b9c05a8ae8815f0a7458884d3098602bc1408b0315d60a6c24f84a3052e0a4425a829514fa26bc53f44d3853a2c442618afd16020a04057cae7015e2ba2268cd1507e6345a267c9810db2288c36e4197832e25f2266c2c1058e0792265cbab0cea2eb219cc3cb03c90416082897a851f19b414741d38672074c3388204899301340f544c7931627c421744b5896a2a4214ec29d1635129e2538dd2898b129c6e844c3853a2c72251c4a31579127e24f8acc80bb260c01d805d05c913063c58982897f07d44e981f8860b33141828cc6893708ac193849a897b2fec3628bfc8977260c17180cf05c912e6198838d070512de34181c7040a117600281ea87ff30e412c8c36862330246058bfb17fa2fbc4f08be685cf33143db8cc685470b9c4c1429f81aa270406942998e161b5a149c58d0dad0a1647d845d1311099e4c182eb135a0b9a12ec0dd135a036212dc97f0aba0db212cc70f130109562ae85c0833f0d844c2413b87fe2622071c22909c9038609d85fb12f902ee6628311198d002e12c84b704aa096c13e8b5904ba0a7c14c800b033e099c1428b39164e2cec573829301c22b9c59380bb157103865608ad501c62ba45738b29164e2b2456580e10b6225ea071cae315a22b8457b8b0901c62c7a14cc29915e20a8c07a8b04853f0a8c07a829f16122c840058b3a896f05d45c14259972e2e5425b8b8504b22e1a25bc27d16aa0b4c16d82b382ea2e0213ec2b3096e0a74590827d053e2c2a25bcb37053a2c6c5888b13166a2ca44e58b26853b09f45838b0505260a0612f8aec84fb097c14c8af284bf0a7425b84b904fa0a0425a825e8973128c55f44b7893e2b3a25aca8d0a2a2a3a259cc45000e311a254cc7f000a32021d7cc8d075e323415d8c8e875f260c3b68c8e875b0ebc4bd8d45075a351a1d7cd45075e351a223c4471b4e23ac6d244479306111c6d288ed1b4d111e4be8da5088e369a253cdcf08f63732252cded04a637ba150cdf5001237da14fc29915ee0a8424f826715a50a6614f84a509460a62252c49f15a1128e55c8089157505d65bb817516ee26043108b7882eb25f45bc8175131512864c38c710e9e31ca103c20712fd127e56480931595126e03f8076892b081411881ea892713cc322431f863e1edc4c141d19b12105c6c541bd92f606f40e885c2839307244cb41d38cc2074c331449186420c5c0f54211842225fa241c63f12f911f6310898088f724a4241898c837325ec2e281b908f31744102443d839607340f24433886610f44cb41f7937607da235c217026a07e2234c0d901be1bc4233c03d12f9119619b81eb0072037a231c489043607d2230c1cd00ed115610b81cb025a07e2229c0ad12f5112e206840f03d510de21a843f132d10c63e287cb040906e64bd85c503721702214c2f905c9109e10b820e882308640f5440b810e0352204cd89119a362a1fcc1f3136a07da113cbfb044e2ff21fbc76f03cd0fc64c086f107e10fd64c48459085d0fce409880f04090fc64c086190af21c2c36d43eb891e0d3a1f4c7f9130d0f862ce85cc87b32ec45e3421d97f608745fe43d590b220821e2ca070b950ef64c3893b0e961ffc50787f8820f041c4bd43bb8e9a23e41ba43b98c3a0ede2f885e884c7)) (q (ReplayFast.packedGroup 6 0x174c593467781c217e40fc466f9b22364c2048d7b1afd19ae14885fb02ea132c1ec466984720352333c2ff0602265a331c8511041198606b89b501b519564c5844102de10ba328c081043207e2322c03d073a102a321c3051972326c652464184a213141d8863a8c731d9c3b581e685b723342108988801717ec16d8641173218fc31c800a8c830a5c005463f83662e1231ec98b1aba0f4c6af45fb969603845a6452b8a56262a2f2c5e50bf6260a31dcdeb054118e613e80ae8c6f132c5c3463588b20fea319c97d006210ec09c81968c63237c46e820483632ca408a8b26834706c40d181e68a13015c1ccc03108d9049e1cc812701b106e64bd82050a1206e2317c74d118518b64be88e90bf20e1a315c26d0c530a341304621806a11b2185c0f306ce07aa141c30b03d502364be866d0bea0a0c501852680f3023403c42958cda081212fc987127e157427340f584be03d414a42f7807e13e406a429185ee00fc148461d994a32e230dcbab0d162eb230acd8911be362a015c0d9005603520d9cbab03662eb2309c989027627ac20146119ada35fa307cbd117b11836087897a8c172fec3648bfc8c13023c05346078f4a28c43d34605975619ec5d645fb98c21cd463145f3927612744c445ef9a720e8469d45e78d7a179a2f5c51312f517a65948b27023a048c0f5425784ae079a2f3c6c31331140e6868d2080f301e428145e598c209dc63145e380b216a22f0c343040a1d043d541a589d6069427845dd833e07aa2edc6c10409175e5ec8bee8983144c1dd41a789ee13040d3848289a7134c50784128bab25ec2e7855309ad17462ac84d48b871bc42e145cb8f821efc4cc45c9816202cc0f2427784ee26122e3c983088200f4171420d8416275410645c58dd2170e30c86e28b830a1422c87a08b7f049c09289968b77189c15444ed8552288428d40e389da038a2dcc6250c46079a2dbc17103c916d630f861d03cd16ce27780e28b6300c4205416b826205ac28245ad8e4e14922d5c02f0096036a238c3d3079a06be49384d8820f11c42d5403b92fa06bc01d8106890312042d5c47b09b10f2615b80b30b390ce61e48338881708e420545a9806202cc0b6846c86571bbc37580b10655090e121851a835706ac0d781ea8b4b021c1a745a3930609d422282e286af01ec1ab459f92fa08e409881968b3b00cc0bc846c8b2b161426a43a187422612164c2c9059607922c5c87b10fa079a2c0c87b0e8e14921cfc581073e26122c0c835130515de4c086190dd2137a06ec0dd136e035a2a0c11d0a7b020c06c453b9ad635f2179cd611a7a0bca29ccd191a5514de6778d0a8a6b33bc68245339996337a298c29b196914be6508cb48943328465d43ff87fe1282296cc01182d12de6008c1c896b0b345f544b397aa2faa258cbd517e10aae1558bc6805b00b45d144a997162e8a253c02d173912965c58b9c892b125429e8d1a892b0ebc29d8d06875f0ebc29c8cf0875f0bbc29b8ce085df0b442598ccc85a30a6c2548cb685370ebc14d82d105de31a21d7c3af19450a6e223829b0a6a30ba223c3210a663062190c2d50a62300a16ac2cd0a5e2fb2166c2cd0a5a2f5a166c2ab096a2f22155c17505aa2eca0bac02d059a2e7a016c2a502ea2e32006c00f001a08a402b82ab00590c5e19087bb0f860c5c24a43b98cf6070c25b43b39302189438585890dad0e9e2a0822b0ab20e9a169c22d10fa0ee2023c3b3008d09fe258827e808b12c4022425f84be0b4a14ac25f162e0a542528b2e854b097c15284471631098e13184a68a7f14fc25345759b0e365a2b9cd851b2d15c66c38d948adf36146ca456d9ace35da2b5cd671ae915a669a83ac8acf344c69345659a22349a2b1cd111a4915866738cfc8abf330466b45579986335a2aaccc319b1153e1788cac84d7308c135454d984a09aa2a5cbf9181915265fb8c0c8a8f2fe46074545979e2f82005c00b177d0b6e0058bbc85a72c5c152425f85a6097c57742d395d62c0a150cde505410ace6f28de8815f02bc5d34297815e2e92005c0af00162ea213ec297171d02be2a282b305b60b4c057827d16ad151614b8b928a870a5c5c842a19bce0a82128cddb04a1129e6e484a6898b371426242639b46098a29fcda104c5128e6cf84a2893f367425143ad9a86127a17acd4105e9092669f8249075a352a124c2491aad14f6681853b99da14e666e8537999212ce65984a9875e327a178cc6f05e10b6663682d885af31ac16b44a198ce0b421d7c2ef075e12a463284a118e912a62548c82875f0ebc648426b986a09aa167cc33059d0a9e61882a687ff30b414d42ef8a6a0bbc2598c2b07fe30ea259c4b3189114d660a853397fe14c65f4852f97a614b65e284b5975e0b565cd82cd82ea2e22152cb2d052905d6252817505aa0b345a78b2b054905d60ba8b7a894b2c54223caeb15fd0a4653f829085ef29f414842a185ee0a842528df285430a846fd42f785ee111c2528df0888f0a846fc426384c636dc2238dac84c7098c6e044a3894636d42238daa8947098c6df449f893e0eb46a7449f8492356a17ac2f5075a353217ac2491ab10bce17983ad1a910bce1248d5485e30bc417984a118f90bce2548c8a85e30ebc64c42d985b20bc42508c7a85e312a464442d9875e325a16bc2d705b2128463c42d98952) (ReplayFast.packedGroup 6 0x1dee37386f313311de600282048ddf1bdc37747778102037a3b8c9890c6a116404ac09508091d8e2ac84c28c13020430446358c6a262230bc15b02be185c2f886010ec50ede43e83b6843726240a986fe842b086c10a89968edf023c031476d92fe085c0a5820e886333142188cc68d4330a411f8c26815f1a840578765174102be0578bb88ecb2eac5d689dd1731038e2bf80e28ec7162c12b45df88f60d422ecc5d90bbe08123b0c47b08de138a34ec1cb07a21a723afc08704721d760f880c593be07ba060c0c1018a0d4a3adc0f301ce0d4a194c1e50b920ca2144c28904c114260b98508853f0e7401e829e80cf16142c481e680bf019c399805f014d1d3e6868d811a421d24387473d970e12a44be8bb5176e06cc5cc84a48d4b25f433685f709e115b63a78986845f2fec1178bfc8a9726141a989bb06a9151e2a5854717f62ff45f98be713c22f922b5c0b50a310eb61d6856c85af0eb42b542a7854e0b5a14bc29717711a860578bba8adb1a842b646a38d4235ca178c2491a3234ba16cc2d90bca0bc4657468d85b232aa315c2d91951092612486a285eb34cc17a449d930e251c24e897e8c53058435242bf857e0c8c31545a5930a123c2d245cf8932173a20cc9810e1610622f9c93f12fe24ec2f9868c8a1302ac284459d857a1672160c2c10c511a9e02a873c883b1eec24887c30d4d07466c48d8b03a21072276c4ed130109ee13b827a8953150c254410592f6023c0824759845a079226ec93b09b91d5e49f84da8eab0f3c1e881e48ea71d344c447518b061c1c2e14629879e18a23a4cd3105e91d1624e84dc8e8700cc06d473f89f200fc17145698ad215aa39ec0ab02da0e6239dc40913111ce618d831f132d1cbe0ba82ab07b206cc5cc41098e5e2612031c97b020a26cc084405f80be018c0fa425d8102097239bcd1d0e6b1a8c6968248841b08344bf473380d201c40fa406780ce01ac0fa42958ce20a52398c45b1311182600e801b002a1044304472f9a2a0d9c68b466f803a006c2f4447988f2173231dcd691ada360c2ba852b04a218ec1d884c50cde127a18fccc5063e331a18dccc7198a0c6c396c2e7130514e666289f3198d0bce29c82f28e57260430c87298e0e137a392c98b08821c921fbc77107ed1c96313842e8e4725ec42c84c28e4326041548a1509bd1c7e4c4840f0296184a15dc2bb0eda260a38ec0ef03d50c2e68a830b1a2d1c6e4bf8be5097a16ce5f78c0483f7123c04381fa844f2bf42d94221844e08844cb4609866e1822208c21708211c661fd80c9080516c61c680b30b61156e4bf855b06d91c5e01982e2853b0444089829d066d0c46605831117ca2fba1d4c3a912f51c4e13482ec883b10744cb471182620682158c2b113011a665fd869917f90a8e4c182a313ca0b92054c0a90156079202ec4bb00ba07aa387c6a11ae11c164be8171032d1bb637688e504a51c0604389848dff262422d83fa8df7262422d84028def107c46689888deb16442c781e6820303fc4e081008a4326042c885208dc70384453427784ee1cd44c1427980b609e2290c15d02b21b8c4c0451f9312148450e851e80a30144081419792fa11040cb46ef8c62000c0f546e38dd216d428c4197807a065a214c03913060abc21446e18c3225f236fc0390cc11b763a585248b27160c2c9860d0da916b643d85ac841f25fc10789bd04151b6e09886d9847207c236bc983073a171a2d6c76f0b591b5601c839d01b51b4e1ce86ac8da311f421746cf93021ba426746cb847e07c2364c03f070d1b1e37a86f10072034a361c98104b213b2360c03903d51ae635c89808d7b16e415446bb90e624ec48b460d8b1a183235cc7070aed1ade04283508d6b32c46678cd105ce327429745878b0e17422e7c98d0d36136a0e3c0d500ce035a0e1cbab175a070c0e381ea88f3173c23c46ad930609d421c82e28d57065c04b8500813307c404c81f48c3f260c13782ea8827144c20941458222044c4cb412d825a051428245c58e1617122d9c0f5054a06c4588450f8b12187c28785b28d53040c1b586608563163415846a784760812352c58b0b5918f647987b30c0d17be4c08583099d10662bc84188ad317bc2b442f38c7a17bc17942498bde09222a1c5fb0a850ffe2f283fe853717ec2f28291053632ea16bc5e505ad0c862fd82910642307216cc5e505b1153e2f2854e852f17ec14b427d8bf609f2016c2910bf600b2057c5fb015d0ebe14885e50bf60ebc68242d18bf6179414882d08a630a442fd85e50a6112d62fd829109690b562fd829105a90bbe14885fb0bca0bbc66f44a7852217ec25344478bf60a442234545852217ec1908c16855717ec14882aa82eb17ec1488174854b17ec14882a481eb17ec14880f4859b17ec14882cd17e114fe00585448a5714ac29f42638a56098a251c52b0945127e295849e8adb18f42b6456b8c7a15aa17ac5ef05e90eb62f78d3707591a8e31e8d628d4318f46b2469f8afa15fc0f3469d82a2141214cc29913011a6e2f989868d1b26240a9820e89e70874604442792fa109c27986710d191a6636686cb04091a5e06d89ab01b11a564bd80ad02091a4e06881ea8d1f25f4293868d9432120a18bccc5062e331a345c39100660352119cbfb04662ff2340c985010e123c1a6467d931a24fc27046799652))) (q (q (ReplayFast.packedGroup 6 0x65a218ccb105ce1e9205dc0bb046210c2391c69f092117ae2f58722854310ec09c848f07dd094612882a08fc71f8c4c047f982120bca260c85f09811f7e22087de8fbb12dc3ee82a68fef1c2c31185b900ce1d8a3efc03d0fbd144628880e287ab16341ea47f59a3a0bd23f6c68d1979181e68f82f48bc30d0c2f0850b0c0d095e2dc82568fd7169c2f7478982e21e223f4c6ab03d5171e4c182b70b8d17562ea86b28fcf260437585ee8bb32ca42ec8b268fc703d41138b1315fa106637584188fc303d425247db997a1f4e66986be88f333fc29a400597562eb430281c316260ee4002851310be154c2bc870b08f11f263f18cf28f5b00f41c880d48f532ca42df8b268e3b191464d471b97a22f6425887d2838b2eac0e28bac86332f4416a87910f3e1412189c21506320c4a30bc151041d15d63e48baa8a3b362428e8d8a8ac31a8c31d8d81073636442ba87ac8a9b058c30b42d98a9a0b62135c26b05b1153e2a6854e856709ac2a7425184a20aca26bc4d70ac11c5e26b8cf88d7f135c67b4297852e1afa057c0af0d7d0b3e61082ce8bb72edc2ed46798f522602234c23f08d117de2fb897c8c531c5c4c143c38e3a2632083c15d0c5102ae1e98106801b02ac00642bf87860afa287c76b0a1d14b633c871a888b01c422243ff8a5a0ffa1c4c6e5071115164bd81450d2901464bd810f00a101de03d8076850f2ca459387db0bd109861438260857308fc28c416d857205b2048c07f012114162a283fe82db05b42824715980a12da08bc11712f519e63f0867886270c4c208432199fe3422153c321054d002638a80088fcb0f64258452d896a087429643a98ab20ea227fc19d135613fa39ec73d0bb51e8666887a08fc732943eb47e18fba30123efc39105d904fe09f813d132d1f165948b270f8a17a23eec4bd17cd1bbe37783fe8fb700142ec45238a4625fa3ecc6a31b011bbe3de852c898b331466386ef09891ad63d085390d691f5e65c87c68fab02d415447d38e36087460247d1816a0aa23e7cc1f059d1f366c486f71b151f2e5da85da8f930ee45d647c7999e1e823e2c23b0bb10c4e18982148f8712941ec47c193be08220f9c1f3139a07d23dfc3d917b51ef61ec84b2852314bc14885328f77329c65c47b99a121e7666787a119e519ee5d58bad038608c433d471b97b62f9438d8bef0f391ede68487368f67306c15347af87b22f6c5f747ad893e1902245c48b132d111e22383fe8c6336243188d8a8bef19b42fb84fc8b3b0154055859c801b00cc00647ab806611b23d4c06705311e9e1828c9a8e731ce43d2c52f0a650406080897a8b970cdc081422597f608945fe4507811e07aa147ccc50b96331a0e9c28f040a141c0e945f592fa19b42fa85268f472e6425383d90c6e1a82004c863001119ee33d868304091e26098869c837325ec38581b88e5f08c41024169829605a2298c5310a651b162b68260898b1eec10243b1898a0ec2350cbc30f121cba124ccdb17861e24124463b8d8a18ea335cbc30f1219aa299ccdb0a650a6e5e187890d420a6a190c78917860c822b0ccdb0ac10ed666d83b4805b1e2401643af99b61e245e186a1075d0b463c48bc305a114c63c48bc30a6112d63c48bc309690b563c48bc305a9129e3c484a6888f1e245e184468a8b1e245e1854485571e245e182aa82eb1e240ba40f58f1203d21eccbc307b10b365e18789059914fe5e1853e80172f0c0058bcf17c50946362825087631b141d847a199b6338a35fcbc31799176e5e18bca89af336c67243c5878a135a27ac4f50a19175635f85da8a0b00d405c4117848e045c0824143828614120dcc97b0af2217c2ea81b88b8f260c1c885c685df2f0c66d878905a214cc3ca82ee8c831b1413186408f3f08745f246318dee08c4318479d980e2f44259479b810e261225bc4b7054d039e073834c8f33263449384d88f0704cc3c1471d89b628e4270444581e6027c0f543e780da013438e43e387c60f9c1a742e193061114170479782721e0a3cac53919611b164c386c5131237544a28dd68d8b375424e8dd686232fd418842258d8a08944bf44f392fe2f9c5f984f28f271c2c26f478d8e1e36023bac7730eea079a38bc39d0e2d16de1ce878c83ef05cc2db408583ee02123c8c52d07fd1e3e13a82ea8f1b00e41764085882207ac04281f884472fec1118bfc870727c41c1478b875602b41c145258f1225ec58981b102e90a9629281e6825704cc095421188220842113c789054a089a3c4cae7016a2ba233ccbdb17de148a300c62b197917ee09b81f2854b0a9407a86791625179637a84ce81bb043c06e4495809a0372248c9810dd6133a20eccc50922331a1aac2a7180a306a148ccc5083a331a034c34f00d20d52124c6a1049217ec2f28291092a34ba153c6a1054d0ffe35083fe859f1a84167454d8d421532135c6a104d50b4635082d08a631a8429842ef8d420bba2bdc57b1066208205cc0b900aa11b206ec03701b9124e30084928f0f260431182928f0b262c1df843b085d080610081fd097d183e6048311097a183a3c1c48f03e11e0623d892703e11bde37b82db03d50f4e1e9898a8d232eac3488bac8ddf33143e18cc68a470874602451d85b61bba221c44311d6260a141c9890a3a28dc29140bb998a331c05d82828eff149c3beca0309e1) (ReplayFast.packedGroup 6 0x127427048e7803a1e7a472c97b10be0952310c173057a1882471c0e102720e1a46fc98d10e61e6246dc50912f512f64be84f90c59082625e869912fe000c11181ea80c3018403582088e5f186c39781c2854b079c3a382a490b3134400185dc8af721643b4857a91ab23544c648d98b161e6246bc3450e3523562c5892709b1234e1c6879e8d4f0b2c35347c1812a07aa38fc57f0afa162a15dc2bb0ed2260c220803d09750f064c4849907821c7a106c0610419081e3e0820691a324ec27048cf8e6a11e623c8d1e90f30cc43c9486792fa16d427543498a2623e41a44845847e14a23eec24b00b606a234dc4990d351e7e19b884503d51a864c182b70f3d0fee11383fa8cd719ac350897c893b12744c48945130d182e4be80350d55060e0c28183036217644bd447d843a182c4bf439381260e4c4c34297852e2eac057827d170e2e144ed8bac82fb25f423e817c8893260c47584488d371a6c4c642cd8fba0a9a077c0ef13050aae15582cc906f2064433482f855621e20d3c1a712f9205e41b89808dbb058436e47f78fee25ea391c7231301114e42884528cab19544c5480b902e26022e1c5790b852026404898084ab09544bd4625905e2602288c6250a21106620c89808fbf0adc3ef45e3922a26320ccc623033116f612c85bc82570f2c09542c5858a178a284c80b130101de0e68076858f0b1c28445dd8bba3452384c7090e79137626e898c919b263449d890a919312bc4c548c7803200540e148c5803e006c0e148c192fe10f410848bf8112161a45ec03f01a922ee11f86eb00551b6e23d89270f361b6a459c2f51a3e33ac29a48b18de2223a129c8e7123e094a454c8a91309215e43984dc8f4708ec26843fb8f460fea34dc69b0b9e28e4270481581c204c41c346fd902a2632129c6fd04a51e4e4c28087069e0d4404c80d100bd17f63c989808bdb00ac42b42578bfa17b412b440593021c8a200c989080a275c20048af85861e2a038c07100ca0822229c46110be114c1c1479784b2137a39fc139091e03143cb42a1877e07ac22582730541177668b81090bb9138e49384e28c3f25f4378873f09d503be4c2826f0c3e03bc2a548ab930a09d42d2464b8be20b4c32584f0915309a41a7407d930a0e3403e86b70d2e0d440368692914f043429e489f8eb6030420046b7930a0e3403e834e851309941444489930a12241b186b6913709a4160489588820a8a3c5c38d0f1519f633e898c9127130c08a85cc8cef172434581e4808319dc2478040912325f43788619084d223e4be86190d490846108897e9117263433ec757147219f2444c58b1319139649384e48f1f260c21c878e893f343c2b385690ade14ac12883b1093e36446c0870f0e92221e1908d22910b26042bc849090231f2c265873c8f87189c4c043fb973225f45c284cb0f85025604a83fa901b20344088998910725fc20881eb07f201d41074879859a1eca1c9c851072521de68f87348ea700fc06d45f392fe092c2f9431d84de0bb218ac45b0ea50c4e10b821906260c5418e81ea90eb260443a8292860f0c1c10a421382a6092c109484581061a5a266c4cd108921d6313842e90e31ae44bf486f924e1aea436c8eb085d21ae4c085b9052519a62c180b50cd1195622d8654853f08fc37486eb053e25f2434c39d038d183e5ec84f317ea183a296c23f0a3113fe4be843b027206ac0b784fe82d307ac2088168859b089c2a18ba10f962f6c166852d054d19066c8849f0c8102364be861901191f7616a87dc8a0b2f9c28244ff89fe25f2433c1e5059202e241fc97b162606c4253477d8b0a13b2218cc9b08611dee4be83a50c3220fc3bd877c907f25f430c83a5107d2196187824c8387070c265897c8b7b024c2de80fe8f3f260c1c586ac8e37263449d84e08c6725f411c86328da71b4c4c14561864a13821d7cbd112fe2f9c10e83ae896f021c11c829e86332bf44bd8b1303620c621eccd7b0ac22622153c2270a862e843e584a507b21c6c5e882d5054e1e7c25b4863816a14a2430c4f70d1d0fde1fb857a90b7143c0f348578792017a2e1c70b0b851b6609c86d890a704dc0f7442582660fe2211c423084a0512203c28b080d17ce2f9898690131bc4404484d82a625fa0d2cd8b110606923d6c2390f5921261da8562892f125c0a2430d88220c3410a484782de06ac0d448458a120792421c6e90bf213c20d3c1a7130520e63848839044d1b2e11f86ca834b362c31888870349210633884fc907f1dec293483d851607aa41dc57915f920e61f88afc80bf104402f81ea8257072c09548378de220da3abc98d0ead1bee4c481530df520de34f8518906b1cd43dc8d1c8d970314365409b813607ba417c6f10af214a240cc179103120b66cc849e808700fc021405f8102017a415c0d1082120a611f86f101a9209e0a982068b672f642d987b28e1312a426587ca84ab1c2412a4823847e034a36ec3450db9139e2b684e68edf25ec086876e8793085c1e4481982ee07921e4c13707f1016602c83c8902f1ba4405481589b628ec26c410592f60434082480b8a32285c26f48098b061462403cc05059d1f6e31587da900b174c06f40d7807a0e4406b4285850a262a292cafd0a49200e66984d690031e4425e83188ffb0c6425a87fc8fff0b9c64e47fd897a1e423fdc97d0472)) (q (ReplayFast.packedGroup 6 0x13be25287bc85d713bc17545e190a217823f1cbe50f791f5e22d88468f6725fc5f3821d17de201a3d0c4af11a903d607a87cb0bb61d943f0472f90022e842ed8761170e1f8238bc53f0e5d1afe33586ed0a8e13cc42a402d900200b2346ccd50d7d14ce66a871689af335426b42d185a214ca2aac68d0aa91e1e3468cbe8c5718ac2aa47858c5632fa167cc07059d1dd660387b2852f0a5c5ee476b852e2f7a005c297001502be0578bdc8ddb02bc5ef466b815e002a258c66b096112ce33584b2895319ac5ed4227844e12a22a1c2270a8503d607a84a8859b235c4c642a58eea0a92155c2ab059914162828980833b06744c546eb90ae2632366c6cd12f511de23b898c86970d2c4bf42e98dd60ba2271c4e3131902de49786ec812302dc04843c5878a25ea36ec15d0db9095e43e8256829b072c0a645118ed6144239ecc11044e150c057897b16261e140d888110f0e1cf413587cf0fae19ac35c8b868cc71da4331473d8f0e21a2358c83b16250bae4be86e905d5167e5d082230f9515f64c586b11302167c367857f0afa12bc46a46b19302167c30c87e30a8602bc6088afd10161ae43c287a1102221a22cfc59f0e7a03d41138b13110a2bf22cfc98b170e09f40578c110f0e09ac3e788450fae224c4c080b510d61c1c4be8441007a0aa42dd851b0b3e1ac405a85c9000216e42e88986912721ac4be88850c8a2612435c9810e0e2e1c4bd8b13036219ac57e89810dd6146c2bf857d095e2352397c5470e5d21a613588450f9d21563e7826a8e5f1cbc135484597be13ca406c97f17ce08742a4480181ea150a3f4c985066217323ebcbdf17b60c422e1cb130b862bf23d1c97f17ce08743204225821a020c06f4223844a231c348822284e309c413347a197ce25fc005821d0a911e1e0058bdf0a8d1e164bd8b13036200b2034c06912f91e064c483bf081911fe23d847f0bc51dfe11f85088693188c1a445058c460a621a4c70b06910b5616a8504886310c44c14091864e0242384c77f12f90e861d080d88dc712bc4c546038c060b4a282c8010a091b8612c84ec883326042dc84188d6b25f413784410fd113ae01f803d09d51966054833701061d0a0fdc137082207ea23ccceb0a6e11e22f0c7690bc119365d58bad118e1a0c31845cf8d6a1f1a0cec45b0339013631384c6805300a402681028a5f1f1c3d087950a5d17364c2839d115501ee03d87ac89fb185426844e5927613921f5c98500fe0faa034c06909f90fce1f989868abb08e423543a9875225ea1b6c34513190c260438462827f02d415440fb869e0d4c07d813e81f31c3c07c425b86120c1a0c3c187170e1bc44c04187830e262c257898c83f3043c01b80de830f1c2413e85cd13161e0412d8b9917421f2c4c08bad175625f407a8b11015a16642d0823f0dd61c2c4c38985071a021c1b685cf0aa615d4086821901be00c40c3843d03f10db6385897f0aba0db432686e28b9f144c370425b81ea2c44257897d0d4e02b42cc823f04b6261c4c2867d010e25fc2e7885713121e240f283310121096e35389810e1610f4154865904b6261a3c0c6f11301173e36d81e50b9e01da2e6c51313021c2c00085990b42261c42f85cd0ab216e41544777821a1dda25dc983007a11041c882b709751d865cc84cb0d311cbe30787ce88e7127423984e088af169c26a444f889e115c4cb43fb87f612ca23ac3d3093a11d42f145578f461772233c4671a2910364c4828b081a10022aac5550aae1e5465e4413882625ea252c22709491b8e2ae86e190be1732366c05b07560402362c98b088210ba291c5230f651a665d087ca84af056c0af816304ad18a64c1803d073a21a402e45cf8f022614098833088ef21cc38d42bd93060af431443e7924e173c4c4886f130d0f0e24e84770785033e1f38337019e0d32342c89301b10a06070818f050119fe30c86270f0a25f21eac76907a9151612385448c8f02d411c86e1108919065f98c088c5b32c417387d68c432eac5d6867f0d0a26622f5c6910e5d0e7e1cf8352888f2f4410e84468b4711ec3cd834e8b0f03843718a391159152e468898c8287050c4be42658246034a0b5c331115105360a6816a84c3099413044fb916225f21aecd1506ba345a1fbc85507ed03be17e80ee89a717e4323448589a625ea1a5c2170695119e4068d1688bb12743b042238446117434c411d823a020c06943f593060e7401e85a286c7261424283630699050e27c84ea825f04bc0a143e192fa1ba4316429d853a105420d8144877325ec385858d0bd50d9e0f386390a210cfe5d68bab17f62ff411286cd07710bae2fc886685d308fc374846701a90b8e0a58402852707043c842098e3626220e0c225041106fe392897c833b0efc26340f99b0215c432040ef84de0ba2034ca2109f501261e9887307e900d61b78981052618644c1897d08821634267823f07661e1c313870b0396073419f8381009200d4305862105c6071c28a8277130e0f840f387750b0101260e581cd06fa12b44c18981052618644be84410b1a133c11f8627067e0794000886b13062614077826905d601242a580f900d22614134854b12fa04d40ce81c1037e04fc45488bf130d01a60f5898700d20d9c42a855901561b141bc43e190aa161c2ac83e08c1725f44c180350c16017428048eb8806) (q (ReplayFast.packedGroup 6 0x329407c84bd0a4907a6257898d124e1364458898910f621f41e989f1130619544be81e900ce17120f4c97b070e27c4257898d124e1364458898907a6260c32a897d12f6167420d80ad130a021c2fc86e9071a116c43d887d088621c4368817709be205c1988077103222a40f4803f0ca6149a1c3c41b015a2614257898d13e2249c26c88b113120f4c4c1865512fa021c2fc86e9071a21ec43e84ab095a136c24e86fb053a0e1c3918752887f12bc4c6892709b221ec43e86f50d9d0dd642f837487cf05bc4c4845b098e10fc21a84ad092e215a1c2c98d124e261c1f3821b09b615b431e83950f620e122f2c98d124e136443e85e489cf1274273840088332e1c07a81ed16262bf41d384188837261c4bf84af0cf90c7617e831c882b106c20a85e88c1332943168cf28573164415c436385f2199c041836280e325fc038860890e323b4217486182ce155a15ec98304ea0af23d4c04f0fad106e2f4841b0f51215e256816f08b61bec263843f05392036005880c90ab16e414c47db9936260c65882e70fb50a1e6c48d8b0c2a1084143477388720672348c437085d186e30d86910ee5211e00e801b002a02b4469477999621fb43bc409f813e07aa39acbef09521cd43df45cf994e32e42e745318ffe14c2262c1670f49062e00f801d0839059e0b28167098906160c2818b0989209e00a8017083913964c6887309c91f964c4898d09b611c424e87188f6725ec08184ad05391de63e987ff0a0d1dce3bc81c2816f20c405b4735918a0a1a1fac5c900f10b864c1803d073a09d41fa89ed05c11a2622d816f0351087e3448bee800f087c003472d931a21cc27244a18f8605bc25047138a5e33ca354cba1108d03e65f380f912fd1a26254863f0f7d192e3df87b28c7712bc4c6463399d61f4a2d9c7c70a650d1e2c1866e83bb261c3a581dd068d14e629c84d083bf1fb40ef43659a2a0d9468b4507994a141a2d6c97f193a180445f8061194903e63df80f88b271efc3f2456786c2070a29cc68908cd141e3c388be89c7262c3aa8654894325f42fc814288f3263443984e287831d9c283431988820e2c38942f5912a260a168c97d03ca07dc31942b18e16104a152c97f0496209a14ac97f17ce087437742678fc209263858b1283bf1f4c321868c82c708742d940f997de018610e8354804f11e439a402592fa132c6088b850e5a21c418c402393021f0c475898d0a32058c37a817309be077c3e1822911d6008c4c08179056205cc4be872b12fe202426f8259130e21546bd898919fe14640b186f518222e1413e87610dda13cc3e786bf17322c4c2658afd12f606c441785550e5a329c3c38857004a00840138c9d094214bc2998d0d0ace01846b486d3130901866cc8c9d130625ec0d8858f15fa2f9c4bf8b13131a370c3de82d30d3626146758bd102aa1e6c679821d0d5201842c982ef0f9a03e20efc97d11d2192a0b1c98d10f61dcc4c681630a0e261a0b1c17917321f0c47582b102e625f4395897f10121cb45c28b1309962bf4608897b036220bc6538229004e008c012827d0ec21bb427987cf0f0e1afc2aa885702c632c465c84e109b2077c01085cf0a6632744c1898d13020ac44bd88090362146426f87030e1a2bf43958be712fe2c4c6e184cb1822066c48f879b17a226146758d99051e164c10e86a905a21b4c679810d08f235a468788870f9a0bd42b382d701f21c3c6bd863b10aa34041244163931a260426c816305622c4c265880915fa30444bd81b1105e329c28c858f09be09643958be712fe370c3b78539130e33fc42a8747054a35ec13b85ad193a12843e385331a1a159c14a8983131211641e084390606099a14acd690336225c5e88ceb1b32362c10e82d119e603e2102c97d11d21a9414a8861040903e629b84791a460bd416b80f88f03262422c878091d705cc4be8981004a00844c288d9810e0e34414420987a60efc104485593020b342c7851890671ba436547bd91b22632106c01d0036005411f86e900bd01ae035820c8f0b32943c2472d92f606c457e8b13182225f42658b8506320ffc35c8be687d321544c2408d92fa1ba404641dd83ba0fa2337c8330cc5088e3c8822307fd03be65384a0813f03bc4c1409b813e026a2c0c4b30f7a19bc2ba41af835e2632283c7270b0108464bf8507042100ee4be816f088200ea20ec41d0e59215e401885709ad235e2bc870b0b7523460f68761170d232626587e10f7917ee10b85fa918f2e14259472f97321cba45fc7d30d1a215e3ca8cb88ecb12cc3c8445192f60eac028424d88a20932138c98305fa09c20e9c70b0c32074a0a1c97d11d2050a1e0c989077e1e0422581eb02960f04475475b82be058440b449f871a102a245c4870915089e12c82a883db089c3e585db0eca12920f4c1e903da03521eccd691a1a159c2b48d7b1a12221c24f87491b12362c30a83d905b6215a1fec75b01820ff2458c87311922632455c4dd130d03ee05180fa91271e440e187bc90d71f941aa877510d308743f148578e6a216468e4855871a1692423c7cb0c7e03d2410c825104121163de863f0965210e247875e8c6b0f3c14686349073262422c8400861f03d441c8b1285d725f447482ea861b210c4be4307860e0c3c2084307860e0c3241dc6ed09e520464c58873095e263237cc6f90979) (ReplayFast.packedGroup 6 0x25ea2f5c98305ce33ac3dc852a836f1a1c1908d090e920eb438f8737078e0d9439c418b836e07aa0c2c55f0c56062c0c285eb0c951c9e3db871f8fb215cc18c8251060e1c3e02386670a6e184237cc74f008d1bbe3a486e58f1a011a005c29700151b563b5800a8da312f43b546c18cd61daa175c1370036005c22582ea8d6f164c03087e30ee91ace67f86a8859f0c8416746a98caa0c8468488b2874f2f9c4bf821d074d1a8e658831109ae0c7e3ff861c863732c43dd847c84430c4426b861d06360c7c11083548acf0ed442485071a2a345c084856701f11a1e07787128cff34242a3ccb10a8d0a4665882908527062c0c2829288fb16cc3ff852e85ab1e743ff8712859f33ac3ce421f805a087a155c593059d04662a1802d0dda0e140d9854f0f9e18ac42483b51a2a345c08485071026046214dc2ab05aa329c14d42eb802e006c23e400f8036003c17544bd8a8612f4279466b8e5e200435446679b2620b2131cd9104c5011e6c8882c8087011c0214045808a010a2b1cca70f0d0c666cc83188763200c1d843b5876a0ec226bc8030ac50c4626b8562836706cc18845338f7e0c42297c52f0a6519662978cf48cab1f1c67a461b847e146203fc07f130912462578490879b0f3430d41fb803e07ea29dc53b12fd139e00a84e68c8321141fd415d864a22aa0acc15d02b112c616c84b08c7f246449a89168c7b07dc36241c9962614c20e2cbab175a07140e4416d82da138a31ac3c110b501fe03f81cd03e5178e4c6887b0bc50b0613482c0805b00b4279462d807607aa30dc4711319178614285e08beb26342fa84e08c1301343a387670b81167e00c859e8c0f116433f4491931a249c26c871f092117d651c84da85830c8c16045e583662fba1e3cceb078d0cfe3c8833f07fd176e0b384d081c716d40f3863901c5173e37c897c8a6f0e6c6b443c78a6e233a190c321078d07ce0f9835110560d3a262c51509090e3e3fa84c50c0d0dce4c1897d11d20e3c1b9872710cd17160ba82948b3f00543d444a9930e217c254438b930a09d41c545718376219223ec01f0cea05a2203c44b080e07aa0f4cbd1170a07b45ec897d03d205d41aa823317a221ac1aa847d0c351596413886089df25fc5f3821d09de1c521f5c7070e410e2e1c583ea8a931d445f344ef973213ba167c80710d20b3a277c97d170a132c27745478b9e33ca1f3cd6f07cd14c6658853105dd14fe1ee8573081235ea1cdc39b0e751316262855685231cdc43b8109052214d21f5c985064e0faa279c54311a1128e3b584f2887f21dc6b68d7f1b26098c12883070946363421f87f90f99070668a8d1702120d8440781c303821bba12ec66104ba1b0225ec4bd03d914ee5f3883b0b3e19020c8c36103210d7e0d186b286b30d641af899686c7261413a839d06c5131626285348a73043c36a452b99d6261439b88771a2a345c084853506c2224c2184527807e17d2228c97b015a1142273c01b11cd12f631f8698805b03d431f802c87b335b41ec44b19962157c3ff862a89531d1c12f44a19306326c30442f19a3a0bc224bcba10bb510fe29d8d8e88371a8c2b843e78d46360a1eec70f0ae10f663878d82878f343c69143b19a1a15921d3c66b0a910e1e29f8548870b19ac2a3400b8016151a18ccdc30a55098e6e18262860f370c1d842eb802219620fdc01703f50b7e42a8980856b0ad418c42b18ee6262a104c3c7041109e6158897a82b30564175425b84b60c1a103c20712fd091631a898883d306cc25841df83be1de20d9c1ed095106b6273840283270c9c35b41198c3620ba003c1ad046e091408c800680b7016c4c5402d805a1f2a0c8c80f0f8905ee425882080e31344343853880b701c44c384af131a249c26c83d300b626140c8841b116205ec43e887b00ce0a6432d885f0fed064620d84af131a249c26c83d3116201c402d819102f725ec056824b07ce0eac13c405b92fa016c30c880a80b701c44c284af131a249c26c88b113120f4c255841b12f610fc05683ab00b622bc3d983c30df501c64c2807102f60644257898d130e249c26c887d10f6019c42f81b30ab2064a0d9c4af131a249c26c807110fa21ec03388548327144c38584c28323261c257898d124e136445883d310fa21ec033838d083602b41f38855074e021c34b417b895e263449384d910fa21ec03880670b8a25f2038c985071a12bc4c6892709b222c44c4845b07a6106c4bd80710122021c26d849d0df60f6c1ef83dd098e0d3c191881880e32c4c400866b12f602b40f482e7130a0e346758cb1130e12bc4c6892709b222c44c4845b10f621f41e98d991822370c4f8841b00e206cc0b7865507ce131c64d8cff02f62e1c20c86ed0a8e0acc2af83b50cfa20ec3e787db032607a43b48190832734a41ec8cf30c5a329407c87230a49064620d8987095e25ec4c6892709b222c41e983e7015a07a443d83770bca02dc42881030dca14541c2417b8326064404380de80e32c4c400841b12f6092c0f482e7130a0e346758cb1130e12bc4c6892709b222c44c4815308b60f4c6cc8c111b8612ac256897d170a1ba4043843f01ea34a433e84db0fca1afc41d849d0abe1f3c37d8071076a0a740e18cff070e25f447485f9015a0b7c0bd84a109d6036a16fc4c705be12f406d438799361f6c1ec8cf30c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x54c05f8239010221442c68065059600c405985a90d4e145412a836f01be01ac34d40bf92f6092c047863b0422084c237888a8163262425786ea80cb016c00a801d0472006c02f847b0c7602c435d805b04721944098863b02a60864040885103ca1d5434d86ff0ada02fc051825f0b8e082c1ea8065073d02c6058837d00f10cae0588079064e261218fc0150036007402f402d92f62c4c0d8802c862307bc23d84da81a3177c06885a285d30d4401587330d25089e4c686db0dd5022e3e9868d0f2a0c7a03ac08b00ea07ba04ec5b9044d025e04b809c85c724fc4c342e181ea2e64265844884db261413683e8813b02740f742ab97a22004057872f0c1e2e644be8b8509961f8415542b98b420992157c1e90d6e23142f441c7930221ec35e40d781ae071c26442a3815a1dda132c03704c90a7e30c86270ff506564be8441007a0652149c9810de61caa0ddc4f303761cba13fc081021a036213dc0ad071a0362120c4a50fc206ee57e86251625062e0dd818a80b7016c4c0423787e60d32111c97d09ee0f820d2c4f30e5e2bf458983f10831018603087a4830b12bc4c541719a2a345c2ee881304761784171411983be1e543e940a58b661e9c29740a189ae190c188407b97321842030c4b7193501764c1898b00f60abc0c28981130a017417086d312fa1864309405d930a018402e8983131601ec15786d7014a261c0c2898d09ca262422c8471064e18f2030c185131a249c4c387571302016c0c2805d131a25f42658b85061e261404386e90c32261c272898913060e7403d898b193a2e64608897f17ce128c3e78371095a12ac1bd8491078606bc2bb84711016014457e825912f62c4c25a876f03620184111837901de0a740d2852701b501ee03d80a1130a260c01e86a1131502864c0818512fa186403d898b1306261430986a080f7261c0c2898d124e1d5c050807b130a26040c2898d1316260c15b805d124e0e7436b833b06f60ecc26c82e90b161614267407b814201740c2898d124e262c4c1897b09b2066c43e872300f606144c6892700ba136443e819b0e4625ec4bf80a1130e139467f898b13060e7408c8d290b8e12ec056884706760ccc0e186971a2a044c0b8407b8b8e12ec05680a504f609fc197807b065904660c2898d124e01744c0898b1306066c26c887d0dea0adc26786d706760a7a050c98112fa1ba439589831302016c0c2805d12fa08841c88d2917322e1413e84cb0d3218644c384e51af635a46588cff13163274608897f17ce128c3e78601092212b4255837b10162bf4292897b162603e40d883ff130a33ac08c831b010e15a405041a583622bf44c0805b030a25f41108d290dd218645c2898709ca35ec6b48cff193a260c5cc8c11130a33ac04385070232176c2b487490f1a14fc18c8251060e011c29c81a48443260429087bd0b1e1b3a0c2c9f500bb01744c3897f131612bc445417199623274608898100b62e64589872f09461f3c30089830afa18ac4bd81b1097600f45f384ab095a35ec4c483911ad2124457e8171107e0cfc07c82210ad215bc18c8251060e011c3c687490a061de42058ce882e302b46c48d8b08420cdc06b8241046e0742054c0b50b061a5a02ec98b130e017443784af1319017602e898908b226144c1889b055e06140548170830b22bc4bd89810e16260c442857712fa0f3401e86d70e4a06120b8c4af131902a602e898908b226144c1889b055e260423884af052625f4220872510ea06bc4bd80491306110401e89810fce05c40b981f701520cd411582b90b150a4e4c086cf0a42163c3d0405d93160174257898c80bb12bc02e8873124e136202ec98b00ba12bc4c6405d9306173402e41858882061415141b789b221ec3fb418592fa00f44c0870b073a14243ea877f0656071c24a81f70d6901764c584af130626141ce89871316114c15b8927130213641e9887d10f6101402e898100b62e6449384d910fa21ec2028afd0da213cc2a18983131633fc6b48d7b196226141ce8ceb0afa327460884cb0c321ba435c86cf010e202c2b58be70a761bd441f87cf1a5212b40c287af0ace12ac2d685690c8a028202ec97d007a11040db842b0526288c11c86ab0a0218a402e80ad016a04742094293930625f44c28679096e25ea0dbc983130a262c2e38269056e1b140b881f70b9201ea050c98100b61ae457e84f3099630445cc883f01f218744bd81b116262f9c374861919fe261c5c280a1096a19c4336829309a2176c39340a195fa33fc4c0805b173230445c2868f07fe00fc45e81b70142036a39cc7bb0e6b1a1c3d3879c8d93260c2e3803d0d69103e37a866285c7262420782e28ccf15e4325c97b0ba609e22edc5030bb60b3a31bc03f0d1d184e37485f90f3222342754553853a0de64c486131072052c41e4083810614f406d823f0d9106f64c38553037a0de2308c97d170a2322030cbe712fe1cd403044b592f62c4c0d884b4894f011c33384091af61842224c7e10d6d0fee39c897c867f13cc5cc84a707f504a6094844883072e640c1833e8b03113c20043fb8bca18dc3d7418397321f841fd81830b01181632586050f5d029e041835b014d1ce627b884082370b9c3e440a78236029a149c79d05261a1a39ac72f173225f45c284cb0fc21eba393c7490e4d192e58880f50e6a) (ReplayFast.packedGroup 6 0x21cc141898502aa0e3404382110d7615840684073930a0e344c0802912fa186402d800f0106261c4c0802912fa26140488087015a02dc1e985190c362024055863f0de6236445e81f10f26038403983250646138433b89391306198c41282810ef502de0568083130e003c014897d0c36202413f81eb095e17d423b849d0be6262415281fd0e31029e4bd80ad021e013c1bb8102810712bc4c64055931a0d1426e400f814e0414007881b016a00a405b80d7095e01544c28701071a00ac11f89810b221834330803f06e5015602a858d130101560078c9b00522e1413e80b715fa07b43768385014e2634171883b0a9e261c49d8d7b131225f407580d7103e26141c68be713061c04474821d19fe127440d881d016a25ec58985250362260404885e50b221ef4403858b17a218ac24084d919d6190438a8507076a020c22d824b02a6081c049808f01921d541e783d10046015441b81a9007e19d427488a100d103262c5897d130623a437d821b0ada032408381e70b6a145c37b81eb0be208ec04d88ad047e09dc0d38236810733ac5e881b1071a25f44c188e91ad22bf467f8c9b170a2e6426584470d0e342419082d701f6362c3e68899021a020a082c97f05c612bc4c640fb92fa132c0d8821d19362e1407d8c1105dd03ee2b78d6919fe22cc3c6826304a2011c18340eb80522e1405b8afd01ae08744c3800f1936260c053849d095626042c68591041225ec58981b1182203ec257898d059a0b8c5f384ad0bca0d540758b8515fa2c4c13e81ed0dda25ec0d881b318221f3c3c289891af60e142a7862b19fe261c4be810d053a1bec1bc8b99196205c4265802505ce18743d284d7063619642818d0911660eb438f82f10f7a0eba07dc00f005202dc4c0860d01ae03ae2c6897b0b22206c05a8985071a021c13d8661047e00fc1b940d78b1e2602007c0a7095e263400789891276261a060c1cb084902de2c18980801f029c257898d05c625fc1c882b7093a02d405b897b1302163c2c88583015203044c2809101f609a413784110b1606bc24080d7001e10f407540fb872212bc4c689810b22163c2c584d906fa168a075c61703c9035e054897f03d6220c0a5843d00461eac3a180eb01ca081a060c087130902de2c689808153043c36f40a7895e17d2014c0291301017e4c08029870212bc4c68029131221cc4c3871a8053017c2578701047200a44bd870b0b1a0dfc0118031073214544c2838d016212144c3405f930a12bc4c6802912f6163402f80930bea0b8c4bf878906620d5c0f28001130e156416f4029805212bc4c6407782ae053c2a24029830a0df401482e30be900a61bb80ad047226141c6808703f212ac4bf805f095a00a43f3827f01b202dc4c3402992fe08e44c28087130e02b41c681f9005211ec068875f026a07ac19b879f027a02a42f785af0cc6260a014c97f04722614043898708ee262402f85f50fe21fcc24e80ad095a0e340fc84ab012613641e9802904b21c2c2de8695040e041428a829d029607ac15d80c10b821002014c97f04722614043873f10fa21ec37a83d3130e11dc4c4878900be17d43f78d17093a33fc0148b9917a20a5c3d1880d18221f3c16c8d6906fe02b4256838d03f20874255807717ce33ac04985bb09da071c5c385590aa22c4c39787e10bae0d542aa884901ae00f40188c9b03ca141c144850308220b5c07d8489014e045c227869081f735ec4c4897f0f9a15d40f5856f052a052c18c80ef0e2609141288d0919620c1c1c786e481af02b411c838d010e07e4112816d0d9102de02e8927016e066c3cc85f5028a21f43f98939126a1fc437a8769099e0e241ca405f80be0ee204ec5b1087a07ea02fc4af130e017c445897e80bf12bc4c3805f09b6127426c83d30dfa26240cb8037006226ac06b898309560df4256836f015a0dfc03b878903ca02742c1866e813b09fc380869702220a744c2828903d604d40a581690276100c08580fa80bf065c01b80311356035c4c1837706fa0dbc2578987015a11ec02f89271319017e0d0801b003a0434040827f00be02a43f58173087a135408280010139068623d870101a226140f581350ebd065e06b898306de261c056870102d905ce2c685950a0a0fda0b6c23901aa19a433741458dfa136426d898907a612742a940d786de035c09ec0ad007a04f408685ef0cc104f611f877681af0df403b823908820dbc4c380ad095e0dfc4c280870c8a11dc1a389890b8e12ec3c4826908ca07940fb81350c160a7c40440bf8272210a059c17301660e62014c029130d02c606f85d301a901ae1c680b3006208e404388050b6100a6014897f0dc6222a014c029039e11dc4c4898d03960734164806b10a200a40e784771312116c4c685f50396073411c816f068e1c041e08985071a12ac2d8843d06621d5419e80a30b460d4c1a784d9027a21f426386f5081e0e042568435074205142df827880d7260c01a816d12f50196122843c80530dfc2578477095e0ddc1be836f0702019402d898908b6054c058823902de260c25d806b088200f40d582e5034204d40f580d707e200a2058c98d04721c041a3846b005607ac06883fd08ea227a035c23902de260c0358135032d01ae4c184bb0c59019602d8239002a006c00e805f08f602c402d8239002a007400d805f0432)) (q (ReplayFast.packedGroup 6 0xe34202867912f6139c0f1823f01ba1f340d28cff1ad205040d18d7b02e5079e2b7825683c730440e38b8703f6016c02e81ad080a2bf433c897b03622e640d2876b162606cc3e7898b011a33fc1738cb10e7a157c4c081410e5225fc5f385e50a46046a0eac5b30e3a18720e3c08d03f6262c02e81b5035a0e3420281a51ad205040d18d7b1302186437486b9010e202c2b5869712f6043c08687cd19fe05ca0dac1a31312262c4c081fb011a01740da80d7035a1364202888d0cfa25fc1c681c512f6139c67f81d5170e186437480870d2e043c0e384d305d60a820eac08d1316050402d81fb0cfa0234608805d035a06945cc8afd107e2c4c4bd81b117ce087c2918cb109461f3c4c581a3131225fc0da82e70a861afc2af811a838f00fc24f41c5930201740d6840501ae1364289870b10be019c0e282430ab2021c34241c5838e26320a0c0291a51046e0d88afd034635ec0fd808d18220174173805b173232c467587790576046c68483210e920eb438f8737078e345468b880f06c219ec0a0411b99d62bf4608811a838325ec0d88b1315fa304402d8b991a120c843a483ad0e3e1cdc1e3835d06ca07140a0c3ff00c1046e08d81410a8d06d61df843b1302017405a838d015a0dec4bd84530a260a6430487f6834707ec4c3834108f105ce02e82e71962304458988010d7e157c02d8b9909461f3c5f3897b036233ac0468afd107e0cfc2918779057615a42b78099008e1e343a48503059e0c843dd811b038102364be86cf03f62604046897d0c32202a046c98b001e02320acc7fd07fe25fa046c98702b221744278981016a0e3402e897d00b625ec67f8d2903622c4c5cc8b8504fa132c34c86d50dda0a9c2998c110f9e12c43748619011a32c406b81ad041608dc11188e9010e17e4186872d15fa00fc17b84d10ce635ec41780db0fda028408786310346078c5fd8791096a2f9c14981730bce0d7a0d1c05d05ce32c418d87bb059e1d241d6856f0132011c3ec87371a121e746754159930202d402e897d00b625ec67f898703622c4c5cc8b8504fa132c34c86d50dda0a9c2998c110f9e12c40468cb1035a082c11b822302b22bf426881a3105e25fc5f387ed01420ffc02e8d2905ce32c418d87bb059e1d241d6805d19fe0e346948981011a0b9c10582370446021c396803f09a235ec06d810f0c6215bc04c80470fb21cdc684879d19d5068e2fc80d713021ba430c81f102e6079c0d181b503aa17520a4c3dd0291046e6588ceb130a2f44322805d1936046a15dcceb19fe0ed2055c97d170a1864055416392fe2f9c0b142a7894a1ac43f042a59312262c4c2897d09fe006400f82a0850b175c142429f8b32115a13cc985064609b20cdc3ed033505ae0e5816a80d309e403440bb8176216441a408f917a08dc0474289930222ec0fc88da850b30441aa416b82d610f2141c0ad072208fc37884690cee115419b4281847e17b213fc97d170a09f43b084cb173212942c984ee84f300fc414426f92fa08e4098870484cf262425583bf0b01098e5c3827c84bf17fc46588110c5d095e37c8098844315a411042558ade0952110c56f04410956372809884431bbc04c418380ba261404389830f061fa20a4c0470131050602d8182811f023c1a740778292050403b4185830a08820d2c05b034907ee257898a813307ec04c831884a711644c5425183da18120dec1bd12f503463cd80d081430284351424189321d12059c2cb0165088e111805c843f087c19f423787c2017210dc0fb1199084e39a854684231ce42a3420b8b9e0172046c08d00b905660ac805c84132e1417041fb83f609420fec323087907ee04c8306801300244c641f185c626320e7c635131906be254898c835b0f044c641a98c0626320d3c6dd13190686239898c8337161c4c6419984ae26320cbc3c3131905ce249898c82e3094c4c6416d872626320b4c1991319055e1db898c829f11744c641478a9a263209ec55b131904ee1de898c825f0b4c4c64117867a2632085c3691319041e49a898c820b21ec4c640fb90fe263207bc939131903ce439898c81d7247c4c640e790fa2632072ca391319035e493898c819322044c640b98a8620ec3d184f3015e02de02d8bd0815726041338240814f072c0974099895e262a04bc3f503c9023e04c82e881070c3c5cc8c1113020b8435b8b130e16090203dcb8501ea2f445cc87e10b2625f438a82a700f6152457e405f86f207ac07980e6801324ec47b8008809f019c3b181e6806b00a44be4023801e00d40e7898d08ee262434d81531116017c1258207005202b4011897d021e013c30c81030a5a20241b5802b0e0100d60e7898d08ee262434d81531116017c1258207006a03a407b87010cc615ec1d0823f099d017e4bd858d00be25f438584ec8047016c0e78477001e00a44be84ed039a072c164898902a6116c2fa849d011e020c0e78477005225f400781cd10a218642968809130a26242568093005225f400786e102a6116c02d808704f6039401180871312026c246829c804706b40558755012e008c0d4408383d61c641e9875509b2008c2ce80b908f61e6c4c1803f099e194c36588e901c201a2039c02912fa003c04186c300e6051c1a5839313121a6a039c02912fa003c041897b0d86261c0538073050a116c18a89891276) (q (ReplayFast.packedGroup 6 0x1e343fa8c1105361e7467f8d0881ef15a40eb8325020e03dc2b1808b0362018410e8bd100462e644c5832105aa1a1c64e87690052198c0bd8b8510623044310829a83af1d243c6853f0132011c6c48d8b083e0cdc267823f04f507464c482e9130d05b64bd870b02da13b44be416d8052262a046cc110f9d01d6385898b005225f4276400f801e262a030c0610b22163c18a406193161b3c014897c806b262c01a8061006a16442c7830c80c31b3c014897c806b261419281f1093a021c0e8803504b2288c30d806101e605b42408075040d01860438025064a07c44bf81d1004600d4511861b08aa1c2c4bd81b116261c34381849d045e006c00b87cd118a35a45cc898b1312052c3b681cd099e00a45e8800b052e07c43d18be70cd6175c40382d91822058c2aa8987020e33fc6bd8087093a25f45c280730de21bcc2b18afd051e0a6c046806108fa0b5c2b78099008e1e34354853105de091433b8c9a83a3003c4c54035931613b401a41bf80c202341104065931225fc0a580650ed9061639b81d480f72f44011897d099625fc10e827f0b8601ea07cc619037d03166b48cff046e1d240ea878d017615cc07c407392fa132c5e88c1101560a5202fc213004e14d420d82f303a20262012c987004a0b6c4bf4025930e0ba44c58989077e07bc0118b9900e62c4c33586d50d820d3c26580c5170a1f842998987030a0aac16c821d12f606c403d855505ca2f9c5e88cff0c322614247808719d60c9434d8353041a075c6088809004a0d4457e856305e20a6c08c88490a06084c684805f021a09ea106c987064a262434d898b077e07bc0118b9900e62c4c33586d50d820d3c26580c5170a1f84299818505560b6410e897b036201ec2aa82e517ce2f4467f8985091e021c6758351047e1bc41068afd083a111c2b1811900c2304414d8213059e342402f82f18de61b9c07b8d151a2e2164233836111c20e3410f405f95fa35ec0d88ceb130a1fd41d681fb05e214d41c680ad0a6200ac02f4353869e2614247808710660d464c5800f099d07be1a781850c3226142478087131604dc10b81ef001e14b21a3c687068e3272062c34f130a123c0438351030a03121a8c98705b625fa1a7c98b005225f2039c98b005225f42c6870b09d9008e4c3834f12fe262c01180731316003c014897d0e1613b21a7c98b001e1c1c276898b005225f21a6c84919d50cd619a8506869706b41b342d585aa158c08c8320868b086c40b434193021bc430c8528846b33ac10887bb0642009c3598234867f16cc15d433d849215a219dc07f03c90cd60e78c9c80ff2614193807e81731e8c05c80af15fa20041f88b12830f071c0c34333838e0d020cdc1c7033503260e380c8865f071c38f4055838e01520a2c1c7028900260e38008844f071c1134311838e0c420f8c1c703e1073e0e381ce865b071c2f14325838e17d20d7c1c7035d0c6e0e384e08633071c21f4315838e2352186c1c70f7906b60e381ac860f071c33e41a9838e06a20d3c1c7034d0bde0e3867c8343071c0d04199838e06620cbc1c7032d0ba60e3847685cb071c44542e3838e237a170c1c711a901260e38049131905c60e3817085b7071c33e421b838e086a169c1c709b10b360e384dc82db071c0b64169838e05a2165c1c70df90a860e3879882af071c0ab414f838e053a14ec1c709c1051e0e381468527071c444413b838e04ea097c1c7025d045e0e381168217071c0854107838e041a082c1c7020903ee0e380fa84e3071c1b640f7838e03da079c1c701e503ae0e380ea81cf071c07340e5838e039206bc1c701ad09760e384da84af35ec12a422384460d32124c62b0f0a018211bccff041108d61d681fa844711141f7421f92fa186411d85f7111e13ec19b803f10450656341867112fa08e40ca420b8862009a104c2cf0aca140a0fdc7d90ae61c3c04c41ed9962260c64d82e70c3a02320f1c02703ab0f6429f84a7013107461f3804680a3014420841c7895e262a08fcd891b161f340e8841f05b608d408f825c838b25ec03388e4816f02dc5cc413d84fa150c400813d170d07064bd83ab0b9506ee104897c800b2e1c13e897d173213cc34c872f000a2bf20dbc01d003212b405683ab036b015c1bc829d0205036e01f84f901b504064bd80570201069630c8b990cd609240dd41a3930610e41384187931212740f8884d080505ce21386308107132c0414139816a15e43d640a180c21e54050406199fe0182062c1390472031436c415f810e0e7406f415b83da061c57e40259732009208dcd690e920b5c08d413d95fa0fc4589411b9af226246b4840904a9017602e898481f3026430a8046809f013c4bd408d8b660b3a02ec987131601740ad815f0f4101861d8863280bb016c5cc81fb00ba06b40d286d5080a2bf40e38b87094a1dac4c5808d071a04f408d8bad0a6630443e784b1095a12ac0a081a31af60b9c658867d038a25fc5f380f912f62c4c3f681b107fe075467f87bb076207040308654827b01740d680d7130202b41bd897b08a6144c33c81b71319046e02d8b9903f601740d6840515fa071c5c3898b011a0e342a181a51302050460882e7196205cc51185b90c9219f409e81c517ce128c35f897b16261f3c2af81b10bca33fc291811a82e707ec33e808d03f6262c02e81b5035a) (ReplayFast.packedGroup 6 0x261c16d8065007e0c8c19386190e16116404f800d0e161df40e78986813f260c26f8061075602b4006828308d20a2c17e80ed05f502264c483330649006e0058061058e22bc1938323087a006a032c3f10c3202b4073812f0bfa06840aa823f01b203a4078820680af33fc050403f80c2003438580ad1316124406b83b30aee0b844be85850ba2090c2568985011203741c684e701b212ac0a2401b80ee1332006c00b020e01844c5801b014e0f3c1e8897b095a116467f8987001a2bf40168b1310021bb404f8bd10c1e08740328d6905860eac05681b1130a33ac04884b9182212ac21684cd00ae11b43d582db0e2e1f3c4be8b8503d2040c30c803f1306326c5f384cb0a4a15540888113021a23a42b38507052a17dc2b480ef0d0e08dc684874903aa009c05d873705de007c0a583651732265c0c587dc814f261c00d83d3131625ec4c48333130a05b204fc01b01ae0f4c1694065930e262c00d83bf13120f4c4bd833302da261200dc01b1309014614a80b702b1006e005897b1316027c457898705b6065c005806112f60eac05684ab115e0c8c048898908b20144030897b131212b41d580ad08a2006c0da806480a3029c0f2843d02a21c64028820e814f01844c4897b015a015c0db81c0813f261c1998324801b00344c540558c461c82006c9870016041c030897b001a3044589824b0e5e2e6436080ad07560b0c2488bd10c1e1f3c38b8247049e09642288055013e26141c688af06460c9c25c843d19fe12ac11682db02c601dc4be889100e61bc430c875b0682155c2b1857f0d3e0a4c053806112fa13e44748143102a1a744c4815d06661d2c44c851e814f260c64e8305049203bc05282370e9233ac1d686871a121cdc0618339014e0d8c3c740c39ad2075203bc0c300c1015600682590f861c82006c06100162c4c400897b015a11443b780551ad21f344c28ceb131622bc19183271822261c67f82db09220e9c5e880af0f461f3c16c800d103207dc0dd855500ed0036005806112f602b41d5898b058626144c388af0646027c25c843d0186002c030898b12f602b44c283ab0586027c25c876f12fa00344c383330649003637886191312003434e80e10285030e3c482271311027e030897b075602b402b8103018e11b2006c00b00c21164161897b115e0c9c191838d075602b42288983001a12e421e87550d3a21c409680e109d6027a03bc1070f8620640fb8b9912fa2244039875b0aae158c42481190ad2140c3a483dd03aa026439b80471a121e343438d7b193a06a41a54063820e260c64e830501de06fa02ac00b00c225ec05683ab02f625f402a898913160b0c30c807700c201544c4897b015a05ec3b7806280ef040c02b8987130a12e4116834480c7262c4bd80cd095a044406580c3018e25f430c84ab0de2261424786a1130e13e4085818503ae007c211827301c2238c06786810e12110c1ac867504990156030817b12f602b43b7806300c2261c4be86f108a2186403b898b00aa021c4c2405580c225ec4c382c303461e040858333003e25f422883ab015a038c06581030a2a0154064829c81c701841df84590402101c0ff8203097d01de0f582eb131601dc03083bf08a2112c44e888d059a09041bc4077890600fc27c86a11309018e030817b12fa1bc44bd80ad07561b3403b80ff00c6145406180cb022618640c08101131612ac256878101f622dc06488b511720744202866503ae0c4433a848b04b60e5a02ac6190eb61444071863900aa228c0d3410b92fa042c10d87228203262c030800b12f602b43b7845103d6052c1d5817b12fa186403180cd02020e0c1f588c1064626120c0c06102f625f430c897b015a018c06580c30ede11440c0806112f602b40318113075601dc3b784510896121c23f849d03e2081c0a581eb130e0a2c1998267131506060c083bf131506064c583eb03c625f430c86f10302074417181d683c707ac0a581a1040d075e3ae806083a30b0c0d180e102850616030897b075602b4228805110a607aa0c0c06104a610320bdc98b0922261405fc0bf00c105b600582c30ac21e2a0b2c0f50c322e1a0a0cbd1055d041e694800b8016260207bc749030902363d28ceb0f3a1acc0f1408b8a6e017a03dcd69037d01d64c2839d010e262c2478439019e0bb2030c97f03e20c92020cd6903a900d61e980f30e62131a014c51d050e08cc3b240258706118434240238f6a13dc0c08165010e186428588910ce20814286823f022a09ea007c0870432010418f400b801625fc17289868017002c1728986801726140058be700c208745e880231732009403081b1001e01ea012cb110cd60a12005c06100462e640058073001f00a44c5400b801e05b4675806100462e645e882970f46002c0128d69131601d404682d90ac6155404582bb130e0d1c19082d7006a05044be8619101100d601282e91af600d46b4874903aa1e3429f8099008e185442c873719fe342203acceb00c2003c0118b9917a20a5c3d18be7043a002c57e84bd0bae201c16c85630aaa022c15d80f7162601d207bcceb15fa01840438bd1006a00946b480231732262c0e8898705d20e346bd80f719d62bf40d88087043a0504056897d170a132c30c861b114e00ac20e87cd0bba041c16a8c110535041e0d88ceb043a0b5c2b78099008e)))) (q (q (ReplayFast.packedGroup 6 0x2e1c25682c307a60dec13084ab051a20e420a86c115fa06cc3e7862b001a041407380670e1625f412187e10b72116402689831af60e346b482f70ab20c945f3849d04a202540f5830b04660d543c280570ad200a40838c11000e2e6436081b30f9e1e1400481891756056407780a5018a33aa014c11d07890096012806113161e242e4402592fa13b2010c981001a041407380670e160aa2007c00b131603cc4c484591302003408280e700ce03941e982c30e16261c01f800f0022004c1918261051a12e423082a91302019c1c6870b0c3216e44be85d10752090c12e84cf0b4e150424e87c0801f01844c0898b130e041400680e700ce0e3407989890e16003c30c85b912fa08ac2e880870486133c2d380d500621e240f2400f9302003408280e700ce1c2c154400993160b0c00489891302181c006870b0e4201844c2848f010e0e3413c8009058626244c08607001e08e43c480bf0b6202742e4828903ca0cc403e400f80c225f44c2848f010e0e3413c8009131211641df87810586260438586070aee003c21e8509027e08fc41486cb00560364010813703d601b426383e50d01003e030897d13021c2c2bb8985071a142409f828080132604004897d001e02fc4c2400f801a1c2c4c3821b001e16e42c285d105961abc28d400f930e003438582a90b12161413881c70a9500264c2800d0e16003c030848f010e0034004802500ce20cc0708168804b003430c870b09bd003e30c82a88013261c10d40079316001c4c280870012117c03283bf013e06741ed818706490026030898b000e12b44c2812b010e05e4198826d0111001e003898706660c92003c9891302001c4be8619001e2614043838d001208b4073812f0be2193c012806113162604006800712fa0fc430c870b001e2614043838d00b20b0421e833109be120411f808e804b260c47480690e1100260838c1100b62f440038b8504fa02bc4c0803f162203d430787cf0e2e25f4006805302c615545f385131af6262401783f115fa132c38580091ad233ac4c28cff130e00940b081ad0e8e0cd464e81bd05761e142b480291a2a345c08481910f9a05d402880628053041c6bd89890a061d240ea878d0e6e14fc68480990d0e00a4023402580c2262c4c0800d0a2600bc003897d07e218643858985071a003c256805b010e00fc22f898700ce013c29484850452143c11f8127130603641608125087a0094184817707a210cc26340538a26261c0a381af0389012e0838d7b13122f9c024874903aa1e3429f8099008e0a1c3e6817500a2042410887b6809309f405780f50c1e1f3c0ef85030642345468b821103221712017c981001a217c4c3400f816a001c4c0897d001a186414c4009800e25f44c0800f0c320022007c017002a262c003897d130a0e3422188e90852260a004c00712fa26044c28087071a003438583f1005e001c4c0803f001a25f41f8870b00a62614043838d130e00240078039060601bc0918049047e1422024c02b016a144c242400f800e2604006897d130e17c43858983001e08fc2948585039d00260038981001a25f4385898700922604006800712fa1c2c0298985010e0e3401f898700720c0c03781230242002441480b50a261212004c1071316304402d8bd1000e2e1413e80af130200fc58880f50c1e1f3c38b8017003217a4006897d07e22bf40ba81410aaa1c2c00a80031ad22614043838d19d633fc4c386a510c614a427884d1095a00ac2c485850c9e195c1a6823d052604bc2b48067066a140c3a4811b023e0f7404c80470f1a35ec199874d001204ec19688c303c2076c07581dd074901264c1800f047e14a427885850c9e04bc0e7402f809616ac017864701a5003e0038981001a25f41f8870b130a021c1c6802b0fa1001e4c2898b00c2260400682c5000e0f4c08280e7029a019c007800701e6261c1e9898908be0a3408b8324801f079411582de800f018402d816f08be021c1c682c50472261c169847b0ebe04c409a8331095a03442ef85a3000e261c169801b010e0e344c0800d047215e4007898706660c6a007c00f0e160a64267865b05721212003c0070036021c1c68981001a08e4132802b0e1602d43ea865b0909001e0f981eb087a0284003835b017a10dc263400f80c226241c6805b058a11ec3af81310662168c13b80870bbe034416184ad026a12ac0b7845f001e260c11c81f300fe07ac21e87550142001c1ad80a310da20e44cb841703350096030800b010e0e3419881e50b920d5c0498024801f01841c682c5055a003c0e5843d066209a42d1898b02de110402482d2801f018402d80870aba003c4c5806100b608e418484ab05f20bfc1808007095a265a007c061007a0b1411c8097131600f41568981001a0bd4030838d058600f4220831d02de016c02482c504720ad43ef8277001e06ac38883f10651025e4c5816f056a1f7c137803b0d6a0cc404b4007800e0182050c061130a021c1c6848903fa118a04fc2bf131612b44c3833301e61584044c00b00c2016c4c5812b0b9212ac247845f071a0e0c2d283e30746022413983ed07be20640e6832b0bf60fe40f58571042902264c5845f05860dc42d283e307ae10ba032c98713120ccc192403f9316261c01f897d0036261201fc9870112002c0068985071a262c1618087115e) (ReplayFast.packedGroup 6 0x1e243aa8331098e0e0c0c480fd008d01264c48d7b0546037c0a9801d01da1f5a016c981162600b407a816515fa2e1c01881570cba015201dc00f1302018400689850086304400f8163004e261c01a8983007e021c1c6897b16221c2c07a816509be2e1c414802f031e039c01cc75f08f60b4a01ac00f1302010c608801f02c6009c11c8987007e261401e8645007201844c280911316167415b898702de110427180351312013201cc15f12f6217c333402792fa2e14187401f800e003c0088107001201840218be7070e262c608801b0f9e12c467f898719d626140ef82bb009e26246bd801f056e015c6b48569003a00e43a482090a06187468a8d170212327440781c3004e177411d803b01221674271802880772604004800f19fe261c021803f130a021c675897b162206e457e87ad170a012201cc009020e001c0088981001e33ac608804300361f3c0ef804f1af6007c02b8be7070e12c415d8d690ad200744c48cff130e00fc4c2808703f609546c48d8b0c2a108446e85e910b21cdc68485470f2200e40048007001e004408380611302007c02b804f1af635a40218be7070e262c608801b0f9e12c467581df057615a412a8d891312362c2108615062e33fc0fd898710b21cdc684879d0c3a327401387cd0462237415b845b007e2614043838d01221674086875509c611a407c820480732c440dc8afd0f5a231a013c98100c2007c4c381ad1316013c4c48153007e2614043838d007600e430c88290bfa1e5c4bd859f0152050c2f88030803f00240078011000e041c006804f1af6010c5f383871822006c3e784b119d6077c15d87ed19fe261c4c2898303da12843a48d09075a07ec39b8d151a2e0424409851d04aa35a405f82a5170a00a44bd83f115fa009a00ec10719fe006400f801d0bba1f340f34057809e26244c5827905620e2c40c40538bd60cba028c1390c96037a027c0f3130e0136199831a808f01840a98688808b003c083898305ce326c30786b70f9e0cf40234043930e0c1a01fc98b007e010c0228986808f002400381070f76151c16a874904160752022c98100c202b44bd885f0a2618643fb897d00021e242e44043930e262419980f3063500fe4c080ad12f61c2c3ea403793020e4405486190f9a18c4040810d0ce2198423486368063260430c875b06cd00be4c0870b0efa073a013c1071302004400780070e920eb44c1850f16221c2c289885f098235ec0fd81ad004e013c2188199028e04bc3c88be70cbe12cc1ba87410bb100a64c08d151a2e067c4be8087071a23a4011821f09a100960fd878d0e6e13f40a440219302041c0048be71ad225f42658b8512f606c4589898502ce008c4488c9d15fa149430e80510119006e00787a30172098c0574011843a0182007cbd1001b001c02e40099962001e4c28061001a25f40038451001202d44c0870b0c8e02b44e18087130e133c15c851309090036030800708a2002405a89810e1613b2004c061000e11444c08985071a021c004861907e200ac11f8508801301844c08985007e261c1c68087000e1144385897d006e08e424f80b10af2144c2424007930a261c030800f1302001c5cc802517a2087414b801b004225f45c280ab0996069404185930a66201c18380730ac601840838981005202d467f8009001e00945e88021170a006c003897d010630445cc8297034a1c5c10e80ab099614cc2c988070aaa0034385877d07e2021c008838d1ad200bc2ee80570ad20b4c284847b047e20a467581190a061d240ea87371a121a1c64e8c9b05ba1a2c0e781930eb100be4c0800d003600bc11f85fc805f018408380091302003c012821719fe00345e88021170a006c003897d010630445cc8297034a1c5c10e80ab099614cc2c988070aaa0fc404380111ad21154169850908f633ac36581f5023203840e682bb0cee15a44c18c9b11d21a1c1fd83211a12155c07b40299302006c006870b05510086030801b1302003c4c58021002200343858789055201842e48025010e0e342bc85b103ca10f419880790aba07ac06882d2803701844c0800f004a0084008838d1316003430c897d0f12006c2bc85b109020cea00dc0611316260430c897d00360044006870b005210f4005806113162604010861912fa1e2400885c905860034385801b005212e423081e50936024c28984c2805302cc03584c48043003c4c4898706660c6a008c987001e00444c4833306350046008800f130e0ccc18d401180c2262c160828d079e11640098011071a260400680070e16002441c80210956021c01480611302003c4c58021051a0f3c41c82c30646098422c800d004a08e4043838d05a611ec2ef81d7013607ac036853d01be235c0c684c6805325f430c84df10520114021817f089a05f409484c6804b035c1694021801e0a84030898b079e0a3441c8021001e021c11c80250ee2026c0a7402593160c8c4c0800d0e16003c16183cf04c202d401084590002261c11c8087071a07ac09f82d305be133c026847b0bbe15640eb806d053e06340694021816a25f44c0800d0e161864154400f801e03cc4c48981001a041407380670e1600944c0800d020a039c03380210b72133c4c38559053e0184083898b001203cc4c482c11936001c5cc800f015a2c4433586d518220acc4c080210c32)) (q (ReplayFast.packedGroup 6 0x30440058013004e058c5cc82970f461f3c03987bb05aa2f9c1c384b103be0aec3a483ad19fe151c68480ab000a261c4c28087071a262c00e8981002625f401f89850c62224401180371305007600e80f3005a35ec0fd8d6900421cdc247843902d600a415e401d802200244c0800d001e001c0838ceb008630440058013004e058c5cc82970f461f3c03987bb05aa2f9c1c384b103be0aec3a483ad19fe261c4c2801f1ad200740068061130200240838011001e001c0028279087a261c4c5800b05a62274452804317ce0e1c5cc82970f4630443e784b119d6004c013816303be0aec4be84cb0c3201cc5c289850122072c16481b1071a173421c82750ac20af430f833305ce00944c0800d00c21c2c3be86190c4a261404383910a1e17f4149823f0faa0b4c345802b08f605ac43c402595fa35ec0e48234803b260c218801c803f041c003801100122604006800f130e002c67580431822004c013816317320a5c3d187cf00e61eec16a8be7070e12c40ef82bb0e920eb412a8d7b0099004e008800f0012001c0838061001a010c5f3838700162e6414b87a318221f3c2588cff007e2614043838d19d608e405f81f91ad204f4009816303be0aec2b4801f0e9200c40048007001e00440068107003e1d244c280bf1ad2010c5f3838700162e6414b87a318221f3c2588ceb027a004c0b181df057615a41c6803f010e08e40fc803d05461f3401282568063128468481d50e6e04242ee87cd026a00e4016c0f304ad007e0078007001233ac021800b17320a5c3d18c110f9e262c4c2813d0026058c0ef87ed071a00fc043823903f233fc4c381ed0a06082401e87ad1a2a345c2ee85570c3a057c409823b026a142c64e81150686065427a40139302002c5cc81a50e5e125c5c38b13054e056c267400580c2003408380070012003c4c0804300162e6414b87a318221f3c67f8987007e2614043838d19d6007c11c846b03f2177400987490a061f6c0ef803d02c60a8c0024013801a01840088107001e001c0098d6919d6010c5f3838700162e6414b87a318221f3c2588cff130a021c00f823908d60e3401f81f90bba21242b4813d004a35ec12a81d50c9a1f3439b8699044a34240b1803d094100160d28004803f041c0038011001a0024007898119d6002c4be8619170a020c0218b99052e1e8c60887cf00e61eec16a8be7070e12c40ef82bb0e920eb467f85471a12132c0558027004a35ec0098d6904d6261c01f8255008a007c4488036804b261c079804c802701840068009000e00440078981020e262c4c2809100260b240218be7070e002c5cc82970f4630443e784b119fe261c6758279091e02fc1e482d103ca009c03981630f760b540ef874905760eb400d898308620e6c00ec02900bd006e4c0801b130e0ccc1148619007e2614043838d0066173413a80750e861d6c13885608037001c0088009001a003c4c0810719d6010c608800b130a02fc013816317320a5c3d187cf00e61eec16a8be7070e12c40ef82bb0e920eb467f85471a121864055898b130e00fc043838d1af60084019827510521ab403a832f01b61cdc347866d10b1004e0038011001a26040078009020e01840218be7070e002c5cc82970f4630443e784b1130a021c1c6898b19d6004c255848f017e0f241e580c10266009c03980ab0432058c3dd82d5083a1fb43a4833f075a006c030800d130a123c060813313160f2c116806100222604006800f020e001c004800b11f2261c1998ceb008630444c280bf004e058c5cc82970f461f3c03987bb05aa1fb45f383870962086420e833f0e920eb44be848f131633fc01f8087071a0e6c12f885900be10c43d2843904ea327411181ad006202a200dcd7b095a008415b843904ea0c4c2db82228027262c4c380250022003c030800d0012001c08389811ad2010c5f3838700162e6414b87a318221f3c258898b19fe261c67581a502c6077c15d85690026000c00d8009001e00440308107001a26040038d6900862f9c1c3800b17320a5c3d18c110f9e12c467581a502c6077c15d8569131633fc4c3833311f2097c26885030e92046c0ea87890e6e01cc33f401b931235ec3c480730f76151c16a8d090e92007a009c9810012001c0078011020e00340308d6900862f9c1c3800b17320a5c3d18c110f9e12c467581a502c6077c15d856913162614009801b04721e240988d79003a0212009c0610026262c4c48d7b0f1200440048107001e001c006898100c2002c0218b9900e633ac67f8d69182206940b185471a120a5c3d187cf0f760b543a4878d17ce0e1c25881df057615a429f83190a6a10c430c8985012200fc043801d04aa0a0c0b98036804b01dc4be4021800e0044083800f19fe010c5f38052803f041c6b480248037003c008800d0012001c0838981001623e46b4804317ce0e1c5cc82970f4630443e784b119d606940b181df057615a467f898700e61eec2a382d51a121d240ea87371a2a345c2ab8813101e074c010400b8022003c0068107000e0184021898b1822007c0b18be7070e006c3e784b1130e00fc4c28087071a33ac0138239017e35a401a89830fb606b415d85690076092c01684c10092003c00380610016262c0218c11003e058c013803b0d4e092c4c28091006a260c0b78987007e0e34260898908b6) (q (ReplayFast.packedGroup 4 0x1422000c107000e00340088981001e0024675804300162e640018b110cd625ec4c28c1102c60a5c3d18be70bae201c00280730f760b541c384b103be0aec3a483ad12fa0fc457e84cb170a33fc4c3803f010e0e34015868b000208b41a487e90025000600680090022003c4c08061000e041c4c28087007e000c4bd800b008600144be83f10d1600546758b99162219ac6088163052e1e8c5f385d7100e01cc3dd82d5070e12c40ef82bb0e920eb467f85471a12144c385898710be00bc0338c9d00021d1c21e81bd03060a4402040159302000c4bd800512fa1c2c27640139ad2012a002c981130e000c4bd885f007e2614043838d047200f402887ac80070044006800f000e002403081071302010c0058b99052e1e8c4c58cff130e2f9c1c3803f130a021c1c68ceb012230443e784b1000a072c164801312fa009c039861902c61eec2a381df05aa342415d8749075a00740018015002e0064087801f01521194363872103b214b4386816b0b36165c00d81710d1e35a4038873703a9007e0088009001a003c0038981020e33ac0218c110016004c013816317320a5c3d187cf00e61eec16a8be7070e12c40ef82bb0e920eb44be84cb015609ac67f8987130a260c21880290116011200ec007002200244c0800d001e041c0308ceb0086) (ReplayFast.packedGroup 2 0x240038011001e26040068107130e002c001897b0a26217c0008983077635ec0218be7070e2e6414b87a3162219ac2eb8807096233ac3ed82bb193618041738cff130a30440b181ed094218743a48d09075a07ec39b852b1a2a345c08480ab1026147405f807a80032604001897b000a25f430c8001047e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400042000148000000480000000000008000000084000000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400042000148000000480000000000008000000084000000420000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400042000148000000480000000000008000000084000000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 86, 91, 123, 175, 178, 207, 210, 212, 229, 234, 250] 0x400042000148000000480000000000008000000084000000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
