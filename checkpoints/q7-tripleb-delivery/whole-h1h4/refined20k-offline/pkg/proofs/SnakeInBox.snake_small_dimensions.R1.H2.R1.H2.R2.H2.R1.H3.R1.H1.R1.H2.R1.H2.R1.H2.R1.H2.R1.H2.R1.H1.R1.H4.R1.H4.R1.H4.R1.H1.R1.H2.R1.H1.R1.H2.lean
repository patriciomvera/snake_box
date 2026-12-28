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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c63d58a090f5111ae3a687f488d3260c3c48a350f0d0a0e6ee82831bbd119e4c388510ff911963d887b31331118e4be863d143e18ea228c93512722662226c7470f41108e3fe898684432fec1108bfc880f054c22d81a887f31ccc49288a887ef1c2c36d43f3850612a2049c09312fe15844c343f1877e10ba158c2b1055609321f4c25307761d043d443af857a0eba0f3c7f503ce1fea1f3c97f127e1ae21f2c15307f50f6e4c6892b12190f664bf814704210f5e343868d07610f564c3893b0fe90f0643f8881049d0eee3da87af04a50ee649d898c8763200c1d843b79056208c4cc43b583d21f8c1d8c80704a50ebe15a824c8753024410343a7821a043c12843a19276261a1cfc97f0422275c106439b812225fc49f898683d31f7c0f487e287330c9c191824c872b0bf41818250871f37f470642a5854a317a1c3c2a518b90de61528c5a86eb0a9462c4373854a315a14ac29516e90db614a8b7286d30a545b84365852a2dba1b0c29516d90a6614c8b6686bf0a645b2435d85322d8a1acc29916c10d5614c8b5e85370a6c5a4435385362d1a1a8c29b16890d3e14d8b42869b0a6c5a0434780162ce21a1c2cf15c50ce61678ae0866f0b3c56f4335859e2b72198c17f15810a9e1538ab086570a9c55742bf857e2a8a16cc2bf15410a7654982d9053a2a12192c2d915010a464bb829084fb25cc13e427b92e609ea187c04101a90b4e33685f50c850b36081897a854b314c0008c54831f063c32242a393060b8c01782ea853f157c4c3429b967a096c59f429996b62d740aac6090c1625fc0aa8988852f2d2c4e88b4c852b2da412f8b6a81eb2ca459389c915f9038e58880e31625002e0058b2316222c4c14a800b05420b3c59180f515a62b8c57a800b059e05fc59180f5164a2c245858afd15e22b841878ad0852b2b9c4e38ae881eb2c4c5888ac9137e2b2a005c32501ea0b3c57282a115ae0b3456382a7156e0a6414b829b053e0a8c14a800b1c163824523400b8016295214ac29514c50a8e1518a6c853f0a7c53d429b85362a2a14bc29715350a661528aa881eb0b3c150817f054e0afc57c8afb15ce2ba45718ad315aa2b245658ac315622a8c07a829d05322a0c5428a7f14e6060c53840f595262a3454780f505a50c9616782a102fe2c345878afd061a2bd45718ad5061f2b0455c89b915750c3657e8ae7138a2ba216cc2d914de095453842d9853229ca169c5b512f50b3e56c825d15b50a860bf82cd158905fe16782d305420a7414c8a95152e2a3c5418a8514fe29cc0bf8a7085a70afc55242cf854e2aca166c2cd057e0a9455342cd854e2ad215fca9d00062a7a153caab04b22ab2152c29705422a6214bc29b052e2a2214dc29f053629e214fc2a3053e29aa151c2a3054a38247038a44854b002c52942a3852a2982150c297053a2a1a14bc29b052e29da14dc29f053629a214fc29f0542381c7028a428543002c528429f852a297a14ec297053229d214bc29b052e299a14dc29b053a38147018a40853b002c527429b852a297214cc29714ca0a6414d8e011bfe28f214dc00b14950a6614a8a58852f0a5c14c8e031c0228fa14cc00b14990a5e52d829592ee295a005c9731491002600489ff00150a1600489fd00150a0e00489fb001509e600489f9001509de00489f70015001e00489e30015001600289a9000d097e00289a7000d097600289a5000d000e00289a3000d000600089a10005096e000899f00050966000899d00050956000899b0005094e4bc8975132909464bb89731325093e4ba8979132109364b98977131d08ee005896f001108160058969001108060058965001107fe0058963001107f64ad800a83f7253c00541ed90de002a0f4c75b000d079e3aa800683cb1d4c00341e38e3e000a0ecc7170015075e309800683ab183400341d38aea001a0e8c56f000d07262b58006838b15a400341c18ace001a0dfc533000506ee2978002836b14b400141b18a4e001a0d1c525000d06762908006832b147c003418b8a32001a0c1c4df000505fe26e800282cf001c26d800482cb001c26c800482c7001c26a800482c3001c269800482bf001c268800482bb000c267800082b7000c266800082b3000c265800082af000c26480008283000c2638000827f000c2628000827b0024260800a8253002425f800a822f002425e800a8217002425d800a81fb002425c800a81f7129400440f188d60022076c3b7001103ae153800481cb0a9400240cb85460012061c2a10009030614f8004817b0a7400240a585360012051c2970009028614a8004813f097c000409d84ba000204dc25b0001026612c8000812f059c002409582ca0012045c161000901f60ae800480eb056c002407382b20012038c157000901b6052800480d7028c002406981420012033c09f0009019604e800480c7026c00240618132001202fc0970009017604a8004809b01d4000404b80e60002024c0710001011e0368004808b01ac002404380d20012017c067000900ae031800480530184002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x143b246578dba260232ac6d91301193e3fe89868c931ffc4c3464380020982295c0030a55190613b88708c7f1e444c1463d8f1e260a31dc25b02550ef613b83bc8c73096403b42e385c6260a31bc25500590b8617089828553001415443fd87fa2622202c4051311100e2018988880310044c4416984be05a231ac27908d9067e0cf897c8bd306644be406f800601ba217c42f1315095e12d85e88417082c4bf420d841a25fa104c20912fd001e0038256841f083c4bf42eb85d6260a174c2e913050b9617289828c6719044be462d8c8625f2315c63d12f918a63c489828c430a144ae46158f1a260a309c7fb130d18463fa89868c1f243c4c6460d92262632305c90b1319182636f89808c0f24544c6460592222632301c90d13190406080897a81ff03fc4bd45c78b8e25ea2eac2590a71172e2e5897a8b8317044bd45c98b9225ea2e1c5c312f51716370898089f717144bd43518db6260215fc6d7130101062098419132d00fe020803f130613ec4be40af86a202bc5988b3316522c9c07a811516222c5c58082bf066f2b9c05a8ae8815f0cdc58886030baa02bc15f8b0315d60cd42b6857106560b642bb832514fa26bc53f4603866e2c442ea8afd16020afc057cae7015e2ba2263cd15098e345a2ffc9810db2288c36e4197832e25f22fdc2c1058e0932147c28f051a0f544c445ef817202dc12645e7930e1d341ea45e5975619d45d6440787960932023c0470052101a082c10512f51786056811301ad177602282508bb7262c4f8842e8aef15dc5484337866e2c6a2b9c5731ba5175e2b98dd08bab0cdc58e45718ae22af22b6c56d159917464c1803b008e0b92292c219042e260c12882710a4a0baa2dfc733107e1f7a2dec1f513a607e22ddc391072e260c2dcc7330fcd0c166628305198d15a612c83270ad116de5fd86c517f916d668a88091a2d16ce4c182e3017a0b922d8c399071a0e0a2d5c683038e094c2d1c00504a1167661c8299186d164e6048c0b17f62ff45f789e117cd162e66287b7198d0b9e173898289cb03544e080d288bb1c2c36b43ff8b1a1b5a1a3c6e90db10ce647d845d13110cc64c1831185d626b4173430d924624744cc42cf900a20044cc42a181ba26b406c429b92fe085410742998e1e260214bc55d0b810a5607084d282ff0ffc4c4413b84aa1392070c13b0bf625f205dccc50622331a005c2970b160a5414c82a716b20a6c19c8331001605fc15082cf16722c9c59d8ae7061a03845738b2701762ae2070cac115aa0d1c5748ae716522c9c5648acb01c216c44bd434795c62b445708af71612038c58f433186622bc41a380f516090ce61a380f506722c24590800b1675162e0ba8b82852f2e5c5ca858b170a0a5c5c3458b854e2d541af836d06a705d45c042a786a6162c19b8b21054e0ce4585458b966e0cdc58d8b1116262cd459489cb164d0cde1538b07160a0c3415fc29d15d90a9e14e833115e50a7619b858b0b260a9c15f85770539164e2b88abe8b1715b45674577951a14545474575988a001c623448d98fe001464042bb991a123464682bb191d12364c1876d191d0eb6246897b1a8a0eb46a3448d9a8a12346a34447888e369c4758da4888f260c2238da511da369a223c97d1b4a111c6d345739b9e120c6e643439bda0a146f740099bea00246fb433986622bdc1a1856d05422b4a198c3390ae615c419845738ada2b422b8cab901122aea0bacb7702ea2ddc4c0862116f105d64be8b7902ea262a2b7c98718e21d3c6394207840e25fa2b6cac901262b2a2b5ccbf19a633546628cc7197227cc658456980fe01da2b3c25304ba09422b2c4f30c89158e41d88391331158600082b30ac1157e3dc855e8ac309ac130455f8f7a094a2adc5430a710c7e18f87b7130514de6c484171b15075633081d50cc514d6190831704a114ce485898c842308444bf45318e161702297c63f12f914b63108980890724a4241898c8a5325ec2e281c50a4f174412945259306085410b821b04a20c4c27e89968a47072c0e6824c8a430e9c01c80d68a3f249443989148a3b10cc21e89968a371bac37486ef12fa00f406b4519937607da28bc217026a07e2281c0d901be1bc4280c03d12f913fe1d382510072037a27ec98308660c5417544f5839a01da278c217039604b40fc41fd815a25ea0f6c40d081e09420ecc1ed03b207f44cc44e38f8a1f2c12944e18e6620a449287de89bf1f8c51787e4838b25ec2e281c50b8113761ca82e489b7085c10744d98432094226bc08701a913566c488cd1b15134e0f989b503ed134642688571331089e5fd822717f9133e347868d133113363b7824e898b260437884c48997260438486dc8993262422c842e898f204c4078252898b260430c85790e161b6a261c7f9130d13062ce85cc897f2ec45e344bd97f608745fe44bb90be261a25cc859104112de50385ca896b1ffc50787f8820f041c4bd44b39302186437044a98ffe28443fe44a79b7209e46dd44a5930e1d3449d87f4821325ec1258108894704244bd429f84a61cb43f3410392f626f4081409381260a7c4bd44a199ce33ea24acd5104ee354a249cdd909250a0e1418de289270a0c6f0448d90ca261a244c5c7140a1722235c93b08d512162bb853888f71864381866f0ccd11ce3378673133110466c484111b15) (ReplayFast.packedGroup 6 0x94a22ac45513111e1e5ec8bee8efb15142ea477b8bf2229a3b7c5490fd11156204845508051d964bd885f0ec91db64c383b104a61d04324476592f6157428985c08b97172c50784fa853f0ed41d88549053d1d8e1d882530e5a1f923b0c97b0b9e154c2e3475f8e6624cc3ef475d8ab217523a8c6f10ea11d6e3e087bf133116fe49985be8eb302c4059824c8eaf260c220803d05c51d5610589d504191d4e37487518c321b8a0cfc97d0bd2273c0cf4127867211643d04125824e04944cb474b8c4e0afa3a2c2bf1442195a3a1c97d088204e43a18173032d1d0e4be8441027209ac39e819689db13b409d473f8c4a188c127473d82e2093239dc61f0c3a093a39cc4ef0275053e0a7863a82d704c40b5863a8e6b0b944f382e88e5f08f44cb472b849a148c09547238a9e14e21e6c3d3079a249c301472192fa06bc01d8198890312042418602880f0adc059871087930f2420344d78472135a382c7050dce197a38fc2690c851c7601880b302da18da136c26d0c851c6e14c82be8487090c32b41ab835606bc1284719930609d422282e28e2f01ec23e471592fa08e409881968e2300cc0bc86368e1f16142ea470185920b2c12646ff90f621f412746fb90f61d1c32e46f790521f7a377c9810c321ba430446e1930218942c882be8dbf03744db80d68dbb10e4157842e8d2f0474349c08301b11a3e1b98d0a8d1b33bc685468999de3412343cccb19bd19ae15d8cb48cd3328465a4575994232ea246c575091916ae6008c168b3b300460e4577890a2faa2b9cbd517d515be5ea8bf086c30d845e3417582ea2e8a2b3cb8b174515060ba8b9c8a432e2c5ce437386e61a4c678437386ba1a3c670435d866a16746664335857615bc65b42bb85760cd41ae837318d10aee15d8ca2866b12c419a868d185d12c625386891831129e24f86871805127e242866b17d91216242866917ad12161b0857717910d861aa836117650d560ba8355173d05d61a6817517190d1e4c0816f02f60d1c4be42b1803a006c0568520805b003c006825500ae0ac4016432186421eec3e183170acd0ece33d81c30b550e3e4c086250e16162436b435f8a8209642ac8484850b1bec142883b11de24c44ae429387660a4a140c49f050109fe258827e853b0a741af4325853a2c5c19284a7165d0d3614e834d071e2c622b8c5710ae5111e22386968db715c434b46d99b0e365a36acd851b2d1b4e6c38d948da336146ca46cf9ace35da361cd671ae91af669a83868d77344c69346b99a22349a35bcd131a491abe6888d248d5b339c67e46ab9982335a354ccc319ad1a9e6618cd88d4b0dd465642a598460a92351cc2505491a865fc8c0c8d3f2fdc606469d97f2303a34dcbcf17c1002e0058bbe86db002c5de435f962e0d3214ec35f053a2bba1afcaeb160500266f2800886a737946f440af815e2e9a195c0af1749002e057800b17510a9e1958b8e815f1a6c1a9836d06be02bc1538b568d370cac5c9469986562e42004cde700110a0e6ed82828ae7372c2b946979b9215ca2ebcdc70bad1a566e285d6888f368c22345719b42111a2b6cd9d0ae112566cd856c870f350c1c343799a820de21d6cd3f092a0eb46a54495892a355a349ccdd0d1f33242ceccb30adf0aec64f437598de0dd21b4cc6d06d10d966358364891b319c1ae42bb86e60aec2468c650ade31d2246c48d19050aee15d8c90854b30d4152435998660d621a7cc31069d15d6616833486e71a341b985751856167461d45758aea3122346cc150d132ffc343cbe90cd72f4c334cbc50aef2ebc1b0cb9b06ab05d45c4434d965a0c920bac4a702ea0d841aa8b4f16560d320bac17516f5129e58a838f95d62bfa16cca7f05b10d0e53e82d880130e3c00483431be500260048dfa871f0e3c25383431be1129e0048df8888f129c6db84471b59129e2538dc08ae315c46da84471b5515c62538dbe8adb15b46d984471b5115b62538dbc870f0e1c1d68d4e870f12546ad437986f20eb46a64379892a35621bac37506f215bc63e4379891a322a1bac2bb19310da61b483750ade31ea1bac48d19110da615d8c9686cb0d941b4856f18f10da62468c8686cb0aec64a435d86ba0d942b78c7686cb1234642435d8576324a152c2a506ba1674621435d8aea31421acc38706b2167462043598aea313a1a7c379069e167461f434f8aea313219ac375066a167461e43358aea312a195c32b06d202bc5a9835c865705d45bf4325864a0d941ac834f16a10c960ba8b7c85b30cd42b6857106560b64192857687a70f4c43c89888ccf36bc19c8db08cc321f42f982568b7734ec1c98d38892321844c3447f88fe124448844f584b2024427a412b84b605dc0a6812a8acb0e342dd455b871a24942dd453984b214fc29c407784b201ec03b43ff93021c2c1ff451f92fa19c42b240a984b202a404880768a3309642ad44db842e04d428c851688fb096427a43c38a3e26320a3c97f028e136a130c00104d60f0c130446d84b212121f2c93b131224fc4a083e512fd0b4e169897c88a72634493887b12190c2633d81c316522c9c2ec811d0b55066e229827908260c24236419992fa06644e6819a820f26344fa847c8207040c08341e783ce261a32fc6db1301029e12e80a687f70fec4c446458c8a25f232ec0010e41196e13c89048cb3))) (q (ReplayFast.packedGroup 6 0x215c2b6492d925a188217cc2f919610c7e662831f198d0c6e6638cc5063624be2c58982925333144f98cc69247260430c87070c111de64c5844112451dc664e8779193513363b884cc9247189c21747a590b2144c3d2491f92f621642e0491d90b220b4410491393020afc50a860892232624207814b0f911e2e3c5811b024207b21b3cd1506ce345a487c97f17ca16dc485cbef1809143e57e850e844f00dc0d781a08443089c11089968f730e9c3dc44d9842e1362484c03d0472034a483c3fb014a100a083c98d0932073c083490580660b8a020c111022601041d347d3886e1f4a2c9cc0b0b262f945f74489891225ea1e1c93b0785186e288861b09d604ea481c41d132d0fde11f83f713011b2e5fd86cb17f90b9e4c182e713ca0b92480c98308721372292c5250872260a017c02f008a034a2e8c5b30ba2094247fc8a31ae123ee04384e08a8f151c12948f99312116c1fd48f79312116c20148cd883e23344c448f58b22163c12746f7810e022437b410181fe2704080414f82ee053a458c9810b2222c2478c0e1114d239604480da91c7016c16648b182ae04fc45889808a4b14944c1405180a2040a29cc92510e622aa0e0c1c10a7123464be844111a12366405800304a1149639a80390a4922c6374873b0ca922ae4558a191161234601e819689bb260c15784dc919f18644be4311807220d2060c0c101960c42105c97f041e26f410548cb847207c2464c983073a1d5a463c52d085d23164c086e90bfd1bd637a86f10072034a461c98105321d12460c03904a122ee45d8980917f1cfc15f48bd90e624ec48b48bb8e0e1bba45cc2cd00be03fa45bccb1199e33442c58c9d0cd1161e2c3875c916b263444b8604838f035403280d683872eac5d681c3038e0942293c5cf0a4d22be4c1827508720b8a456c19700fa17a23fcc51309f51fde0888113132d051609681450c751d4e38587528a1f03d41a681bb16210ba62c4861f0a1e1ce2170c98305c227bc17443f78b1a0fda3d6c25f04a51af649587f88d331fdc3f046679302160c2ff45c58af217122b8c6670ae116ee2dd86bc892b199c24a43ad8b760eb2246c7ad0d310b663c8848c85771eb43c882d9057632ea1b2c79106c9129e3d682d9094e30721b4c79106d11a963c886a486571eb419542a78f5a0a9a0bac2d90f5a05d2057c7ad015d0dce16c87910f5a0dcc68243358f5a1e4416c83348cd70b643d687910cd515de3d682d90aed127e3d682d9093d0d7616c87ad0f220d7466f454185b21eb42a044b18f5a0b64258481785b21eb42538c1686c31eb416c836086ab1eb416c8354869b1eb416c834c81eb1eb416c80f4890b1eb416c848517e11a6e005869a8d1f1eb43c882d90d1d1b6e33386da888f199c223456d8cce15b2367c8170d9d1b0e40b86c286f316ec1bc43878b7634dc1c348a5902e358a451c8171ac922862be857f049d226e087803701b922660a8863a88bb11744c048978f5e261a44ac98902a6083a392c24f0e4a1f7a437c4bd1811147e4be851f09e619c443746cb8d9a1b2c1294891908e0ef44cb487981b626ac06c47498e92197243bc7e1145a1f8a43ac97b015a0412438c97d0c8a21be50c852e864333141908cc690db0e4401980d490d72fec1198bfc90d3260c181803905d1219e15982b9049921964c6893f0c15218e2aa84c290c32ca42e98b2690b7046c08c851c8daf2604265870914421b5a1b6c6ff06da093a42bcd911b2613546bd8d7e90a736244058d8a909b0b643d683550bca12fa425c84705c9212611c80d4908f0bfc1808996908b1dd4421c8511041153639b834b0a9a1f7a41bc08701121f7a41ac0d7136a036a3e3c7c7130d20c64c5844102de10ba415c081043207e2413c03d073a135a412c3051972326c652482385061a542498814903f1d9c3b5824e90272334210898886db249439488a880171eb41b6881f17322074409800a903f0cac005481d83662e1240bc98b1aba0f4c6af47ad969603845a646678cce262a2ddc5bb0f5a260a40acdeb0011204e15380ae902317945c3480f88b20fea406c97d006210ec09c81969017237c46e825283772ca408a8b26830706ec0c1824e8fff015c3fec0310c6d1fee2e3818b0b811fe639b854b0fbd1fde50587e68a5325ec12985090a5111b62ab846c8feb25f447485f908c51fce14686428c7f00d431b436781d60d9c128463d8c7a18fa185c30b04a11f664be866d0bea0b4c50186448c73023431c47d38862265a1a1c66d04a50c964c3893f0aba184214ecd091a3903d614e80f506490b661a1803f05b11f466528cb88d172eac3458bac8f9b362446f8d8a8057036401580d483672eac0d98bac8f97156412744b5896a261a3e4c98902fe27ac20147c7900e154c30947c59ada35fa3dec081045616f2364cbab0d062eb20e9cbd117b107265fd86c917f907060e481c10fc507460e981d10fc51976392865c8f73023c05347a78f4a28c43d347b1975619ec5d647af927612744c447ad9a7220fc69d478b88161e2a3d5c649039218422f5c3a701ad095e2f582568c7b280c31e47998a2625ea3cbcb29164e047409182508f2b095c12747939a1a348231cc0790c711e46630873718c51e3e02c871c8f1b0eec12987410f550676315819d0c591e2e20489968f1300fc23446c18d82) (q (ReplayFast.packedGroup 6 0x1264303422f92f61c2c29441a397f608bc5fe418b8316068c331484d84ba094a0b4c14b02d1205633586868f771eec12946958d2a124a251cbc3139e128a2c9c59310291e465e189cf10991a1e66d868685772f0c4e787910575129e4e78bc3094d1ab666d86ac8943336c2504175939e05d21b9ccdb139e2f0c3c883728cd7273c5e1866a8aef273c5e18576893f273c5e1849e8a83273c2a044b1939e2f0c2584817939e2f0c40b4361939e2f0c1b04355939e0d5207ac9cf01e912fe5e184be890b2f0c4e784848d372f0c34d400b9786002c5e78be28d1f336c5e189cf0f221a3a141c5930505124e2c984929437336c6714a1997862f3250acbc31795208e66d8ce48ec30bac15180e509b11d7e339865a8d8320f43af44b7896e171a35fc6bf0d8118ee01a80b88287050c31d452992f615e442f87610a510d764c183910ead0cd65e18cdb139e0cd434386c506b9111e2c984471045284e25e8be494231d0412e880a941f301c5e885728b3b16741a74a0b931a249c3014197888a065a504c6051472182a503c97b10b21fe24e5c733139528164b3898c8d8b24a46584593930e164c4c48dd5128a375a2c9cdd5093a375a119cbf50b250896362822512fd08be119822f04a121be4bf8be717e621ba501c4d90b79280641f89828087010c1284337866e27fe1c889d493fb1c2c30449fb8bde25ea01dc03b06060b9a4fcc03b09b927de47f8d8093e71dcc3ba824e93df0edc3f34905873a24124f3c39d0c351cf60b9873c89b7136c4f349ed8cd227ae2d582d89203260c1288039120127a613a82ea8c3700e417645818b021dd430d49e789b2094404281f893cb2fec1118bfc93c72f4425e8bd91215278609c89dd847220aa4ecc9f1070527561d580ad0705274e4e7897b162606ec1aa49d1826604aa287c4d904210d364e7834d0a1d273e57380b515d127365ed8bef11d521864528cbc84570e541158846869b0d3407a88611625272e41487e69393022404387e0938f260437585fe8a6b331429a8cc6938b0d3c6028c1a923b33143d68cc6869f1e441a742d98f220b621acc79106b11a8e3c886a2854b1e4415243358f220cd2335c7910cd50d763c8835c8bd722b42f5457b8af62472330c57b1066208205cc0b900aa18da300c6010cc127064c0862307fd26fe4c583bf137b10ec21749bb89f225f24dcc5b51a01074e60485930b6e074a3a0c8cd102609421e9c3d31315199628586648d232eac3488bac8953261c3a08803095126de289870b03a91f0e66287c3198d23ae25e8c0491b30c2c21c88a68ecb204c46c41d7833a075c31647138eca1c4c4bd44438eea14443d0430b888623ac4c140bb998a331c05d830a936b249445e49b38c8a280c316476382c605943b149b18f8e1db24d7c6e70de626624d6c99f052920be41788290ead26ae002825291b3233446c49a98102037a4d3c989101e1164064c0750809031606280c905c5151e2ac85c0876b151c1da47b981021ee2451c8031145203e4078988934b11044be49a380d208324d0c98902a623e24cfc21b042a265a4cec08f00c1266e4bf82170296082a4cac6e50e061822271ccc509c6331a4c9c10d12791f563ea85d48f2330a411f8c26815f1e4405785df174102be0578bb88bbf2eac5d689dd173113b62bf84ec8bb317642ef82529323072c1e88898931f021c11c898583e225e64ef81ee92ef0a243214975930610e413582e2814f05cc3ff4067873a00f427240658b0a1624127405d80ca019c02e80a692e734346c08d2112aa23fa4b8cb870ace25f45da8bb703662e6429047e38fc621dc1c9c393130525be2bc86e292db347468f85b51a021a224a3c97d0cda17dc316474f8e9e261a451c7310d311a865fd822f17f91a76350869d17f62ff45f98be713c22f92425c8291041041e2418925020d1b3e05a8654866f2c4419b80f48d87260c28e884a8b7716ec3674387870e1b3a1b2c3870d850d3e1a7836486570cac5dc4791815e2eea367c8a30d9d0eb64518d7286eb0eb468c8d2e86d30da43c88375195d22d61b48caa914b0da465443ad875a22921bccd3306f1063e01f818e893b261c4a3849d12fd225624c88b48b8b260438585c48f5f24fc4bf893b0f5e22523ffc0ab0ffd1d263b38748921b151438747058e0a26023f9c98d124a21cc48646dd8dba262a388c2bd0e210b0616087f2928701544a140c18182260a3d6c7bb0a6a1f0c3d649039b12362c29b8902829f0f440a747458e8a260239ac735130509ee39b827a8acf12342b3410592f6023c082496b8e521fa24b4c93b0c0d259e495860492cb24fc3024963879e25861e8824c92bf24944c6495d8dfe183a4adc13912f925662c187070ea112a6254898692af1ccc4c147f3879e1fca4aacd3106f1254e24e860692a300cc06d494f807e13ac06d494d930e24fc309494b89f200fc17146658ce2199212bc5fd04ad25262dd86c2928702ac0b687fc928313544c444a386aa0d8425f81b3173107d64c385b480c325ec08289b30945017602e806103e924f604082a084fb1cdc13e49379a3a24c64528d2d07591d563aa897e80cf019c03681f480cb019403481f4868719c41a141d783ae094a3dcc021003e006426c87b890af008400f87968a4f149c2e648159ad235b46c186d90db60a0c40a84930d2a) (ReplayFast.packedGroup 6 0x6dc0d441779312054c22f8723130623a44c68737153a180c302823f0dce21ec43e83e5112e114403280990f9209e446b871b04fa229c140863108961124217817902ee2a7c291875900f61ebc01584d892431cdc2578ab30c5d0f0e1e1898c8e47030c0508ab48c5f260c474898d124a1fcc54e86030c0a262443d887d112e054c03287c908d223a427b84ef0c5e093c4538723101518864908620956f026454f4ab59312054c2004ab3930e12bc4c6897f127e24943024ab18de215e432f405384a20e5402982fa955f2bf43c849bd82de26f23f2c29f07621f9254fc179153d18f6185842e846318f44c1422d846208b41284aad882a2ab2078c0f1155b106c1244aab9546207452e4aa982260ef2553cd990ad905260a481a8899f133c297405d81020172552c23f0de20352485cbd912162912551c5670bca297214bc709052d296e11f80d2817b25ec05e8a5a954325ec05e8a268c231d3c30840bd814202f417d499d92f604344ce492d9312052420787c8880f085c20345ef92f605e40bb824d0bde24b254fc1770499101e09b84d280b30164203487f8dd22a723a4c87f0e9128ee3028a3b0c0504164bd810d02092a7632a8a170c112a6e2c18654953330141ac4a3f914a28fa54bc03d0722035a19cc33913152a5657e89d29527334c3564a9193d616dc4114957904615dc4ab4a8f8b1632724abc5b713d518a64ab8628951b25f411c88d08e5b32c42c58a2e89c70724435867a817702ec12e84e28bc30e242f044479ad2285468686b91292111a1dac72d07691a061d88681059d1cb63968698923f22844e347998f32247a545c43b0272123c1f743098dfe180a141c97b16220c22004c283001128c63098a31098529865308980951324cc5164a75888229d2538c59d14e20d3a543c70b0c461cfc032854694eb00f453a44ed8a2213b2516c549145914fe403853f10ed1c4e05687128973163425c4a859a3a0de2541c8b519791dbe403876e8f2b1cfc3ca499182e226421aec983056e0d7235fc6bf0d652a064c086eb0ccd29a62a187de8cf3062c12946778cee19e44cc48639462218a530c0f5069a2c4c57e85c58dd6171252bc0f50a4128fe65e8a3399a62852293cbab175a1ec40e18b1307660014289885f0aa615e438585268dbf00f41c880d4824b2ca40928b268b7f209c64d40dd81ba035c36f80890b7d28365e88bd90ade29a2423c58f14fd208e5e8849f13d6284c40b47e5941a1f92351c8070c9d08ae4cf8319146508a61158229108d19ee52b8baa8c7736243b28d8a8b272eac33d8bac888f33cc31d43ad875a164c6c084111b221b6422343698d460da2152c2a506d11a9635186a486a70a94352428385060d4a356c8230d5928664118cf8942b208c67b432b86562862057c0af14310d66610835894132edc50a49cd947e2602281c23f0a051c46388897c807700ec4c14905920a260a487ca091319185e2c68752815729844c0402d815600b212bc61704ad063e070818e85d31dac17442918e9e0a422d5c9cd121d0b662d582d894ff20a4421424992f61fdc124899690eb25ec3fb887480a325ec0878050815301ec0544a1d96522c9c50e879694fb348467f8d0c850f0a1c3214a5b874e0b32496c09101fd05b615c816c80ff01fc27a4841908224b240bc81705b118ee6908d0914b505b60b6863a94ef0a6415f4a53980a16724e6ca77139928ce52984d8894f33fc684434f894e0d3a3b1ca330ec529ee25f856e8887214422145ab8aee12f42d54a798bb220d2244c55909110a7614e837892e325c450a4a1b99a2286a530c5790e12298253bca71180929d61c882ec861312fc1848bac921b00f4222839110ce0bb22abc557121929ce495898c94e316dc5f34309970e0c244be47c38f860b6250ec0050bb1088e5fd8bfd04462872537c24b01fd23ae475897e94db0eb46c047bf998a1efc66347c38bae16aa3ddccc5198e1f0c3dd48b7943624a445b4a6b99722952534c90f097a30120cbc97d007a065a533c11f0f150c2625f84a306122eaa14dc97f048a0a6a532cc1f06b1298e6c487411b152986375865694bf260c01e8a2a94bb2ed450a4a5b92aa347447f89310b2529661be8d2894af0ecc5d64a55999e286a017c02f04a1294e189899e94a3148425f4a4f848a001a4efc9df041127b625f8bda8baf12fc2b944938bae124a343c9ed0d0d29366538cb8949715cc4f54a499a12283e6678a1b19e5273e49289ce921f2f6c5f2890f17de283a523cd09126d291660d834e8f1b12fc5ed8bee888f15b4223448b8916265a258c4b105b119661d8878d04a60eec518872d0cb1290e6c48a111b151cbe11a872e8e2319b42fb863280ab0154055871084930924166402d806600b2520c08f072928fe032845c947b093c51bc559121919ae33583350d0e28d61828c9a9467283414f4a2f8cd21a1a516c80710ed28ae4c1839105c50406080897a945326344958602944f0e9c081422597f608945fe4a25811e09423adccc50eb6331a4d8c98710be26c22fac97d0cda17d43224863930e201c43144f392fa19c4279852e90432e642a08820943f144409d46c18a961b0250ec22504a1208625f88110945084610a821089a31344410446d8a8611b24e7c7330fbd19ee33d868304a5264609889908e531ca437d4663912e)))) (q (q (ReplayFast.packedGroup 6 0x25620b877b012908a626680b10706012c3aa84d90452186a177c403093a1812176c4af131a080c4c383c313120a2c22f892503ae25fc0d48059096a12ac256839102a6014c1d182ef0c0621ec032857b11d21ccc4bf8987078626240a9898d124a0fd414d8417114e17e404a82ed00721364299457b88061274302456d88be12bc4c68925130e11f22b5c45f095e26344c3892508f912d64c685230c0a0a341f2430189421aba140c8e7108109de2198301066108a617e8303045106de36b82810b1209da0d4c4af131a24940d483d30c0506a625684ab095e261c1e18989131a24940eb897f02a6117c25a897b00b60eac056824b0206044c078828d051617bc1d381a9155a06dc2018549892e1fda078c97b00b6040c0898989156a0bec0788040896b12bc4c68983096a080c22f856b10f615222b5c98d124a180a2a4c065131a261c492885f05d211f4127874f0eba15643e78422896b12bc25a4533931a18143a282990f5d133e0258382896b261c4c6892503ae25fc4c187330c3218ba23ec98d07ca1812225c16f035606a2224c0a704990a3e4c6845f10aa0f7c12c8559153e0a3c1f28604888f1bcc267443d8d161a44129442d8dd217e4316422d8a921aca114c22d04510c2655183090699109e6c58a43110e06721fec6710c650a7e495829e87f3125c20143d7935e19121d4c28b04a10cde2bc8afc80a70b0c0294309898a2bf217bc98d05bb24ac51d405d89b2017412842db927614ca16bc1cb13a10b462e48a170b850a062c286d684fb20f427c846884ef2634492830881431bc405042278de225ba101c8e90be221f41fc40538c32014a0ebc98d12c904864f9857a81f71364090899e817b26240a988f68143228432a409d84960ea2029c4af130e0f0c029408d842e075a03ec85b02421d02029c989017a2acc257898708be016411384af01f60f4c514898901f60efc1e98737095e263449288ab013a0f443ac80bd00b2093455984ad072201f40a989871b86117c291807b18222194303866317ce24d449c829b1b3212ac216842701421ebc3aa820b0532024c025808d15622bf4029874f04ee01ec39b88ab1ad20e4464e898902a6261c1bb847d05de34a440082e504fa00fc01e88a911ce238416789af040509de1c1858d10aa1c141a887fb0b8e193c37985030762178c46a8450844f25ec02d824b015a0eac55081010122089c4c68925042e092c22487af0c09089e04e896084070f5c322405393120ff40618421082e0e8c02940a18432085c26e80390142136207dc87f017a03ec135845f15661c8c02c839100fa148c1f583ed080e134c0ebc219120103ee43f84af131a24945598989095a02f402c839100fa32740a98305130e1cdc22f80fb089230442558203016a02b4058838106f61b5c5888d29066e2f9c0eb8a9f0e56038411384af13122634492849d0c09089e4d087c905361d3c217830b11b2025420e88db11ae09dc10884b5127226bc54e42118866201c404876510b622420ebc4bd17a21a6c34f8353091a02bc5ee8bf31812299445286a9131a24946b4898902a635ec4c385b519fe370c04c826907ca2ad447c8ce90c0e125c2508d9910621abc5c289491546278c5228ca50ad628542238d0d14aa348442f857512aa1f1c4f588ff0ae6360436c86db00121a542b68d911b1614dc443888311ba075c09286f1155d080e1ff82110956117c2578987131a2acc05e8059124a112407d8723131212b41c8807d02a60e0c19e827b04fe0cbc196804b044e181449f82030eaa081c10d84d9053200e455886c3024220d2113c98d124a1274302421188be12bc4c3898d124a02641f286048407091410840fb85ee117c257898d124a261c1f28604812b10f4219851d082e267c07d8295114d01f605e8ab305a201f405e82dd05ae0b6c559898902a612bc4c689870e6e117c02c84ab095a21fc22583d3013a10b41df83d110ca148c474824d0eb20fe4492825900f603842fb85f11156181c3318aa507be24d449c829b044e133c140847d0706012c10382990c1101f64bd805512f6092c02d898902a6117c05683ab02022a8417d809101322a7c12681a907a2025403e88f7040604aa23ec98909220e8c1b8841708fa0ff4049874f0c9d133e41d8620889712bc4c380bd05ba0b5c16d845f131a2494302844b07ca10bc0588ab6882f107420b8996899b2a7c217444b931a249454e8605154a0f94217807b156d11264c685230c0a02641f240bd895e263405e83d3124a180a13ec4bd17a20d3424680af17ba2fcc6048a65114a1a6c34f83530bee03844c48153130e1cdc1d583a31622240c13e8a4513c62a8c5558b8502ea089c5948b271392200c2ec43df8b1a215413c428190020ec427b84ce844f26240a9823913ba145c113825101431d0405083fc84fb35ec4c489870b6a33fc652856b197e1a9c35686af12921b4436d80090d2a15b46c88d8111fe25546908d0d142a33a417b834907fa0a5420b899e84f313344254249931a259a0bbc9311492347205ec4af130e2acc05e898d07be24941e1898902a623dc24e8604817b2acc2578987078626240a9845f095612b405e8ab3095e26344c38925078612ac4c18921107a20fc41c883b02ed02f64bd805b049602b41d58103017a044c5568ab511ee026424b85ef0492) (q (ReplayFast.packedGroup 6 0x7f44ec408584320212139c3bf04a207b41398a8a8a6325ec28685890a6118860b7897c8c1b249c306461b8f16299c08c81ec8c1f04343494085810a07ba2fdc38d13a917662ec898c8be700f44c145f18b8204542e645ef8eb221b4126451f92fa1bc430c851e8bcf25f430c89468a1f143c4bf45e3931a17660eb8a3910c9172637f898c8b8f249c30745c3924a180a2d5c983087227a2130c28d04c116764c08579138d15ee52e85e512e115b631389808ad72e644be8b850bca2942064c0c907f5154622784570fed041e4c4810704a115361ea8a4488d72144235444d90a211320f8c23f010e07c2299c39d0066139218ac82d0a9908ae10b821904560c5418e8250899f260c2208019003627e2261c98109860ffa109c1530496084a266c08310f111262fd84488987189c21744bf924e1bfc48b44b5849e1bfc2f98794890b260439f83fe88ff08e401b84e488fb160c05a884888e71c0c38682ce886f0b3c4f743d788be0f5a219c45b106110c611c84d900ba04d426944278ed2212a033c23f0dd21bac033897c83a72f644378bf503a50fe611f865487af014c4de897c86af09d41ab4393907e0e4a0b4c25109b205a21eac34d091a2e8452e8bdb090a16ac0f043d192fa18643ec43c789f223a432343c1893e29c21decbe7102d0eb64bd809114dd0e8e03d82108173093438080b8873725ec58981bb0a810e2e2c28744869f326c39642ff8aa2175217dc97d0c3211cc1eb41c3838617944be420f92fe09342918151041d01d604b80750411067e4c1838b115d010e0cf88ad00850bbe4c6893b0c150bb64be823910190b7e1df83c71312179c4c642db810e08e403342cd95fa25ec58981bb104508a66bd83ad131107861a6848d1742297429084bf141a2f4424f834f142616720a2c0b50cbd045e3a783fa821313dc43840c58d42287202cc98311d218a2029c2c3095e014c02c83d314510166257805305ee03144c484af00a6016422f810900a603143a9410992f6016c46183ab0492127449680ad12f6262445c82cd021e0e9c083c1ed05161012062c0b51312014c37484af131a016422f80c512fe054c4c38249112e0f94496890711ee1d3c146810700a6285c377410792f6016c12583a7133a040c08481ed0896124404980910006108c54f83b10c7a186416940c5895e2634029892b03ae261a05fc98d124a06a2029c619130e08a44bd83ab095e263408388c300b6016402980ad059a22e40f0893b017e08a4257898d020e25ec46183ab00b60404049898703c224ec3a684c3022e26343cf879b0e720b6c0a240bf930610e41988a2b018a0e5405f813705be25fc10b81ef08fd0b7e4c6892503ad0b6e3ea8a3a83c301644bd84af131a02b44c38989077e07844bf892503ad0b563b48a7e85370ba4127428f880e017213bc70b0ea108a6083870b0e89045e08b8986842304e446541b7826e07ba083c107095e01641df89890786261a083c0b5095e041c0db8987078607864bd83ab00b6092c45c810300b2117c4c484ad02a6084414685ef03c2176a108c989156a0bec02281ec83c310c421b898912f601443fb81ed07f106de257898d12fe261c49281d6820f16142c484af036e261c0a28107131106de25781b712fd041e4c6810703531bfc3014145931a0f0416d412b8266134a08bc74d07a903fe3d7898681f71bc454d408b82a625fa02cc1a9095e01644c3898d124a022c1e986028117263449281d7011625fa078c709044d02566c58883084d016626281a900b225ec02a84af131a24944c383c303ae26244bf8153049603c41e983d1079e181c3318523012a0932078c4af131a24944c381d712fe016404581a8812b0e6c103408b88be2634492897b00aa0f0c4c484b50496016c05683ab095a267402880ff012202544bd83ab0496016c145828d04a217bc0454095895603c2045c14504990166257898d124a01641e9860280fb08e436f4059895e2634492898703ae25fc1e1898902a6117c08b8053095e261c1e1898900fa0df4160838108be263449281d712fe06a402c84b5095612b41c8808b00fa261c2c6845f095e263449283c31312075c4bf81a900b212d41c88053012a06a4219807d0702163422f84af131a24944c383c31312075c4bf8059096a12ac25683910ad60b7c145883501f614ca04ac869012a0a2c26c8532812b2634492845f08f9022e463887f0bb62a7c03d8639011626344928203051d022e13b83310ec20bfc1ca808b083602540fc41178806225204ac235132d01f6257898d124a261c0eb897f078626242b6828b03520e44029807d10d2136422f8059096a14cc257898d124a16242c286ff0c0501f62578987078626244c6892503ae25fc0a9845f05de15b417684af130e0f0c4c4828d0516117c4c6892503ae25fc0d48059096a12ac256839100a60fd411484af131a24944c381d708be0f0c4c4897f0352016425a81530ada0fd414d88e90e6612ac256809503520b7c16a8433095e2634492898703ae117c1e1898912fe016425a81530ada0fd414d82ed11d21ccc146828b095612b41c8807d022e10cc02c839112fe202410883bd11e203ec095872b0eaa1d64267407d9392078408b80b50b12161441a86ff00fa22aa0f0c1e108be26244bf84b501f614ca0f0c83501a602c439581e10a65) (ReplayFast.packedGroup 6 0x1fa46bc9b312f90a861508a0101b10eb64bd83ab0759233e257898a913f227c45343bd95220ef223cc47907050eb64bd805b0759232e4c1830b087626ec23448b98d1a25b245bc841130522ae25782f68b8b260439f85c491531cdc399835c914f00fc01e862a90c710ec0b785da8f5f12f44f5450d92f6143438583d88e470efc164826712ed1a0e5d58bad0db21a0c52146c7916e2952264c45b099119a631385da805300a402281028c9b295450d86c50cd1173603d807c8b8f24ec2e345af8e8e261a28bc2390a2d1226244897a844f1c2c11343e792fa055c09f88e909de153a10ec6c7043a25fa0fcc1730a5902e605c8b870de2260205cc0b9131612bc4c64187821e00dc06f40b98e460a9c2e6898b114e02e45cc8ba114ba26045d68bab12fa03d458880ad0b3216842d785a7047e1bac38589870f5e0e3404383e710b6154c33d810d0432037c01881870a4607e21f3c70b12fe15741f3864d10c5216e289885a8f5f273c49287ae817303d458880b9095e25f40d780ad0b5e169c4c389cf0bb225fc492864f13122644126839900fd02e64be898102de02b411f898311320e44468803d026a04c405c83a700f6140a453c6f11301173628989810e1600042cc85a1130e217c2e685590e7e0afa3efc10d13511ebe3d787de9133260c01e844107220adc2d9489797321794321489183a6299243fc5a70ba90f8e1f183eb145521d64d284c290db024c233444f889e115c4cb456b8ad615ca23ac3d3093a11d415546a993120a2c20684048d4f1a9c35486c519791fe63fc897a90cb0d3429048638aba216e42f85cc90ab262c220842e909b23ac5224643974229722f6c14102b205742f642b5856a190a3f3c87305dd14162478406857b260c15e890487271f9c1c9850488ef127423b890e8f2b035c2d98794909317c406c4841811223ea41fc983072225d2411c6190c4e26fc4be420985321c1c1044821848e21d2021c0d7038e010a0f1c85f147a1d1c0f187a0899b02d411c88cf099912ce4c0870b0965205e5f98c088f3f15ac52546859962162c535467f97562eb433f868513311b2e348879e850f2f4425e84b082d7024c2984143828625f2091c12301a505360a6816a84cb099414346638cc625f2323c5f7078d172e2fc864687b3172c4bd4217842e0f622d1c9e50b461b2a08ec11d0106034a38cc983073a00f438c414389f218aa097c12f0285203609988988ff723a445347f592fa1ba43fa4799930e33fc2da8d091a4234744aa893104530e1c11440418082105420d87f6862f1edc18b89828cf326dc33c46cd92f61c2c2c6879889f7093c40f84ec87672eb45d58bfb17fa089436683b28077260c22082af007506c60e284fb0362094a31fc5f90a9d140611f86e90a0203522f4c14b080516de11285b689930efc2ed43f188720fc2260c3d310e6132201ac36f13020ffc30c898312fa11042c685ff047e0e3c4e086270e16072c0e683af070217a401a852d0c7e0b8c0e385150e6e261c260824f13e61bea2f4c1cb039a0e044c1898107fe18644be824d000212144c385870112150c03e44c190aa161c2ac84c08a5b25f44c180350a5a17442f444099312113c20484048fc7008421247d992f6217c14b46b38d6625f231fc173057a18fa3eac0e10272118a13ec27d13051ebe39b835c80b313bc02c47a392fa13e43fa45b78b6e1b2c4bf800313ca09423cfc68b109a070a3cdc0890ba91e560e385dd0e691e4651889868f1f25f40b78a8c8cc321643b486608ef71dec4c6478b8dfe282a3bdc6ff124e180a3b2c38d084906be165894280df03241284047835e013c0878037008e01ba3b0c57f0afa1bfa1c2c3a5070a276231ac0a30c691d564c18441007a16ca314c983105218a2282c7e10d32022406a44e789ce141409d465d903e197202fc05f0ea91d4e0568834840f277c1034751912621ec446854e8aab261c2aa8807127e218c4a6454f92fa1cec315400f8022003c28a851313f618fa266c23f0cbd0f5624c83d4884b0e9c2668250833f260c15b819e87e7086c21283f28a7b14f42a785d48ad70d342b544a38f22128c4be449d893a26244a289868c7b1f8c39b82e28a5b25f401a88ac839312f40e4897e88d7024c235898686570cac5d580af054e2e1c5c289db175905f64be852d02f90f5631e898c87830f040f043b5907a0ed21b0c36107a9025e4c4897f0296082c04b87c881732a7c05c454d86c215321ebc3d71315028605089808e732a1c4bd472d923e26020fec85103f910ce219898a83e31ba40f8472b90fe260213bc57904ed03ee07d8980852f0a5c4bd46fd95622602276c62509d917162e28980888f0adc53a42ab922a2632130c2ab04c10f2e477844685af0f2c16b42d185a225ea162c2c50f1d0a0637e8280858f2a744c040a9839a02a2053c2c7014d1c8e55189708e3725a44c64705895e262a36cc01d0032070a36bc023003e070a361c97f0a46143a359c03d0e2901e6086807910f10c3618686048a7726544c042ff8a760bfa349c3791a3a16d2331c6f10bcd193e43989688c9325b41bc456b904215aa31ec897112a28e430543a187421922318c3390f4517f64fe89808bdb17f42f687948c5f260448f4405931210144eb84008bf7013c225406d858617ea031c06d00c608220fec49110be))) (q (ReplayFast.packedGroup 6 0x14d44cd87c103b60bea1a3c98b131a249c1a3860308a621f447a45c7931a21cc2e348d59312263430283cd093a241a469ca33151e18323d7c98b08b60efc32b465b8cb6235446943ed970e1eba187c9ab0385076e0ef81db061d0b8e1f682e292cf1b5c50e47af95fa21942eb87ae86070c0c5f7496591ea0b5210fc21f000d25864c688730b8d253653d8378928b193467948a59742211a354cbe70d5225fa181c23b103a27b2156c983055a0c0c45247e793da1f9a4a1c4af131920ce52a86e28b07160c419471f85661c7a2dbc3210b6d22e654188b88c1b329430646a993da1aa247bc9ed14f5183632e88f6892b262c4b1843289272634439860c845b124c6cc849483a3074411640ff92fe136407f46fb8ece1bea465c5190a861fbc3f442ed92fa093439e82ec86af123c1ab40d1924a25aa067c0cf01a216f2017c983007a11043aa802f05c91a1e5cc878f0a82232a2dbc5b70d0d1f0e4bf8be7097a1f0a498ca5712171c2c58948b99466209437346bb897a242a354cbef06f312f44e2422997a222420b9c8b9126100962b68255004a260432a858f017d04264be88e9128e0d0c0848252804f262422c86a8804b30440b98b85054e25f40bc8897094626043748bd103a6299438a8bd90bca2e643788afd10ca22443538027004a09542b683ff12f62c4c16681bb194e197447789430de22bf43748bd11b86261c67f863f0bc625fc5f384bd05761b9c68686bb017e16d46cc86df193a0cd434482290d8e33d434642299a4634741ba83790451250e4c08ce9010e0e34552409d813a25fa3c5c78b131901a6010801f003208fc374805c80bf01a402f492f90ae070a2b9cca50ae524b614c8707134601822d4c0890b520a821e8c97d0dd20f42419c833066d168e4f585a305b115d66538574869b0d342eb88570cf51c9e126839912ed1bee39386fa8a1f25fc512850e91a7234c129457b92f6144c2bd87f8924320f44e7472192fa05bc22087208a6b14d449748ef952623bc3564395930609441ca88a4923f08c444b8b86914b0e4445249158bca295c2eb490f930608e401e84450f291e3e5cc878e92031b2c2eb48f794661b9c477c6c5197123ae4bd83ab00a1236e4c182fd11dd232e4f68811047522ee4be88e9028522d60ac815b01411496292822b1305177e1c684d686a30a641a8448b890e122a118c23114ba28242ef88648e0b21cc382898c914b00e439a489194f627142b78863897a2032423ca5d103a03d2407c5d7103a0d32402c48f131d0f3e1e7828d101d1a8e4c4845908091a064c385530d450c2607a83091625016602c89828cef201433b868083d725f447481ea885b10b44be4843894621ba3d1c9810c4a117237cc6f90f4520fe43285d683d713bc0f5480d97ca175a225c45b08951f9e4bf8be7097a2fbc54c47e5895e1dea07ac0f514ba28242ef8a568f1f24145d08a09112e2e1c52b4783847627b4392c5e5170d1c5634d88908dd71234251869d10de243a0bac90502e91b9e66a8a148dc7335450c46ad99aa1ab2353c8b50d4d197645a8cbe8c3b22943534573914a32fa1accc0706b115be6038a4486570cac5ee456786562f7a005c32b001502be0578bdc894702bc5ef448d815e002a1e0c4a30add0d3625185728477128c5ed4231869a159a100c34d091903d607a856683ff08040ff823b130611943b48230844f187411342b992fe262403a85e8801f0ae4007415d82ba19721b0c36107811b7e3b488468d63186438186e70dc5127e24f89808cf310e4465465790c6262a264c4c913150b26164883e8c9f193c4c6463f8fce26322e1c5c31319085e10b897e8a031bac280460d8c1a26322f6c1cb10190fce24383f2816f056c05f407f816e01fa25bc4b712f515fe43e85ec829b072c0a644ed8ed613b22bdc1c50cf1155e079898d095e262a290c4f70f0a1e0c3f244798c320d0c2e543378ed2210a152c33716250a0e03e8b8483d725f4374863e81e7262c0f5898101e623142bf857d095e1dea0f5c98101e61864530848d015e304457e872b11762364475857b122903ce079897101ea0d34589859d15f903ce4c58b87054e02bc60880ab193a236c1528a6511ee24040798981016a247c383897d088200f415f874b0cae1c5435880b50eb2000439f875d130d03ce48f89810e0e25f411c859d104e0e3c0f582b70aae03cc4c0838f125616344e088290cae1ac439240f387222a5c0798479017d07ae4be823915fa0d345c382830a422e643c781eb0dbd247e4c08707170e25ec58981bb09462bf44c086eb0cae15fc2be84af0ef5224634e8890922b0a9447b8a64921f2994152489191220a9247bcbdf10dd02ae47b8b87054e02bc48780ab18220d4a487c8eb18220d4a055c8f7170e0a9c05788db12e203d4589834d15fa002c34e8bdd01562f4247bc8f7015e123407a834d16262bf44c085790de21c2c30c835091ef002c47b8bdd0d3a30441a9490581ea1232480cbdf17b608ca47dcb1304ee2bf247bcc1106a623ac5e888ba91e325fc5f384bd102d020e086808301bd168e11286d90d22168a477c271066123ae5f3897f001612f434f48db80162f7c34e48d992f62c4c0dd81748d5326241df86a88743261c3a683a08c43014c31042c7847e0b1a24fc62308b90ef624f83bc869f0d3c4c1407f864e) (q (ReplayFast.packedGroup 6 0xf066cc83c08ae336642b843e995260fa2356c6ad07d1128625083e88d5f2a4c357480f8d5a1aba35bca930d6d08ce35686b68327064c11946e393da08ca326c64d0dc51e0e3268cf48ec3295467a466b847e1952271c66b0d3d0ece3c183b285d71e0c271426f895e1d820bdc26f02f50236175808c84531e0c114463d90ee18f2252c4a5130d0f1e37883c68b8b00642e242b3901e15aa0f5c2b31305055e0ab81ea8f0703fc3c144e986d213a2411ca650e2a13a240ec919126a245a3cfc73d10a917ee5e8885710d61e7a24ac97d0a3e1bc430c85fb076905b60b68494902b13e4170429b8df60a6a3f5c7eb0fda11c238fc71f05b120064c6887b0555118623083e48d0f263449586888c7b18f43f046478d0e191a394c7730e511d9e13482c080eb36246c587cd00e903fe07f86948e431c841284229845206cc10f4747931a20f44928733017e1c9c2be88ca8e4f2634393860a824f19a43a38767024d161e00e85868fc71f2c17b89888f97116441147a9816e18ba3b0c98d124e180c3b089c68f33263449d8873124a0aaa393ca390c090b0619182c08e3f25b40b386ca8b7324942dc46f983262fba329c9370b690ece4a685e507662e1c32946318fd618c2323cbef1099129e37c897c882310446b4441b894e106a30ac053170d0f1e33685f70c320f1a2fdc66d0c8d0c3e435830e8b0f00642fd44c9930e217c264416997a225fc5f384bd0c2a27aa011c0230cea05a210fcbd1170a08c45ec897d043e0d544e2886b17a222444e2830f83920c3a1abc39906ad0486090858685fb25fc5f384bd0da6294a175c98308720abc13882fd05d51c164ac8be68da72e6436943599532218c1ac46db9146094a369c97d170a179441f46c78d8e33ca360c84f0c81161e2a185868d7304dc2078168876b0ec41da45cf93061ccc474827c8aa715e438585530b9e216a34ec01b003e298a271c4e30d3a2534408821e8d3f32c440a83348897112c36a84d51af5104620889408d3b0de4271469b926e07d213bc27712f5138e5f28bef12fe271427188908d2b080448f4689931a24fc30246858ace21ba33bc97b162606ec10f4401851a1002329c21f138918d641a893d118116de2db82308c2b175c497880e8c231a241ba45ed931a24d412445d592f602b447545c5803e1f8a0a4c1ab02920942186c45106190d6e1ad89968b6f207432140ff81ea207407f454985321822252c85f0f96129220fcd6d083d13a665886ab151e1872264c747064912364c18c9b11d90dd668e837488f32e84504444b91fe1b4a20fc8ff1b05106e6878d2287d3343435c43cf8d361a7a1e2c48d0d39002e005869c8783370c36d43839b861a521a3c0890ba90bee385892c848b1ba423c423b92de2602102c8010ced07fe264898a83d704fc0f5415d840a07fa0adc15b02b90896191871e840f081c4bf4223879e262210fc1930781076e1e285ec816f055c05b41ad9172234a0c9c23104750646274840282f7219c3934119835a08dc1228119043d05d61d2804f0205011e023898a81ff05d452e40f989421ada06ec3390f4d01d620f88dd102616da02cc39707220162023c98707d212bc4c689270c060f4c382887d10f6011c03a80dd00ca28dc4b740dd92f602b412582250756238a03ac97d00a6011e4c384af131a249c301887b10fa011c0328a3712dd011e4c384af131a249c30183d30e0a0fa4124849d017a26240a9845b11aa106c5f385b5196221ec43e8d991822370c4f884ab095a25ec58980ad049601044828cff091a03fc0d9816f0866011c11185db1306326c34f858b06a61aac4b28d2901ba02b44c4838d0e5a111443c842508960d0407c807481bb33a436084a115fa1abc46c8847108629944808d0d0c6a1a1465286a9152a2e1c0c9819101b903fe257898d124e180c1e987051312116c4f8897d0dd217e41c1817b01fe235c329860881ff30445898905130e12bc20d8b8501ea210c5328cb1193a2184375861d13060e444c6892707d2180c382898902a6116c46a8249093a25f42fc897b04961ba43cc81c307a602f425584ad19fe01040568939126a16d443d887d1b32370c0bd83470c1202846948a950d5232944778cb90d5e03fc04380db007e194c32240ff99d2234c686863514aa0bec4b488e701fe076c231438392fa10bc30a86ee81f303e41c1443590be1ea2112c16f1312116c2ed843f086a12b42a4822489d312743088404808f05bc125804686bf2e1c07a823116262bf41af85c487d3261c4bf84af0bb10eee4c1876b07d20eec274441b931a24fc1244415883610543cb48ed994a1a1467946158c3218523ccc97f00c61ee2217c8ed085d18d66748cf30f311856329842c857b260c13a82bc814b029431a44e989d218522fdc04f0895106e3cb841b02490896256816f08b602f42ed843f0081088e12582250bf6088a4b7c73f08b9240664d89831962162c51f476581261b32348cafd07351a2e48089ea899310e4264430f8d161a4418744458042007c00c80ad0ec90ace159844491a732c454188d2888b00f4222826b1455259e5f7823b12ce27b2363cca719721b1a40aca8f102908765fe821d17f525b601180210a6925ae0af81610f75059e0b281670f7525a600c801b0a690bee4bd80ad130632741c88ca5197229546628cc70f7e) (ReplayFast.packedGroup 6 0x21f4396827b04a62634493802f0c0621f4229872d12f625fc15c89870b8e33fc4c58983073a019c694835d113202b4222833b0666070c43c8d150226067213dc35d113202b404d827b04fe0cbc2e6832c85a70e3c3f2406784a62634493802f1302262c4c184530c0621f447a82b70bfe232419d8066857326044be86e91246094c4be82571a52261c2e38cff131625fc462807484af2604458878b0b1e2312129c9f5005d090619e88c8846f25f430c8b851732295c4328b1315fa26dc28f85530db503be4be85f913021ba430c89331306152c28f80ef0fc200fc2fa83b081df152c4c0897d0dd2186431e8a2b0762245435e40ed8ca6261a017c02f130e25fc4c584af0bc500be017898a81cf18f434c88e4805f00bc25782f6805f00bc4c182b7130212bc07389ff12f61c2c377897d088203b415b898113fe25ec2c285890f15039e073898681db2604385898d0e961304514404393120efc4c1897d08821e54021842b0bd1039e07684af131a24ac4c08989005e260c15b89c70bfe18143448603079a231424e897d113208dc4be8441007a08fc1c88981015a17ac4ec851b085603bc07382b9074d08de4bd845d093e144c3d1877903c70ce40f140ed930600bc1c884af016a276467f898113060adc1c88d2900ea00f422082e501da08dc51b8589017d08de694807513060adc2208a5f007a26044c6892b0c0a127434480b50b6a0e440ef819d04de2eac36b82390ba1077e05a898d0e3207442cd86bc83a3260c4bd8989072201f448781df133506766588c9d182226040238b9916261e3c3428a6510c2260c2ab861d12f606ec44c803d17ce12ac2568d7b13120e446b4826f15fa08dc1cd88110d5208844a486d1078200241c1883f13ee25543c988d309ae33a203ac981131a24ac34485b51962260c15b83910aae32740238b99182225f45c285e50c321cac153864312f62c4c34281bb06f2295c53285730fa20f244078075130610e44c0897d0dd218644c6892b0c0617e4229893d07b6223445782d3033a118c1d881830c7901d62f28be7196235ec4c48c9d130635a4137894915fa15dc16c871f0f26255446589f7126e112c68483c10f06002403a88d4805f0b74017898a82030a644ce402f930e00bc257898c805f2624120845913060abc1e681d112f60904017810083a3260430b8874820326044c483cd1256225422c8983055e074401e84410ef2130c257845307b623d415f8299020107464c0897d0c321bbc46288b10a76163c0e8410193060abc1c882e505e60bd41788101134e2902120c253131508de0568d891b1610841d38a97048208dc481425384a612bc4c64253930212bc229834b095e094c0178257130d0d2e4bd86cd090a15644c342579302114c1ed88f50bfe1bb4372823f125618144c18441007a2a042f68939056e0e443ab84e50e6e022421b863d11e61fb43f784430efa02fa129c98112fa00bc462858f0dde186429d88b1130e074625f897d0bf21bfc38686e90c3224ac3948851103a095c25a864b085a191447088e7086e114423983b70e620744129855f108d00be4c5802f095e2632017c9811502260c43b8441007a0e744a284af016e0f6c47a85ff047e25344bd870b056e281c3a588c9023a22b41a5802e929b26042ff898300ce0d2c15b88c8928b260446288b10b1e12bc05f42dd919e0b7243bc97d130223144c588b10b1e12bc3c548398c0621ec39c47638d5a28d450745a98762094c43b8005074e16a233fc67f0ec517a64c4840f0bd119fe41c867e913f173c57e47e18fc2227c31e4941807e21c22e8c1c70ba124f637485f914162234453493b80820ea2497c7b10ec524b640383928f931d041d4c9890f921a8c0a583a8922b16b42fa43db90fa0f6a476c97d170a24521bccbe712fe23b41bc491f87d60f7419882f10d45211e0ca86408f8b25ec58981bb0aed135641f884709aa35ec3e246d395fa1b4a48bc3af0ba123fe52b856e91df33fc34943fd87fa25f2116c8a3145e25543c189f71a1220fc329822c90231a545cc8541102123ae227840490231be4408878c8ae323ac3d8878c845b1f142b88d8d045a002212bc257049d0ff627b83fc8a8b20a42a287e8860f0c1c55447638d921d8c2c948ed8f1e2e644be8b850bca295c3c643f187e2262a475cb1101ea259c4bd42dd85ba2632295c4f70a551b2e146844887931aac30e896d02ce1b2c3f3412f87921cf409748e399622a0c448468b92da059c0d1868a837b068c4f540a5837a029246cc9550d5a291c465ca6d0daa0f04465800891ab20fc1c148cb8706104641f884708221f1234dcce90d8e342434d48c192e620fa45cc955114b27dc41f400b8656002a406c567001504de42d8566804704dc00f801b03da008a2b7c8f706f220342b741a392da25a40d148a38f2616d2349c7610836342434948919962203c357886f951e1f4242accb1149a218a38fcbe712fe20cc38f88628443203c35787d106360c7c11089c48d5b15d44a24233846626e435646c799621b1a33ec2af10a908161d8867d0409218e4198a8f0c990ef63b08a8f0f050d865078a8f12890c0e07f830285d723dc1ac421f97a20bac10f42bb86c20ef465382ba8047006c00f80228b6f08042db869490b71e3c48288a4908f364c553483f9b222a9a32ecca70cb9))))) (q (q (q (ReplayFast.packedGroup 6 0x8744bf88a9124a02b405480930472261c3cc898901320dbc1bb81c7026a0e9c0d586f7030e21e426c813d0dc21d1a0e3c099047222a449280ad06de071c0c382dd0489071e1bb84af043a25fc49289870f32262405680a90126136409e821d12fe136411c88a9124a02a41bf81c71152249442088371306206c12082be838f07bc39385c30dc21fbc37f80b1036a0d2441787e88357260c1ae803d038e2a5a04cc4af130e026444c413d92fe0a64385810504a2052c44a8208825304f4094882081af295c2a08b87098a2bf2054c6cd095e261c05485e312fd02a625789870152260c04c40a986de02a4056803d01ae0434333883481af08fc3ef40a986fa02a411c844106de261c05684af06fe035c04388270c7e160c4c4835d1132264413484ff049a1cf409a852d048203ea06bc37d015208e401e84ab095a0dbc257898d130e02b43cc8925131226440d580a70d9611244b182b50d4601040e380d68357261c11c80ad095e263449288a90162201c01e844106de0dfc428809905ca06ac3d68837103211c43f68604838f0c5406f41ab8132260c01e8391015a01f423e882d0a32211405f41a1827220120b6c30d131900a601489868167037c2e980d480bf02b40c34029805225fc46785e2805300a40e7863f131226340e581cd0e02017c01481cf0131017e4c1803502da25ea02ec2230a4500a61bf84af06ee0dbc1c0805d013208e40b789831132017c220803d03560b940d0813504a2071c262802881331da4428884b0dbe164405f405f847205bc4c1805f026a234202fc98311321c8202ec0470472006400f802100ba120c197804704720064010801f00ba08640a9821304720204428858d01320b2c01880b30e3a06bc28a829706de037c02f83d4842725ec125808f1286143c109846f0bc50cbe4c484af0c9d02c64e585f3072501ae03588090aca0cba04cc0470032008411c801f00ba120c4a180b1117a011c11c882b026216340a9824d12c60f5447c809906ba0b52058c0b106fa18e219dc035131903fe4bd8b13037603fa199c9830722093443380330b650cbe34c80d8865b2f441958b85054e25f42f2864303a629941978c13065a23da197cbd106562e14153897d0bca190c0e98a6506b2304c196c32d10c90ae647b82b8865b125457e430f931a0bc430542fb931a249432742f994661b9c362886e85eb074c41142f3931a24944ae421d931a0bc43934073847e08e410e407180e601c40f742f1927e261a175c0f51732179447f421d924625f20e4c1c90b25031610e80c485bb20b441b42d3970a1a7a163c8f311c2196a15ccbd115320c3c1ac42af97a22414057878f03a62e644be8b850bca295c175427f8f5e2e12091c5a10245074611887870f1a2f440e8886484f7260443d88be838f2a5c0e385dc84af02b43ef425380a62e62091c0370245091608780370472226c41a8397106d090630c86271519067634a819d0f1d08b6040810d01b1034e11c80d312121e220ccc97d0472260c01e84410d6622b448b819883c702b41c680d883bf25ec0dd89d31626087c2a681d1808e2e620e1c86514ae067657e86fd1625011e0238980833725f427b87f483171a543c78afd162613141af409b9b16362446e809a820325f411c803d0e85012e0258a2e81df326c2ba409b91d2091427b8852812f293403a409583361fda03cc1ad0d8a28ca03ac833146a1932033c6af104a203a026cb9911d9012e16d8c9a809325ec283818b07b1010e11f8548805f00bc12989811316260c4c38043055e019c21c88db11561a1c1248a290fc626244bf849d07a61164488839106f60e5403a897d03d61e7c025804d00920bec280860880eb1bbc395810080cf261c2da89831316010c1578cff005e094c4c689810aae32740238b99182235a42e389891af6116434383db08a611dc1e687a915fa1a543428a650c3a019c64e89811306155c608898704a61a1c0238b99005e26341ed87a915fa1a543428a650c3a2f9c4bf898b0b8e26241e684771452010c22c8d7b1ad216d4157830519fe0e74120833d068225f45c288690bca186437482570dde219404a872b0d9e34a414c86a912f62c4c3e284ad06e212ac4ce85730376168c1d486af0aea01044a4864d020625443688399045a054417c83fa80cf33a41808067007a11043bc89cd12f60e441ae837b01361e7c0268079012e1372033cc111302011c5cc86950d0a29945f3897f12fa2e142f2861904ae21943958d290d5225ec58987c5129218340dd85a30f262362021c98704a61a1c4c3806700ea260c01e898b087200bc129898112fe0e4415b889901de1c2c28988ab06f60924514859d071e1bbc24e83d300860b1c31181e30cd103be4c5807506ba260c15b806704a625ec05688ab049212740e881df138d01d64c38253131a249c0eb898713162604129897d04ae171c69486e919fe25fc0778075096503be6588c9d182226040238b99170a0a9c4be85e50c861a1453288611306155c30e8be712fe261c2da898b04a6263412b82b71a52171c6bd8067087233fc4bd8b1303760de4448819d19d203bc3068afd0f260b644aa869b0b76232a0cec98b130626041298619127a067a033c98704a6263449381d7130e26044c58067146e0b4a033c2b9005e094c4c689271316260c4bd860308a6) (q (ReplayFast.packedGroup 6 0x60c36c81e68623342420d8955070e232c07641e78dae09ca093c3bf0876260401780b5071a02b41bd897b03fa144c22e81270e7106fe0f089870772124a0cdc1fd08e1055e4be88c503c226040ab897d0c321caa0abc98b0352055a0c1c95705b225fa0abc98702ae2604017897d0c3223a421686730cde2174427802f13020d640b64157930202d4017897d008e25ec67f898703762c4c5cc8b85054e1794321880d09460a943718c1114ca13a41e88cb107420f7c210819b02ae2bf426381830a9a25fc5f38a8300ce0b6467f8d2919622154526842712aa0e1c017897d19fe0e3469489810c320f442c5829707be10840cd88e9010e10b44b0803f098e19cc3378d7b01b6043c08a8a430da2002441f8a6d126e34243b0834f06b21ccc1d887850f021dbc32083110ed9060e2fc829713021ba430c82f106da093c0c181bf03ce1afa236c97d170a18640e1446b92fe2f9c35d42a590ca0a9452b44698f0e0bf20bbc59910fd02ee05d81f502ed020e0178239010e260c1ce803d015a020c05884fe85fb30444e2421992fa2e1415388970bca2e6443288f705f907be10c81ee88c7262425583bf11d50b9e173830d0c0911865c382a688a7230400444518b6a261a1e0c215149d04a64a4812887671b441d941298da204a21d9c8a50011091641987d100a632c2094c8b90011042e056824481fb042c07e812885ff15f417f418b808e062a0f0c4af1315002600481e10781087e1d9821e889b1e7c4c54443846215c20b4c04702d110de290802e8137026c01742298cfa262a033c0671121087e114821e853f0a7c01744318932254a0cdc19b005d109e451898686070c0c40844218fea00ba1fdca2d005d0fde544802e87cb1d8c3634097812e21521efc4a7005d0f461e8802e82af055c0174285850a00ba079c0f3131904064c1897d02020d721abc391010e0d5a168c97b10be14a453c82d086530ca44c385d885732f4415c43db83520b521eac9810e1211b439d86fc870717dc46f87fa85d72e14175421f9732150410f4009801207841c142f185e2263214dc29b13190f36230898c879716e44c643c9899226321dbc4a513190a7e14f898c874b24844c643a18df626321cbc3a113190e56420898c86ff15fc4c6437988ea26321b7c47713190db6300898c86d715544c6435f88d626321acc3cb1319080e101898c86a31d244c6434b924a26321a0c53913190cde1b6898c864b0c944c6432f8ab6263218ac3e513190c46228898c861b24d44c642ef90f62632173c91b13190b9649c898c85bb21cc4c642cb90fa2632150ca3913190a5e493898c84f322044c64269941e076210bc201108623c434a80af0427011c5e841d983b2261a0f2c3f703c9070e4c0893103850796082806906a10786257898a83b333fc2da8a4683ab260c47484f708d1073e4bd870b0af506664c087450e9606620e3c99f0b7906ae1848b9918222604175856f16261c2c0e14191970a03d45e88b9914ae23dc4be8a5303c201343828afc82b726040348654828f260438382be81ef01942a3824e80ef01ec27a876500ed03a62d7815a813300a44be4035835200d40e7898d0c7e26241ea81530bc602641258207005202b40a3897d021e013c30c810307f203ec1b5802b056222da01ac1cf131a18fc4c483d502a6178c04c824b040e00d407480f710820cdc33082a1047e17fa04cc97b0b1a02644be870b0e89051e0e7863f035200a44be8727028e023c4c4815308b612740e682550c3e1dd4273896307ca241c3a7825110da097c1d84147839e18fc4c484ad015a024c014897d0352054c22d88510c32195421380bf0b86260c1a383d30722140c0c884ab00810276014897d0352071c461809d028e085c235898907a902760e3897b130e075404e845b131226d204ec02912fa06a40e388c3130e214421389b5130626241ea805502a602740d5850e83ab25ec056810f009e0ddc08141c7895e26320a1c97d0de2050a0dac96d12d2143a0d8c3a5020506ae4b189068257072c09541a9895e26042c8858f017d061e0878310827b1a34324404392f6183c0218104815333a42da861080e70e9c12880d90f7201cc4bf40298052260204cc981005304f44c480a90052260c1c884cf005e110444c84af131a02644bd837f030e0f4c187860312fe120c01a8430830f1164261413d895e18fc4c340a9870212bc4c680a9131221cc4c382ee816304d4240898e815312bc4c680a9027a12bc4c68841047202644bd870b0b1a0dfc01280310ffa1454058838d01660f644c340b1895e095411c898d015213844548925036a02c437f86070fde261a09ec13d09c206d40c38141017d061e04c897b07be261a09ec4af131a02644bd858d0152024c39382f112fe26441cc8717049a00044c38559047500a604c897b015200a42ac8986805302644bd870b0b1a04f40c3813d013225ec01485130e160754311873f13e611344c34187830e1dcc242418792f6144c42c87a50f4207940d8413d813225ec054813d0ab2261a09ec09912f61634257849f11e623f43858a0713e612e44c6870b0b1a1b842ff81d9123206a2098c98306ba2264220803d04d20b9c291824d008a04c426d4099813212bc4c64099815212bc49288a9013200bc502845307b623d44c387ef0fe2151413c4099895e) (ReplayFast.packedGroup 6 0x1e420d450b93021bc430c865e8a0f20cc11945018536327210bc8f1042e02bc57e8905098a2c4a27bc42d0f31022e216808a840b10b410241e7885a079a1dcc42d07710b9e21682e681e710b40794351885a0d4213cc42d04f113d621688ca843b10b410e42f3885a0bca17dc42d05f50bc621682f089cf10b4465429b885a0a6a1e6c42d07991386216880089bb10b439343cb885a0f2a26dc42d0e8d135e216896089ab10b43cc43c9885a0f22267c42d0d110ede21683b6899310b43bd429f885a0a7a068c42d01a22632012c42d0049131e216878a874b10b41d243a1885a0e821cbc42d072d130e21685d8872b10b41ca437f885a0dfa1bcc42d06f10dbe216836e898310b42e1433b885a0cea25fc42d0bc512e62168751131912d6216877a817f10b405f40b7885a02da259c42d017d0dae216836a896310b4260898c895f10b43f9430f885a0c3a253c42d0bb112962168602894310b430142ab885a0aaa24fc42d0e350d7e216835e86b310b41ac4499885a02fa124c42d0491124e216860283af10b40eb4203885a080a1e1c42d07850d2e216834a890b10b43054341885a0d0219bc42d066d0c96216832488fb10b42e4432f885a0cba18ac42d06290c36216830c85df10b417742e5885a0b9216ec42d05b90b2e21682ca854310b41504477885a257a14bc42d052d11d6216860488e710b4301446f9af60eca04bc86119fe025c1fe40ed945e03b2213c61d0ae6049a208cce90c1a0a121feccff084d0e6e6bd801f0bd2298c6b483b282bf2f444bf8be7097a11a2084c15f021107c64be861904be1c442f38663074e00fc52d410992fa23a430c816307fa042407081f082e70d3c0b9425392f606ec58983550736094c5c341a397a21ab40d18a0e859b28bc076c78301d9072653686d5082200220b2c2cd02ca0722166cafd16262e6416684538bf619ea0deccb11306326c2c587d10281025e5e8856f0fa2025c0de814088971e3c30a80f4883f107c22584d500110fbe138840d07dd10ee64d85750f06014c1a7443797a220cc345864c80a3014426c442d895e262a142c285130d045e3e381170d01084e1098b9880970a9c100890500962e1a210c1d905760f921a4c34919d10fee4bd83ab144d09f664d897d0aea27ac13e86d287d302d438942eb85d625f21e8c97d08420f4421b43df970e0a9c4be8b990d2a190c3c7852715f90f6e010801d095a02b41d5831180ae0ea4020810281b700fc27c80da833b18645cc885b1216067217bcd2910aa1adc4a486d1001220fc4fb895519fe1e4a046c08d02550906120861912b5068e0d184b08117262424e82f10116100a0d5c5e503550a162da8a7c80cf049c3628066824f261c67f8126842304e411c8979042107be04081ee84f711ac3e840f9894226e407c41c997320b340e489ea822f127408b426999d209a206fc087073a037a139c23101722bf2102c7db0c09079e3ee8604831725ec30c83fe82af1d3c3a689a0813717945f38c1117a2271423581d101ea012e57e84c51625011e4c584af1302262c4c38a730d122f9c139897b03762c4c023818b04de2bf2023c02f1316012c4c0898707b634a4674858b1962011c5cc81e7101a03cc35585b519fe0c046088a730d121a1453288d30f2625542dd88ab1af617b41fd824905ca055c5f38603040a14ec139897b03762c4c13788cb15fa07643638183170e026c14288e90da2002441f89f71ad222241ef82cf0ac60f2a102c02f0b1632c40238b990096079c40680f30d5629cc139897b03762c4c4c58ce91822260430c897d170e0bdc1b68a571af609241788be70d0a29944c38cff0b6a17b410283fb05ca0c0446981570f2625542dd88cb03b209bc3638afd030509ce4c0898b071e09cc4c58981095e02dc1c78623147a261a139c45d0b0a1f92079cc1106a603cc64d420594e6304412485ed0d120fec17281570d51079e0238b990b6e216c57e8b130b3907861d882050a161ed429541bf80121f3441f418b9822011c32341578f6200bc33f883b125d03b668480ec81ef03dc4bd41419066109a025c9871316012c0a081590fc9049e35785b4822b2154213404b83c2262c1c6804b005e0e8414b8981015a0dec4bd81fd0a26273441c898c8097011c5cc81e1005e012c1d0862f15fa04545c3898b02ae0e34100818b052e35a41b681bf1af630442c58cb10bb209ec5f386850dd625ec5898a650d5606ec2e286f919fe213454181270b6a1ccc1f48793129225544fb844b001220fc0858a6282db1b442294127906616fc3e8411582ae078401783a1071a18bc4c086190dd223a437780870a761cac367870d10f210b44bd81150b9619cc2f683590ac60b3c0b684650d81012e0df8989131626040f08157005e049c14b83a10c0618bc44685d912fe0e3413d897b0b8a33fc0258b870c321ba40438879021e10b42e5802304e5012e0ab898b06da011c0f085d902ae304401783a103162e6457e839b162625ec0dd8be706062134658868514ca2a0c4c581bf1312049c2e281e710aa29342c582010dd61aac6bd85b500ce0c440ab897b005e162c658804a86231d84188442d807e177a1efc02f0f6623cc3af427b930200bc1d0862f052e180c289870b10be019413d82430ab2021c424427b84f626321b6c0291a51079e60880471732))) (q (ReplayFast.packedGroup 6 0x25ec38587448257304453241218352262a07dc0fb0b22163c26440fb93162314014897c80e3262c03880fb00e216442c784c681f72314014897c80e3007c00d8a6309ba0bc409584dd05e21274043812101f60a64511866b025e0b741af848100e2081a097c087004a1374178897f024200d407d8a230cd613c4385897b03762c4c3868703093a1a8400f801b14c61b5c6b48b99131626240a5899b039a17fc0148bd100160cac17888f117ce216c3c38a9906d2304423586a7130e0c3467f8d7b010e12744be8b850a361bc4379865d15fa1d6c15d8141024e218c1b286d1001220fc4fb86930d3e0cd411185ef193504ae26080b7059623d407d8025016e130416588f5095e35ec674803517322f4419588f11ad2262c3858b13120a216c608898719fe2994375846b0b6a0b543538c9d060210441b286d1001220fc4fb8955150a0db4684851b0a3104860d4898a81f7262c3a28098819f33fc0938141025101764c4897f029601744cd40cb97a200d44be85e512fe12f410c88fb032102ee1ba841e815314742d9409d9ad233fc1fe8955083e27dc05d86d5037d00964c580290049023622c83bf025e052c207840080ef25f430c81470a35010e24780870c1e00ac04e8250804b00941e18986804b1404012898305aa261a012c0250a020b544c34025931601dc4c483c1043a25fc25e8bd1006a2e641958b85054e25f42f2864303a62f9c3c38a990c323274012833b01f625ec5898691182206ac28d8afd037615cc2ba8335086e1e0c142813d008633a2012c98b056e02a464e8077131626241df83c1043a25fc25e8bd1006a2e641958b85054e25f42f2864303a62f9c3c38a990c32032c0678459060a1b740d5851b004a15cc2ba8833050a255452c82ad06ee098404640cf81520f0410e897f0196101c3cb8c9d097a00d44be85e517a232c406787d10432064457e8b13130e089c09040cf993a0f0410e897f097a2f4401a8b9906562e14153897d0bca190c0e98be70f0e2a646588861131610e405480cb072201a441980770a36327451788ef130d01a6203861912d214d419084d900d219b4269818f05c5032e1e0848f19d20fac0548c9d131610e403b821d12fe12f45e8803517320cac5c282a712fa179432181d317ce1e1c54c8501072228ac15184d9019e2bf410c857300f2261c67f82850a3616d428c829c815332744c5843900ee26241df83c1043a25fc25e8bd1006a2e641958b85054e25f42f2864303a62f9c3c38a9912da009c206845104e232c443080a9091e121c6748a33056e28ac19880a3062610142318215019e2bf410c87d1141e106c542813d1a1228bc11b8d00815332741e0897f097a2f4401a8b9906562e14153897d0bca190c0e98be70f0e2a644c58027196221841c8827108a22624206896d08720efc1f781330152262c21c82bd056e03041ab40a999d228cc25582b714560cc4051840508ae14940678afd04321f445078cff050a0a72049c49707e501de03b89890086261c28082d48087262c4c1839d056e16ac21c82bd091e0efc02180cb07de04cc1ab404387020ddc4c3898b130610e415e83c1091e08744bf8275073a0adc15184d902560d5c4048399077e11dc046826d0e9e119c44a8093130609d44c58439073a0a8c26c897d0c3203ec24780870a020a3c3a2833b07f208244bd8043029613fa046c3c109b204ac2918759051d01de6bd803517320f045e8800b06562e14153897d0bca190c0e9821d12fe12f45f3878715320da430c8ce900ee07240d5851b0d4e197403c80f9050a0e1a03bc50100ee0b544c34077811a32c467483c1043a25fc25e8be7006a25f430c85e5170a2f445cc898b193a01dc19d80fb12f62c4c60881ab15fa06ec15d81a309c61a344c38cff015101de10e83c1006a2e6428d80350782140410e898706fa33fc67485211316260c2808987056e02344288391193a32c44c483c1043a25fc01a897d0c3228bc4b6896902ce01dc19c81cf02b602b4255845712fe25b44b484d9063e0c6c4c38983090e0f8c2458551019e08d43de82470c6a24741cf899b100e024c24e861282b7101c128815a80ef08744bf8c9d011a32c4517896d078225a426c898b130614044c3885119fe10e44c483bf006a25f430c85e5170a2f445cc85db004a30440d5869b14b212ac1c084ad06ee01dc0f2896d12d2136418f831b131204ac0a883dd0916101420182350f7a1d3c24e87ab1239079612682c90ac2033c3a78afd03ca0c7c18d897f097a2f9c5e884870916049411a87bd0d3e24743408b128a43146468480a88a3725f42f28bd1182211b43e142378782087423b803512fa17945e88339046e30443e1437d970a0a9c5cc897d0bca190c0af428f8a0225f430c83c103cb101c14781e504a102364c58989077e08744bf83c108b20b0c4c3808d0a020b52046c98308720e4436e838106fa0094130852300ee093448f808c8a331ab416a8c9c8a0306a44c543c193160f04014898a878325f40d488c4836f11f4252409d89b206da01ac987078225fc4c58035013a262c0d4802912fa1c2c3a243c1931606a43838745131600a44be41b98cba2154029414f8a021832096c12d029d047e11a81b9023e0f02078c0f115f9145e48383d309811456014898a825f148c28b807b025e09321b0c3610cba) (q (ReplayFast.packedGroup 6 0xda45f385d5003e298c6748d7b097a06ec5e8815f05661a9c02b80271ad202345c280a980ee02ec0038afd12f606ec58986d713160b0c03080510baa007c5318ce91af6241407f84a3078a094c37183690d4e12f45e882b300ae009c6b483d717320a1c03c828519fe261c2da830112aa0e1c2738c110841015e32e8c1113d50146004897b131601840368987094e0dbc004807712f60eac05684ab00da0c8c03f898908b2014403b897b131212b41d580ad0baa007c188805c80a3015c126852302a2241c028820a80af01dc4c4897b015a015c1ed83fa80c3261c1dc84dc80b725540e440418d4e0482017c0bb1ad201e407c8949004e36246c5868314c6204c43582bb0139008e03b8297005e25ec05685d50dde17e414c87fb133a1f22003c98b130e00244bd8007015a0eac161829900c2008c05485b104b600fc4be851f0de21864285805b0b3622842cb88710cda0102054c061000e0a6423b80a90e6620f41d28a6900b60e8439f403f807e01da061c1ad01e102a603b82c312f6001c14c85d501221864489409193060e44056897d151a08e43aa803d026a1f7c1284061800e0a642b6891280b7169c2ca865e80830ec4068403f93220bec4c4402380ee25ec1d580ad00ae040c0638636800f01dc2ea897b015a26740118a6316262414094898b0896128c003803f001201dc4bd80ad004604a44c3899d13160b0c0038b13120a112c25183c504de2f440e9805b055e0da45cc897d0de2147c3138d7b08ee17545318d6903ae057c3538041071a021c036833d067e146c214865d129621c433683b100c21ccc41e88bb0fd203842ca812f07f101064c3847719d21254020802680c302ec4c18c9d060a15d40674041993a15ca01fc009015a0eac4c382c304de2f440e98d7b08ee35a405381710b6230446748a650e2a075c23586a7004e15cc64e802d89da136a003c07712f604a44c480ad13160eac4c382c3095a11dc0eb813312fa04f4003802d0b9d001e003896306f2073403f8091092a03f4030820d1306031c0668113043602a2003c07713120a2c4be86190de2147c1d582c3095a116421784050cc6104c0758419018603941d8832f060e12ac4cb899f008208d400386750a5e00fc40a413d801201dc4bd80ad133a04a44c58987058611dc0eb813312fa186428f85d504a2097c1d8832f13aa22d409e8255017d04f602e836e826701dc0048b13120a25ec056899d004604a44c5844b09460f141d58987058609bc5e881d3097a262423b81d717ce1e1c54c836900b62e642ea80a7132222a42d886991822201c235867b0d4e04cc140813d0c321bc423b88a90d3222641d283c70b3e165432f870d03c104f6128805d093a1372099cd69130e33a4608847703ae35ec5318b8714ae1f0c32e802680b701dc4bd8129131202b44ce898b130e0b0c22c85d5075a016c029862112fa1ffc0a4896305160f3426e412989aa261a011c023131213544c3402780f203c2011c077025225ec056899d00ee261c4be86f10baa1864011898b00ee261c01384d48047094412f8023131604cc03b83bf0baa07b444e888d093e10c41d4413389e614bc01f85ad09f216940cf83b109bd04be4c280768253262c13780770baa25ec056899d014e03ec26a89868243183407840fb80ee2624013808d04a103c605d80f9050a04a2065c2dd019503760d0807681970bc424240c5838e01da05dcd29001300244c04095812a0e9a04cca5710ca03c4589407792fe0bc426e407190ca2f441a6845313d603140c1403597a22bf44bd81bb162615ac0b240298b12161417940258d2a09fc1184009801225fc25f89868013002425f8986801301c44c5800904aa164431287750a22287c335803f004a29dc014812f095e13041c884dd13120f4c24e803509ca020403d8395095a0adc15887530bc2094408885b30a3a086c20c820f0752098c14482e1080a261c18b80dc806b262c2c08098805300240148581026625f2014c0870012164431280250eea287c01f866b071a1392012c38f12f500264c5812100ee04bc014812100ee12cc05d8259095e262426e847713160e440048239132200f422083af09ca02243cd863d0fde261a004c077024203ec01a897d0c3219ac01284b301760e4415880ad045a114453184bd17322f4419588f117ce2bf42db87871532002c1b481bb01961a9c2578d7b19d235a44c38cff05aa0c0464e841106ca1b44004883f13ee2a14684851b0a3100a60c5802912f904be26e84771316260c3b488290e66272c01481fb12fa1ac41ac815d09a102ee2608477131620b42a1802914d207040f4897d111e222c1a186190de218b203bc121131601dc5f380fb097a2f4401a8b99017603ec0dd8133019502ee588885b08d101de259838d025e01dc014897d0c3222d203bc4af010e01c457e813312fa186433584e5007e04f4299803900ee1b7c4c34077993a261c2da814719fe261c07d84bd006a2e645e8832b11e22f9c2db8787153215cc4be861914ee17945c2800b06d206ec01284dd093a26240388d69131605440e58c1100ee0ffc28781b50a2e15d4589842708b2218c0a0833519620d941de86930d1e0dcc05d4147828e25f409e825909820f4c257817b1311051e1d381e2825f04bc28a897c827b260c3b488e90c5104ce014898a825f) (ReplayFast.packedGroup 6 0x9c2b9865d00de327464d851b0fde0e841c8803d0a6203dc1bf880305a101c603b8c1117a201045cc832b13160044029898109aa01ac0e98a650e2a001c2898023005211ac3538be71af6217c23b8ce90e1635a415584e100920b2c39c8a431362019407b802701e21ec41ec865f027e19742d0814f07d901be23b898100822e642b9865d193a326c28d8733047200f41c9402985e200a43ec4049800e217c289870b05561384165873900ca03dc02483d880d726042258023162100c64c383e918222f440208b99065602b4588885b03a6299438a846b0d4e2f9c035805300620b744c38d7b05de0b2c05a801119d22604003870b1ad2144c3fc8739038a170407b81450ab2168457e8049148603c4013814f0cba25f45c38070809301040ca80490f3a04ea036c0bb17a233a46b481ad050a03c44aa86831486107c3e1896b149a09a2035c9871302217c003403188ee128200bc2970941004600884a10695004600882dd1312260400382ef0596019438580311302001c17782cb00ca005c39f85ff130e15640bb80770176262c02982dd13121d9c64d8041173200440568b1110b6203460883531302005c30c8b87095a0b0c1e9837b04ca12ac14686a3082a04dc57e819314ca187400382ef05960194385897d0c4a090c52b873f08b219a44c182c11af60e346b484c30ab213745f3849d08860324128836710d627142b98057129201ac05d8077182201045cc8137032629942b98981000e014c0c681891756060c2ba8075013a0d2451e808480d7047425b4031806201dc4c589910eb100c64be8744802f260400382ef0596019438582be802300244c582dd131211644c0800705de0b2c03282a107a60b0c3858987004600c400880170646099414685b109220afc4c08065071a1c2c30c873f12fa1d74244824308ea17fc2d38697093a01ba018c0771302262c4c382ef000e0b2c032838d05ba2624385806b0c321cfc4be82590eba021c12185ff0b4e03540188991049901ae4c0800705de0b2c032870b057d01864c0845d071e161425a405393162604161805313121f2c003845d0b0a0172029c98709ed01064c58981008225f4029405180ee25a435c85348083262c03b8981000e0b1402083d305de0b2c0a6806500a2010416e898707a6262422f828d062a1372028c24d04b208ea020c4a108ed00fe08c8076805f01dc531811f1205008e0178d6913160b0c4c38007007e2f44028897d170e008c1538c1119d202bc23b84d511520f1425389891af623c422c8a6506d2128402e83d30b0a1d7422e85ff01121de41398061193611ac020406780c20204531406180ee11dc11c80ad00c211dc11c80ad101201ac197869908fe298a030c7b914c618ec01b892c80bb0e3c05f4023801201b419383230045015e67f806680a3001c385847709421d1405b82cb00c900fe003838f096a28da017c987131613544c482c30f96001c23b80b709420b2c032845c804700fc2244007800e0f4c23b84a0800f001c5f382f109b9001e03b800715fa262c12984bd12f606ec589830305fa01dc05d8b13120a001c57e80ff09460f1425e881712f606ec4c5805104a60c0c54c836900ba01844c48ce9095a11646bd80ad0d4e00bc5c28b870e4a08e44c38c110b6a33fc18080cd0046127424b824917a20acc3e184ab00ae01e41428955070e07240ec86ad19362a5c2208229030a0252011c0cd1316018402888a900ba001c57e8253017601dc4bd8c1119d2262422c8d7b015a175425580c7193610444aa83870392076435687c317a21bbc0118299133a041a017c0a9017601dc25e8b13120a001c57e80ff0946205c4bd81bb13160144129830315320f141b486a700c2262467484591af60b0c05685d5093a261c67f85b504920c045e882b300ae01e41428955070e07240ec808d014e08e460889eb0d5a327464d883113262e6407d802e811b02ec03b805100c212f45898905000e2bf407f84a3102e25ec0dd898b04a60c0c54c8ce9093a261c1248bd10566015c03c82850b6a0f141b486a719fe0c044aa83871af607240ec8c11011902a605482f109b903362538986815301dc05d805119d233fc25e8b13120a001c57e80ff0946205c4bd81bb1316094c1818a99078a0da435389870b6a0c0402e847700c235ec05685d5015208e460884ab018e260c64d841112aa0e1c0e481d90d5a27ac06682b30f621b245e8829f07ee16a2066c7c30426060a063c0770472262425680ad152e264c49d40a980ee02ec0288ce919fe12f45898905000e2bf407f84a3102e25ec0dd898b04a60c0c54c83c506d21a9c4c385b5060201846bd897d00a617945cc87c500ae01e41428955070e07240ec8c11011b01dc028898b12fa014c5cc897b0bca33a425e800715fa06ec58982d90d5a0f9464d82bb07a22f4202ec07700c225ec028898b000e2bf41298ce91af612f4589890501fe128c1e285d5003e1b5c53186e300ba029c4be8b851822014c53281df17320da4353808d17ce1f1402b80c7011a2f9c4bd898b000e2bf436b805d014e2e1460881df1626241407f84a304a61b8c532849d049202a2063c9111ad2009a046c2f109b9017602e82f109b901764c5806112f6017424e824900ee01844c4897b00a2262c5898905000e2bf407f84a3078a094c36b86e30fce)))) (q (q (ReplayFast.packedGroup 6 0xce422d83cf17320cac47880050ed6144427687a715fa1edc01282a90f0e202454c83cb09d21dfc18089010f2625540af8387091a076427a400580ee00a400384770046004405d8981130e13544c4872306520efc206809f080a116c5cc832b11e22f9c1e78339064633a44b680051af616d467f84db06de04ac173847509322bf40bf84e905ca14fc01281550602164c068898106b218641a1847b0cca119416382cf0ac60f2a068cb870186219460881ad0f861e4c52680cd92aa09a4065c38709e9032626a8986818f01dc4be899105d9030e011802908d102e66088a65004626045cc82a7015e23c40e9869510b611e457e8b13054a02e426540b58046260415380af1822299402088f103a62c4c23c8273054a132a044c9810052005c011897d0c320222054c011000e02a2044cb85054e02bc44b81d317322a6415c878701122f9a059c077002e25ec58981bb050d02a627480c2809f01dc4bd80ad023e013c0d88996814f005c03b8b990d2a02543218afd03de1ec436484830769025604a8980813b260400b80770046029c4bd898b01ba2c4403a855d170a03d460882eb12fa0ba442f84ab09520c9404e836b07920b7c3a78157131210f41ea8409092e126c2b78afd024a0d52053c0170046037460880a7012211aa053c0170052008c03b82f1131601fc60889c501ba2e144be84cf061e079c10287d707a61e4435a855d01962c4c33b898905d62bf416b845b122619e438088c6813b217c1dc839706a20edc3eb82790555026616e846e812b06741ef409192fa2e141844021817633fc00e802103ea298c0b6408d93060adc0484089930225f45c28098810b004400380bb149a1b1c1b0895502e6107a038ca63019d01ae4c3806b00e2080c029807880e301ac64e807300e101e601480110046001c0048b851626010403a8a8317ce0f3c15380af11e213a44bd80ad130e0e842c585b50bca30440308a9500de1f0c17b4073800e008c0148b1300ea2f9c1e78b85054e02bc478804109d2261c2da8027000e260405d80110052008c03b8cff162601d43e880730a3e2e14020886117ce0f3c15380af11e213a407a897b095a02b41c8808700f2260403b80870de2186415b839112da0c8429a866d03e21ee4438830b068a252a03cc127129201e405d8023002200645218c1104f6033a03cc0cf028236246c58a4312aa2334087841f09fe0b3411a823d182227ac4818175009901d60118b8501ea30442354073800e008c0148017002202ec5c28b13008221845f383cf054e02bc47884e901ea25ec25680ad130e16d41c8818700de057c3e88027019e021c18d831f12da14d4039822d06c61cba038c9810e160e2c02e4027800e004405d8ce910c233fc47187d11292104401389550f9a107c190826880df26041c881870c32298c5218081021a19c441a8503128101ae4c0806b0e160e2c02e406b9302001c011802900222f9c1e78c110062299427488a9007a110411c8477130e186415b839112f602b43ef853500d622d403789810742080c27d406f993a226443083a704a2037c073800319d2201c519885301e101ae011801112f602b4608839115fa0b6c0c380ff19d2019c23580c280c3260430c88b509f5014e4c0870b07160a6a024c2f109b9011e00b8077130200f411c839113c2020412b81cb04ee17ba020c023120a02bc07a81d31822299201bc2a7006e0802018c023006100ee58980f501fe00de44f8b86806323c410b8461015d00ae48080f0805312f403b402397a2005e0038046802332c4003c0770176262c1618007003600743cb85d512d21b6400180531ad201045cc898118221c2c0088567101a00a4377859d01e60e3c4be8b8715fa21943718a65130e008c00b8061005610b42ec402b8992135c588856d17ce1aa42c2853d1af612c40c186a710a6110432e80ef019d00a60188ce9005202b45888041173200ac5c38a57016a2f4403b8041000e17542898c1100222e642b381d314ca1c5436c856f0d4e2604385800300a635a44c384d50986217c6bd87c3038a19744298026806301dc015897d000e175401480b513021c2c26680ad1386021c4c385ff0246144c1ec402b80ee001c2ea8029016a26043858744805301dc4c0898b000e1754014838d010e261c011803100ee001c4c080290baa0e34043870b0c321314015823f0c1100c64be8037047200ec2ef80b30af2143426d4029805201dc4c080070baa1c2c1c5805c8053261c03b898b00520b744c484591302001c2ea82cb05de01946bd83d312fa22a411c803719d211dc5e880111822000c0eb839308d60ec43e68077182200440208b990ace2f440e98a650e2a1a9c00385d513021c2c4c582c300a635a407882bf0c1a1de464d402988ee1282008c981000e1b640208b99033a11843214007800e11dc25040079302004400382cb05de0e3c51e89868023261c6088bd100822e64195898b0022014c4c084d500d6074c53287151af6001c42f8513006233a43858d69004600a423586a700e201bc0188bd10022298c52180770176262c0208b991302001c0118b1110ae035c0408cff18220cac029806b03a6299438a85b5125212f423b8ce91ad205840b186c9045e15bc57e86a70602252402482f117ce1f0c32e82f9050a255420f82690aea0aec1418c9a80df) (q (ReplayFast.packedGroup 6 0x2a642748a83001e238c06e897d170a304428d85e5149a04542508955059600cc02981d912f62c4c3b081bb0d3d003e0148023002202ec23b80071732002c195898703ae23c45f384d5131200340168afd004a1e1c54c84e901a235ec2da8cff19d206b4180879312aa00cc0ec86c7002626044c3800d002a003c11c81391732090401c84770046260460881d70bca1f0c0218981116a13b406a40438d22014c1748159093100e62158196805b26040164033817616ec27a401588ee008c00880bb0b162e64195898703ae23c400584d51af616d467f8c9b006e1a94355801508ee005c00380230052004405d89810b162e64005832b130e075c4788c9b0d4a1aac3998be709aa35ec67f80dd12fa23a42f285cf01122bf443080d11822146c09381bd04fa03b44aa80ca802b33a41808015047204e40538c1114ca11ac3e88411019900560118477002e001c00880bb1302261c2da8cff0b162e64005832b03ae23c464d86a50d5633a418084d51af612541968afd120203443c987d10199003e23b898100ee005c0068005130e13544c483bf0722090425084750596224c446849d0bd2003c04380dd12fa050c029897b015a010c1d3823f01b618aa007c077002e11dc0038987001e11d40e682b709aa262400683f10e66004c39e826b088e1edc00a8011017611dc0148077000e260401182b7130e13544c483bf001a304467481d7002604e40258239014e11ac2da8cff17320cac4788a65035a1e4c4aa8d7b001613a4180838709ea076436389eb07e2003c0e6873d04d6111c3db800508ea12742f4879707222f9c1ee81dd080a1d3c04f81fd08e21dac26d8afd00fa2424071856a802b084441b89c90eee1faa007c98100ee005c23b8007001a261c26a8989077e0adc21c84ad07e209041c887331732001467f84ab001e004c11c8991002a0fac1ee8447080a1edc115874f0b7a01ec41b873d0eee027c0cd4015802e01dc09c8239074611340fb826b04562432009c0070046005c23b8011017626044c385b519fe2e64005832b03ae23c46088a6509d233a4180858b09aa35ec28d837d149a0d84066400f8046004405d8077002e260423b800700160cac0eb88f118222994274858b09aa35ec2da8087091e037404e8505021209d44be851b1506238c4748a4d022a25541c384f501da003c26c8a0304a207cc14a823f04ba12943ea88d7128e182444487710ca21962007c981002e01dc4be8087072200e44f3804506320c7437a89ad117617f43a9897a801b12b423b80770046005c0088007017626044c381d717ce0034080800f170a0a9c44b8787193a179404488611732002c19588f109d2260c12084d51af616d467f84ab05ce128423a8c1108da146c0d58893111a0b9411085d7149a025c4aa838709ce03b434d8cc5198e1efc0cf87c1135e229a007c01700ee11dc003810113060adc1c8898709aa262411c80dd115207ac4c8873d008e00f412687590e6a0e4c007880708ea1eb41f887ed0c61003603b801700f6003410883eb06b900360038077002e003423b80230022001c05d801700ee26044c381d717ce25f45c282a7112e1e1c64e85e5011221845cc800b065623c427481cd1306090421c82b70722001426a8d7b131216d467f84ab08ae30440d5846d0a3608843e885d7012e25541c38032801b073400a8013001a260c15b8391000a261c26a8989077e12ac1f8817d095a06042928293052210141f083dd09a500ce27380ed0d36123c034400580ee005c4c384d513120efc255896d081a00144c18c9d11320e4415b843904e213f42d980c1066200cc04980a306261014227845b08ae08d402c8017002202ec23b80ab0d5625f42f2808910c2049c4c381d7170a0a9c44b84d51af616d467f822519d228cc0af87930fa22554134838703910166291805900f6031202cc077000a260c4c384d513120efc2068439056e09c419880a3080a0ccc21581da800b01dc23b80110052008c00380bb130225b44c384d51af626242da8cff0742001402c825b00260b5c4c881db018e2e645c28c11033a15b403085e503860cac05a81ab05ea075c0298afd0f862a0c4718be712f62c4c526885503761a7c3c9876112aa0764065405980ee11dc4c08005130e13544c4840d077e12ac3ac80d704b201ec07080bd08b6127424b849b080a0aac1658893111a11f43d7881f07ce25f411f8a210de20ba4277805901b218cc4bd811102261fdc3e980a481c301dc4c081cd00f60964006898701aa03841c6839900fe15a40fe816a81c300a40118477002202ec00380171302261c0eb84ed15fa03445cc800b065623c45f384d5131200943c38a9909d235ec2da8cff19d20c040d6879312aa0e1c27a81d9091a1b1c03e851a81af11dc00889810176005c0148023000e261c26a8989081a25b46bd85b519fe0934176825501ae01dc23b898709aa26241df80bd093a11d206bcb990bca0cac00581d709b623c45f38afd0256009427480d708ee1294165805281af25ec589869103760acc0af8c1113d62a0c4718a4d10aa1e4c4aa838709ea0764134876101ba0b4a068c02900462f9c26a8989004a1e1c06840d588ee06da068cc111389001603b80230052005c00389810176261c26a8989081a0efc6bd85b519fe1c8c133809f06520c8c2028be719d2) (ReplayFast.packedGroup 6 0x20cc283802700d2283c674838d010e017c4c3802100ee005c058402189aa00b42128d7b004101a60028d6900ca014c2c580011732002c01d88f1182229940258507004e20cc20d802500b2107a009c983193a22640348013010601da036c001173200ec4788c1114ca00dc01c8069193501ae0018c1114ca08e405680011732002c0028d691306327415b803d002601ac03f807680d7037c00b813100ed019617884dc80a70004035805312fa2e1c032406b93063274023806912fa2e1400e8023035501a600089870722000c0568239007a30443ef809500b501960008b99001600ec47880030172012c608873317ce00146b4898719fe16d426a802d00a235ec57e869510ca030c0238065000e238a032cc9b004e0b6c008801700d9014e002820300a6261a031c38b130100d600b803480c306744c040098012001c17b405d85fe260202dc02308d5016605d81d880ab005c157405188ee042a005c0230015013e003802305e9012e00384e8808f00443e840458046087c03b404380461f0a020c74b130100fe003834e8077008c195403980222a0a01bc01110c100ce23b8392806311dc250402f8046074a015c477139100a60328980804f02ec4a440258176255200fc2e91301007630c898080371bc44c0400f8e162602006c47708e5000e05b84771302261c4bd885f0a261c2c25082cb071e03da000c47700020f4c2504001809200a400b800313060adc4c384d5131210cc4be8b850136008c0148011000e01dc0018983056e261c26a8989086625f4000815308b600746bd8c9d182200c4532886117ce0f3c27480051ad21f4403580bb130e13546bd825f0036007c3dd80708003008c5898905015e0f140018983056e327460880051ad201240188a65130e13544c4843300ea004c0088007004602ec03b8477002e260400680051ad2000c4c1897b130e16d460880490062299467f8b13120a02bc1e284e9056e13544c4843300ea238c4a48c9d0fa22e144be8d7b10c22f9c02a807f049a00040128077001225ec0568003130601540068399070a12ac4c384d5131212b40a980490496003c00c802e804b0ecc4aa8285092610dc1658a950c320282009c007130e13546bd85b509d233a4013869d0151003603b8003193a260c02482b7130e13544c4843312fa35ec0028d69039604b40394003800613544c340039302000c15b8989086625f4009870b0019004e00182b7131210cc6bd8049000a35a44be820300f1003e03b897b015a36246c58a63119a04143dc808f06e20d1403186c307ea0ad2001c0770012008c00880bb0e66162c60880051ad2326c01b80af078a0d4c355800f12fa2e1c0b7814d000625ec589803b015a092c0d7804110c2004c4c48d7b02a6116c25685870bb610fc00a8399070a012423587d1019e298c01f8902802b001c4c38ce900ce00aa001c02509ba260403b84ad001e004c00a82ef059601944be816f1312116c2ed843f0616054c24e808b13421d3c0198003003a202a019c8df0e82284412e8081007e1ed428484170712046c00389810e66261c42f84350776207c26d85590eba034c3e78422804b362c05d80110052008c007897d002a06cc5c3858b1936304401b80af078a0d4c35580051ad2261c0248be7006229944308127129202644aa828510661f444e281d1005a2bf200ec4bb022d005623b8472802713544c3400f88ee1ccc0028013001e0b741a088b30555003e23b8077001e004c22d800504061ccc00a849d011626841c1874f13021ccc4c3885f05361564211870f0f9e07541d8401588ee11d2007c011017611dc0118015001e173c57e80050b16326c6088037015e0f141a986ab1ad225ec07f81d314ca218400e8989130e33fc09385b5129200941558033009211aa019c011130202ec03b89870b6a33fc25680ad000a35a43e882450f26255420f809904d236246c5853714c60e34307841d0f7208d411e835a804b008c4c080770176262422d824b182212741788907040e11ac047824504a21e4c4aa839a803b13544c3401580ee054c4c484d5130d004e4c484d5130d003e4c0800f08ee008c4c08011017600742e78afd000a080c64d8c11006e02bc1e283530e66162c6b480490216261c67f8031170a024426a805314ca11ac6bd8b13152a218421387d1048a05a44a4828501da016a007c97b0e1600364c0800504060ba41c5847d01d2093a002c98709aa26241df800d08b6195c011847713022e144be8c11130e179430c81d7000a1f0c007898112fa1c2c1c5805c801f2a5437888b5092611f427584b8800b008c03b898108ee004400380bb19fe261c2da800d18222e1415380af0122074c532897d03ae11ac17a88e309aa26240a982d7000a35ec52681b90f2625541c3800f000e004401184770176260403b89870b6a33fc4be800d1822075c048846b170a0a9c05781d314ca06e43c98955149a0bd447184d51312116c16b83bf1af612ac2c5803303b209a421d81ff095a05e40d3835700ee11dc0eb84d51312054c250847505961274045805308aa018c205861b009e07b2007c983193a11d427381ff093a03b434d8179034a069c1ab806300a1003600b8981002211dc05d80290046001c4c384d5131235ec2da8cff17320cac00581d717ce23c4006858b005a2bf401280d10f0e))) (q (q (ReplayFast.packedGroup 4 0x6c005851f1301002e0058d8b0f9a290c4298885110e220c1d8810f00ba00ac008894f066d00462a789808017003c589800112fa012403a8015193a261c2da805500722f9c00580230099002e0648d7b1732002c01d878f005e012c5c28a570bca00146b48057004e0ecc0128c11002e004404b4007801e2c4c000800312fa012403a8015193a011c009805500722f9c0648d7b1732002c01d878f005e012c2f28b85015a00146b48afd00de02cc00c800710a9006611980270766009414240158026003c4be800d059601240648d7b000a35a403c40138002003c589805512fa012403a803917ce2e64005803b0f1e00bc02585e5170a00146b489831936173c2c58afd008e02cc4198507007e009c3b0841b004a016420f400f8062004c4be801d001e0b2c1778029057d004e0008b9900760194478800f1822004c00a806100c6016c23e8255003e01aa00ac2ef059600a4001800f008208ec12c801900022e6401d806511e2000c6088a6505960bbc014823b05ba35ec005804b115208e40078513015a00146b4898710be00b42ac8051068e17c403e81e3002900664c1808d072200640cc401380ca01b40008b99007623c40018c1114ca002c0028d69002600042c58b99001600ec03288f100063044532804b0472014c05680051ad2) (ReplayFast.packedGroup 3 0x295c0dd8afd008a011c2838027115216d426a804900a235ec5f3803500160212006c001001e2c4c3c78b990076000c0038c11009e00bc53288a9037600146b480c90bca35ec0068001019235ec2f2800f16261e3c5cc803b0006001c608804f115208e405680051ad20e444c3803d0b6a012412b806d00b600440038c110002003c589878f0092016c4c3801d173200ec017802d116a01ac12a80be8023014416d869100ce00cc0218807123a0022006c9831936173c2c5803715fa1a44022804900a2011c0218507004e261c04285b5001733a4004844514c5001e00180ad000a25f400682cb05de004c1c88987000e)) (q (ReplayFast.packedGroup 2 0x1246bd8be700da016c008858b005a061c16d803500ce0022008c007182200040078b130f1e012402d8b99007600bc0358003000e002c01e82390722095c22082b7001a07e2005c983001600b44c3400b930e00146b489830b1600045cc803b001e2c4c3c7802f0006001c6088a65193600dc027800d170e) (ReplayFast.packedGroup 1 0x98b000a35a40008b990076000c056800f16261e3c00388a91822013c0068b8700160e444c385b509aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400042000248000000480000000000008000000084000000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400042000248000000480000000000008000000084000000420000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400042000248000000480000000000008000000084000000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 86, 91, 123, 175, 178, 207, 210, 213, 229, 234, 250] 0x400042000248000000480000000000008000000084000000420000020000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
