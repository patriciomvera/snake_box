import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1aa33462885)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1b22644a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1fe2043f877) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1021fc3c877)) (.fork (leaf 0x1da2f45688d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43b875) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x5a034)) (.fork (leaf 0x1131a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xbc5712e0)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1ba3346588d)) (.fork (leaf 0x1de1fc37867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18a22442883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1762dc59833) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x15e23c1780f)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xc958b240)) (leaf 0x3783f0600bd1742d04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 7 2 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1131c7)) (.fork (leaf 0xf61ac3182b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17626c4581b) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021fc3e879) (leaf 0x105603404))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c236464899)) (.fork (leaf 0x1021e434839) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x114a27)) (.fork (leaf 0x19a2b44888d) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc257d23c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1e43b857) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x15229451885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x18e23c44887) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xb7567236)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1021e420839)) (.fork (leaf 0x1d62b45582b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x13e2644b893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd0599244)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 5 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 2 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x1d21e434829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x13a26c4988b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd216428849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1021e43a869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x78070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1e23bc7586f)) (.fork (leaf 0x19623c45883) (leaf 0x11662526c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbf57723a)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d432835) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x10be10266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb45612c0)) (.fork (leaf 0x17a2d452835) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x15229c14827)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x10c15f) (leaf 0xccd92242)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x11621441803) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1c2374688cd)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf35df258))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x3a05406805)) (.fork (leaf 0x1d22a452889) (leaf 0x15369f53c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1a625c4a893) (leaf 0x11d633270))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc5d84306)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1dc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15224444885) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba15429815) (leaf 0x11c808)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1aa34c2a853)) (.fork (leaf 0x17a2b45582d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2644b887) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd2d9e33a)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ca35462885)) (.fork (leaf 0xf21a432849) (leaf 0x124818))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f23d46c879)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x400708de1b834050060)) (.fork (leaf 0xfe1ec3783f) (leaf 0x130830))) (.fork (.fork (leaf 0xb212423845) (leaf 0x19231444885)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43b869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x43)) (.fork (leaf 0x16e2a453887) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623c4688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1e43a865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18a22442805) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11a804)) (.fork (leaf 0x17a2d459835) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18210418821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xcb58f240)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 66 [68, 98, 2] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3ec758db)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea394718c5)) (.fork (leaf 0x14621c42883) (leaf 0x106605408))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1e2304588a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1c23644c859)) (.fork (leaf 0x1f21e434839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10a20c02803)) (.fork (leaf 0x1d22c4548a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e23bc748b1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15a2a452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15222443885) (leaf 0x10f617268))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb8d6a2d2)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1fa2043e875) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x19231c24847)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd1d9c336)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x19e32463847)) (.fork (leaf 0xda1ac3182b) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x17627c4d81b) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1d639c71863)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x131832))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1f21e43a869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x7e07c)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x15a2744688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc157b2f4)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e2384688cf)) (.fork (leaf 0xfa1d432835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1c62ac51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a454869)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0xb65652c8)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1021f43d85d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x13225442815) (leaf 0x124641274))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xced96242)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(prev h 1 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1d636c6584b)) (.fork (leaf 0x10a16d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1de39c718c7)) (.fork (leaf 0x12622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda17426845) (leaf 0x119882)) (.fork (leaf 0x1762d459833) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d22a444829) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635468))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xc7d8830e)) (leaf 0x1fa3045e8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x42004)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13222442809) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbb56f2dc)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1ca38c32863)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1181f7)) (.fork (leaf 0x1ae2644b817) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd45a1246)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433829) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10a133) (leaf 0x1f23dc6c879)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x13225444885)) (.fork (leaf 0x1da2f45682d) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc3a859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5d03a)) (.fork (leaf 0x15229c51827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e23b45686d)) (.fork (leaf 0x3103205409011221842008) (leaf 0x114621440))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ba3344684d)) (.fork (leaf 0x1de1fc3782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18a23444885) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb2d5e2ba)) (.fork (leaf 0x17a2d459895) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1a624c29813)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a2644a893) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021fc3c841) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1f23846c899)) (.fork (leaf 0x1f22043c859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23bc768d1)) (.fork (leaf 0x19a2b446885) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc357f2fc)) (leaf 0x1fa3045e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e238468891)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xf21041c835) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x15a29451885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14e25c47887) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xb8569236)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1021f43a86d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xa213424845)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16e2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd159b244)) (leaf 0x37c3f85f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 60] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1151c5)) (.fork (leaf 0xf61b435863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1762744d81b) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d639471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19216424809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1f23646b899)) (.fork (leaf 0x1f22043c875) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf3)) (.fork (leaf 0x16e29c51887) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23bc7386f)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xc057923a)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1c629c51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x10c611420))) (.fork (.fork (leaf 0xa213424811) (leaf 0xb55632c4)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3546689d)) (.fork (leaf 0x10c17b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf21a41c829)) (.fork (leaf 0x15a2ac5182b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2644a885) (leaf 0x13a844))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(prev h 1 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x19a32c4584b)) (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x110a1f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d239c718a7)) (.fork (leaf 0x12621441803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10714b) (leaf 0x1c237c6e8db)) (.fork (leaf 0x16e2d459833) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be36c698cb)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x11e21c07807)) (.fork (leaf 0x1622a444829) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11de34466))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc6d8630a)) (leaf 0x1fa3045e8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1b235469895)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a2b452885) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15226444885) (leaf 0x13583a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbad6e238)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1b634c2d853)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x123896)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 4 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1aa31442845)) (.fork (leaf 0xd219424829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1b23244c889)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f21e43b869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x64048)) (.fork (leaf 0x16e2a453827) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe57523a)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1e43a835) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3745e87d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18a2944a885) (leaf 0x133836))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xb3d60234)) (.fork (leaf 0x17a2d452895) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1c23746689d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18220420821) (leaf 0x720d414825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a2644a885) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10815f) (leaf 0x121812)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b43282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12622c42883) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1e22c454831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x9211404805)) (.fork (leaf 0x1d22a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23b4748d1)) (.fork (leaf 0x13e23c4380f) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc4581300)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1aa34c49853)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15a2a452825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d638c658ab)) (.fork (leaf 0x15226444887) (leaf 0x110619268))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb9d6c2d6)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6785f)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13422805) (leaf 0x19a32c2684b)) (.fork (leaf 0x17a2b45588d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13e2644b817) (leaf 0x128649276))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd259d338)) (leaf 0x1822fc5e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 71 [67, 79, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1ac3182b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1d638c51863)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x104e02262))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1822c4568a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23646a899)) (.fork (leaf 0x1f21e43a859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23bc6786f)) (.fork (leaf 0x15a24446885) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11e88c)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ea1f43a835) (leaf 0x128820))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x12e23c44887) (leaf 0x10d613424))) (.fork (.fork (leaf 0x109151) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1151dd)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf21dc1c837)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1141f5)) (.fork (leaf 0x16a2744a885) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x122814)) (leaf 0x1fe2fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1181cb)) (.fork (leaf 0x1de1fc3786b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x1ba2744681d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee39c718c7)) (.fork (leaf 0x11a22442883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x16a2cc51833) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x12223c0880f)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1a626c49883) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x120810)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1ea354698c5)) (.fork (leaf 0x106a0b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x4e01c)) (.fork (leaf 0x15a29442825) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x19226448889) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xbbd702de)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1fe2043f87b) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1b22644b895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xd4da2246)) (leaf 0x1ca32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ca33462885)) (.fork (leaf 0xf21a433849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x108133) (leaf 0x1f23dc74879)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1021fc3785f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1021fc3e87b)) (.fork (leaf 0x17a2b44682d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc3a869) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1e23b46686d)) (.fork (leaf 0x19226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xbcd722e2)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1fc3784f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18a29442883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (.fork (leaf 0x16e2cc51893) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x19e23c2780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc9d8c240)) (leaf 0x1121bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 118 [120, 102, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xd618c2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3e841) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1e2304588ad) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1c236464859)) (.fork (leaf 0x1f22043c869) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1131a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23bc768e9)) (.fork (leaf 0x15a27446885) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc2d7e23c)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1e43b837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x12e23c43883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb7d68236)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762ac5182b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x13225c49887) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1131c5)) (.fork (leaf 0xde1b435863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ce39471863)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1622b4548a5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a859) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x73)) (.fork (leaf 0x15e29c51827) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x19626c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xbfd7823a)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c62cc538a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f23c474869)) (.fork (leaf 0x3105209411021441004) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d622c2)) (.fork (leaf 0x1ea2f45a895) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x104a07) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x820e418829)) (.fork (leaf 0x15a2ac5188b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13a2644a815) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [81, 87, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1f43684d) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x10f1fb)) (.fork (leaf 0x13a2544681d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1d239c718c7)) (.fork (leaf 0x14624c42883) (leaf 0x132834))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1e23b4688cd)) (.fork (leaf 0x16e2d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x6a0940a805)) (.fork (leaf 0x15229444829) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1a625449883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6585308)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ca2a452885) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19224444885) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea15429845) (leaf 0x11c888)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c4f85f)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x105145) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1da2b45588d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x13225c43817) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x123816)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432829) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23a46c879)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb214424847) (leaf 0x19a31446885)) (.fork (leaf 0x1de2c45788f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1f22043c877) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19623c4688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1e43a855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18a25446885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11a884)) (.fork (leaf 0x1ea2d459835) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1c628c31823)) (.fork (leaf 0x1762bc568ab) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a25449885) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xcbd90240)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17a2744d895) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ea394718a5)) (.fork (leaf 0x10e21441803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1c2364688c9)) (.fork (leaf 0x1822c454831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x5209404805)) (.fork (leaf 0x1622a453829) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x15a2744680d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc458123c)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19222443885) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb956b2d4)) (leaf 0x1ee2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xfa1d43685d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf21a42c849)) (.fork (leaf 0x1622b45588d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x127e48276))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd259d244)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 5 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 9 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x19231c43847)) (.fork (leaf 0xf61bc35863) (leaf 0x12589a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17626c4988b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce38c51863)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1822f4588ad)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d42c839) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7f07e)) (.fork (leaf 0x16e29c43827) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x19a2b44688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11e80c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f23a4648a9)) (.fork (leaf 0x11e22443883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x107151) (leaf 0xb6d662ca)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x1fa2043e87b) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf21d41c835)) (.fork (leaf 0x1762b45582b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1111f5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 1 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x10c16d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1de39c718a7)) (.fork (leaf 0x14624c41803) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb0559232)) (.fork (leaf 0x16a2cc51893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xba1340e80d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xc8589310)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba35469895)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x4c018)) (.fork (leaf 0x1ca2b452885) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15226448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbbd70238)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1181df)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ce38c33863)) (.fork (leaf 0x17a2c45682d) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xd45a1340)) (leaf 0x1aa32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 10 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x19a31442845)) (.fork (leaf 0xd219c24829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10b133) (leaf 0x1f23d474879)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x15229444885)) (.fork (leaf 0x1da2b44682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21dc3a839) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x60040)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1da394668ad)) (.fork (leaf 0x117189) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f23c4748e5)) (.fork (leaf 0x18a29444885) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb355f2bc)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3e47a875)) (.fork (leaf 0x13225449885) (leaf 0x139842))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xcad8e240)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 3 1 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x11719b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021f43c841) (leaf 0x106605262))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1f23846c859)) (.fork (leaf 0x1f22043c839) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1622a453889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23bc748d1)) (.fork (leaf 0x15a2344280d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc3d8023c)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1e238468851)) (.fork (leaf 0xf21dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13222443885) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xb85692d0)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1021f43a85d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xca12422805) (leaf 0xda19426845)) (.fork (leaf 0x1622b4558a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13225c49817) (leaf 0x13b846))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd1d9c244)) (leaf 0x37c3f8600bf1742b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 9 5 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1181c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ca38c51863)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x103e00260))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d434839) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x7c078)) (.fork (leaf 0x16e29c51827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15a23445885) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10c159) (leaf 0xc0d7a2f2)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c62cc558a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a464869)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb5d642c6)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1aa2644a885) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xce595242)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 1 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1d636c6588b)) (.fork (leaf 0x10616d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x17a2744a81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14621441803) (leaf 0x108609264))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x119802)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd212414809)) (.fork (leaf 0x1d22c454829) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1a626c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc758730c)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1ba354698c5)) (.fork (leaf 0xee19c2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x19226444885) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea15429815) (leaf 0xbb56f238)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1101df)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x17a2c45688d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x112a23)) (.fork (leaf 0x16e2644b817) (leaf 0x12964b494))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xd3da0246)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 10 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21a424829) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f21e43b859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x6604c)) (.fork (leaf 0x1ce2a453827) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbed7623a)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1f43c875) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1c629451883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3105209411822042804) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb4561234)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fa3846e89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x720dc14827)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d45a875)) (.fork (leaf 0x16a2744c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0x10aa13) (leaf 0x121892)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1b63346584b)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x17a2744d81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0x14622c42883) (leaf 0x107607262))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11221404805)) (.fork (leaf 0x1d22a453829) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x340580a012223044010) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16a2a452885) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13224444885) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215429815) (leaf 0xba56d2d8)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3846f89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1da2f4568ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2644b887) (leaf 0x128649490))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd2d9e244)) (leaf 0x1822f458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 7 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0xf61ac3184b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x105603262))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1622b454891) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1f21e43a839) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x670ae13c24045086)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23bc5786f)) (.fork (leaf 0x15a2744888d) (leaf 0x1378be))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc1d7c23c)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1e43b867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1131e9)) (.fork (leaf 0x14e23c44887) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11b886)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x15a2ac4582b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1161f5)) (.fork (leaf 0x1aa2744a885) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x122894)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23c4748e7)) (.fork (leaf 0x14a22442883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (.fork (leaf 0x1762dc598a3) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x120890)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ea35469895)) (.fork (leaf 0x10c177) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x54028)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1922a44c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xbc571238)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1021f43c875)) (.fork (leaf 0x17a2b45282d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b22644b889) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xd4da2342)) (leaf 0x19231442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdae1b5836d86de2f1a1b5c33b06d70db45db401181ba004219dc0dd06770dac5d240dd81ba0cee1bb8b9081bb0cec06ec02101bb0da406ecb7b01bb2df406ecb7101bb2dcc06ecb6301bb2d3c06ecb4901bb2abc5a54011802203761b580dd86da037600b80dd86e603761b780dd9862037660480dd982a037661780dd9836037660c80dd974a03765db80dd978e03765eb80dd97da037660180dd97ce03765f480dd97ba03765ef80dd97aa03765e280dd976a03765d180dd973603765ce80dd81ba0dc63148a7c802f005c1b8c37317b1005e00b837186de2f2200bc36d002f005c5dc436d86d60db61ba8ba886d70dac1b6c37717250dae19d836b86e22e0219dc02106770db45b2402196ba008619d8b5e80230044010cc09182d0046010801186ea004600b801186e600461b7801186ee00461b68011980a0046603801197e600465fa801186d600465c98011975200465dc8011979200465ec801197d600465f6801197be00465eb8011978e00465db8011974a00465c8801180220dee5b2837b96f60dee5b9837b8bf629ea008cb5d002300445af436b86e20dae1b6836b96fe0dae5c0836b96e60dae5b2836b822e2d7a010c36b00430dcc010c36f0043005c010c37500430ddc010c37100430db4010c36900432fbc010cbf100432f74010cbd900432f24010cbb900432e9c010cba900432e6c010cb9300432dfc010cb8100432dc4010cb67004300841bdcb49169d0dd61bb837586ea2e521bbcb8906ef0cf45c5436b86e60dae1b58bda86e72f341b9c003179d0dae1b7836b86d62f2a1b7cbbd06df0d245df436b802e0dae1b58bba802f0dec00bc375002f2eac00bcbad002f2e6c00bcb95002f2e2400bc01717150dae1b5836f86f62eba1b5c36f06d70dac5cc436f86e60dbe1b78b8686e70ddc1b9c37316dd0dde1be837786ee2d6a1becf5106fb3d3c5a3437b86d60dee1ba8b9686d70dbc1b5c36b17090dbe1b9836f86de2db21b9c37706e70dcc5ac43779e9e0dde7a68b4486eb0dac1bac37117050dae1b7836b86d62daa1b7c37306df0dbc5ab43739e9a0dce7a58b4286e30dac1b8c36d16d10dae1b7836b86d62d521b7cf4b06df3d245a0436d86d60db61b48b5286d73d241b5cf47167d0da67a383699e8a2cf21b2c3651e150d9e784836595263c1a005c00b1ba50d8e0058dd086c3002c6e7435f801637321aec00b1b950d6e6e4800b9512371a004c00900172bf4005435980120d6657d800a800f0024003caf900150016002800795ea001a1aac00506ab2bcc0034351800a0d465788006869f00241a7cacb0015000e0028003958a001a000c00100072b0c001434d80020d365608002869700041a5cabf00050d260008349957a000a19ec001067b2ae4001433b80020cee55a800286732a5419cca8b154d0cde549833795122a92195ca8b06572a54551432995120ca65498aa0864b25ac005432392ce002a17ec93d00150bd649d800a85e724e400542f1926e002a175c93500150b8e495800a85b324a400542a9924e002a152c00b054b246c00442a380160a8e48b8008852b22e40034293916e001a141c8b5000d09e6459800684e722c4003426b915e001a12fc8ad000d0916445800684872224003423d910a001a118c883000d087e43f8006843b21f4003421b90f6001a10cc879000d085643b8006842321cc003420d800e083643880048413001c104c86f0009080e003820390da00120ffc00703ff21ac00241fd800e07f6434800483f7215400141f790a2000a0f3c71500050796389800283bf1c4400141db8e1e000a0e6c70d0005072e38580028393196400541c78cae002a0e2c655001506fe329800a8373194400541b78c9e002a0dac64d001506ce325800a8363191c00141a38c86000a0cfc5bf000d065e2de8006832716ec00341858b72001a0bbc5b7000d05c62d9800682cb16c4003415b8006056e2d68000829b164400141498b1e000a097c58d000504862c48002823f1594001411d8ac6000a08dc561000504662af8002822f157400141158ab6000a089c423001104462108008821f107c004410b88320022084c4170011041620a800881ff0ffc00440fd87fa002207dc3fb001103e61f9800881eb0f9c00440eb87ca0022074c3e1001103961ef800881c30024070c3dd0015037e00480df87b6002a06dc00901b70f6400540d9801203661ea800a81af002406bc3d3001503061d3800481730e9400240b187460012057c3a1000902b61ce800481530e6c00240a7871a0012052c38b000902461c48004811f0e1c002408d870a0012045c381000902261bf8004810f0df4002408586f60012041c371000902061b7800480ff0dac002407d86d2001203dc00500f70d9c0034079800a01e61b2800680ef001403bc363000d01d6002807586c2001a039c00500e70d7c003407186960002033c1c500010176090800880b7047400440598232002202bc11700110156089800880a704440044051821e0022027c0fb0001012e04880048083023c002403f811a001201ec085000900ee041800480730204002403780fa000201ac001006b01e40014033800200ce03b8002805f0004017c0750005009e02e800080470164000401b80aa000200bc053000100560278000802300f4000400f806e0002006c0350001) (ReplayFast.packedGroup 6 0x24fc2e4c9750671170642f85c190ce16fe19f8a8e8b7b26ec2decb2d136d16ee0b683368b7329ec2dcc57f0b7322ac30144cd930a133621884cd8b3e26ca263c4c7099b133454d44c7945e131e54c84c7898e2a121a0c341151d16de5098a9688db1174236c46d152d02a63068a7a8107020c054c0a9007300e419445b5941a2a5a2d9c9550b6725442d9ca8d0b630e3c54b424f849e2a0a256c4ad152d16b61448a848b5713b454c45a7877a169e1db85a7920a167e42f8a8e827f29fc09fc13b027f04fc2cfca790b3315d435d45939536164e4f285938f9e29d22c8c2df067d10a654d8429853e10a623184288b1f225c2c7c88f0655163654b858d929e2832076c0ed14f9162e541858b8e5e162e3eb878a8b13149c54c435786ae26d218bc3171519159629382ce8ac7264c2b1c98b067115864828561920e1586464856191ce0caa126c24d1505157e14b82d489071a0c241455d8b3215762cf8a9e89e72a64279455b953213d22abc721152115363fa854e8a8b11742a2c9e50a8b2a0c2a2c291049514ee54c853b8a4614ee25e853989ea14e657784f28a3f148c28ec29705a5146e4ca851b93220ce20c4c18914fd092e1258a8289b3254426cc4d914fd0e361c68a968a2300a453c44fd89fa3a0227dc4fb1dad141e27e8e828a0313f474244ff89f63b6227ece7b09fb0d5473e44fb9da613ee1ac8ed489f32a0c27cc29f049513be54c84ef898a13ca24ec6d90939132e2658e9889d7132c74d44e989963a72168c29705a1139e29184e787322a6a1f7c00707dd1396060832889c31ca44d9425384a62a0a1dcc8d707732a641dcc3b9151d137e1a88378863f219c18fc863063f0c7c546418b831629fa065c6150197032c54244dd8f76088226dc4ed15310c7618e8a8c86370c6c54644d992a213664a9818a810b2a6c042c08509b3022428d44d789e62a62269c4ef1531134658a870884032a14100ca8304031d0410041698d1a05a60b48a8289973a4c265c0051d29132620483ee897f07a41164411882212fe4ac8a7e8953284454b44a591d20caa251c8c30947235419544a194fe128609384a182a206420e9c1d309431cac53f41df9536077e53a81df94e6077e0ef84a183f62a7a24fca73153512763688338893722945084499953612665378499852629d224bc72d152112564a38a90892726d4548449184860caa244c8e10655121e54184878e62121e34b878a890b0cac242c733090b17943c444838d160ce2240c9450903253419c447b8da611ee36e833888f3155c53c447591c211d6460890a88bb27b422ec9e708bb2a0c22ec4751535116e25e84f288b3216c54744579522115e4ab845790c626ca22ac57f0d75114e1dc84ec88a319dc228c6630671113e335844f8cba0ce2226c4bf089b28bc54d444b832a112e0cc8336889329ec224c5e508931724304443f8a3a2a6a21cc359066d10de5488437932610de49f89ba809b29ec026c045009b013421bca79085f175430144298a362a6a211c86308470e1c211c38f15190946541825184ba09460af82508843284454b432186422a3220fcf431ea500060008e54883b0004729441b8002394220cc0011c9d0dc61b88d06882f0dc4682441586e2340a209c3711a010ffe1b88cfe87fb0dc467e4011802232421bdc37b18f50fee1bd8c7887f30dec63b43f786f631d21fac37b18e50db61b68c5887e70db462b43f186da31521f6c36d18a50fae1b68c50802f005c62343e9802e31121b5c36b18510f9e1b58c2686770cec5ff43e586762ff21c0c38117c50f8e1c08be086e70dcc5e943e186e62f421b7c36f17850f7e1b78bc081bb03745d9437d86fa2e821eec37d173d0dde1bb8b8e87b70ddc5c6402180422d8a1ecc02116c10da61b48b5087af0da45a743d59e8a2cea1e9ca9513e90f3654a89d687932a2c40f43c5951620421e1ca8b101d0efe54984d087772a4c23d43a9952611e2199ca8906650806549820080332a2400c43a7920a0e9e48383a784360e9e59a832a874b094454143a3852209421d0ca910743218c4da4191832229fa1cfc857073f265c4de439d813e0e7604d839d8c060e6e2bb8a7887332a5c1c6c9e5141d0e2e1698a8687131a141c4c68f06710e1e546838790be0e1e4338387951e0e1e16f8316870b09941c2c263070b29ec1c2ca97070b29fc1c2c8a5070b2544506438395220e0e42f8383930226ca1bfc00706ff10ac1f740019c9200060008e4a86e333e41b8c34d19f5005e1b58017985a005e00b837086d70cec1b5c36b06fd005e1b58017802e300a19dc38106770cec5f2436b86760dae1b58be887032f741c0cbdf013f027c1c0ca7d0703174c53d409f813e0e0653c83818bb229ea1bfcc0106ff3024609433b86760dfe1b98bd486770cec1bfc36f17890cee06e833b86762ed206ec37d01bb03745d1437d97360df65ce806b80d60df62d58a7c80d701ac1bec5a714f100461bd8011802231f21bdcc6f06f70d3c638401180220dee62f8c6c80230db4008c01118b50db6626836d8696313a008c01106db0dac1b6c01706db31241b6cc4b06db30cc1b6cc3506db0db41bdcbe706f7300c1bdc37106f730ac1bacc1906eb2b2460d4371981230521b6cc3506db30cc1b6cbdd06db2b1c5ef401786d6005e00b8bec86d70dac1b6c37317ad)) (q (ReplayFast.packedGroup 6 0xd64200433f80d60cfe2d2833e80230044654402180422de2447c02116ed1dee3bd8d0c911b1dec687488b8ef63442444cd671ad5221e6b38d6c910b359c6b448839b1e364a43fcd8f1b2921f66c78d908eeb1dd46d1487b8eea369243cc7751b411dbe3b78e748edb1db475247678ece3b3a3b2c7651dbd1d8e3b18ee690ef3c3478846958d2a3c6243ac77b1a2521ce3bd8d1490e3359c6b7486f9ace35c2436cd671ae521ae6c78d9690d3363c6cc48579b1e366a42ac7751b4d214e3ba8da890a31dbc73b484f8ede39e2426c76d1d4d21263b68ea8908f1d9c76848458eca3b82420c7631dd120f63bd8d1690771dd46d5475f8ebe3cb200bc017191920e67868f12906f1a5478d4831802232aa22ac45514fd20be370882f8daa0ce2232c12508cb04d419b445d88ca117622e8a9690572a5c415c8a5142110f621e882b88820cda40fc52f103f14a454f42898c8e0a2240ec0a1044d12c62588a969037228453d437d86fa2a42270c95109c1074e54881d383a6206e0e8881b8da226ca40cca7f1033254440cc7290d7520564d98a909023027c408c5cd10231efc110480f8ac61c52337ca7f0cdf19bc3e8480d8aea29e2405c57b101715b454f460d94f6183653f860d8d7a18363b8860c900f279454d43a387462a0a402c467096d200e12b880385220b523a6c12b0e990a6614882998532200e54d88039506200e4f28a728ff306e419c47f39296158a3f3ca9b0fcf12f454247dd8a0a1f7654d87dd85421b4a3ebc2210faf015411347d18b3229fa338c85f0ce32a3c338c0690ce11f2604b832888db1414236ca9b08db11b43e4c2a114e519c642f86718b8219c616f8a8e8cbf19c432fc65f0ac51ef60f887bc8f7f04ec53c472d8e5a1efe39482d48f7b04a411445538aa629e2150c2a10f7b1f8c54147b9952e1ee613487b9881e12aa393c72715211ed633687b58cce08823d9ca7d0f6702f43d9c09701dd0fa62ba83e98af20fa653f83e9825a0fa23d7c45715191eae53c87ab827608b23d2ca7b0f4b180c3d2c6050f4b174434d479b90be2a421ebca7b07af180c1ebc60d07af22541ebc89d07ad1e26208878992a21e261be878994fe0fa60e8818687af05dc195437b818e0ca21b6c1e906db07d41b6ca8306db27941b6c4830f150da66048c108023004400bc37b002f005c1b4cc5f18d50086010836986d20db61ea836d96720db659b836d87ae0db65a4836d95522d2a00bc36d002f005c1f4c3e707d3306c1f4cc1907d30fa43c4cc330f132b2461a477b95221dee685877b8e4e34223bac7750ef72a143bdc77b0f132a1c3c4cd9f0f130a646ce47758eea1e2654d87899b3e1e263ee8d9c8ef7367c3bdc6251b391dd66cf8775854e36723b7ce6f0edf0d44738476d95321db63b6876f94fa1dbe74f876f877a3a823b6cea10edb0ee474f47679d961d9e0038ecc8ecb3b743b2ca910ecb0df476d47639dc61d8e0048ee48ebf1d7c3b1ca850ec72a643b1cf290ec71134793475f9e521d7e2638f268d2b3c5434acf170d2b1a5439ac46d15351a5634a87358e6a2a5a3aec2270ebb2b34111475384b21d3e0f482268e9b07c411147478b8e0caa015c185065500a60158029956200a20b1ca7f02c71c74325415982c605660ac8a9c8e8b37543a2c7f71bad1d0e33386ba8d632794254407580f601d603c807580ea1ac239ec63b03110236541808d811e023604682488e7712d439dcadd09551ce63c48a828e6f001419547359e2a1cd62328f168e573ce479d46959e2a1a5622e8f1685170a2c54246078c0e29ea0a9ca7902a715640a9c60702a7061434a414f82a6053e0a78a9c86030c0454e415582aa1cae0b383368e3710b419b471595221c564a886c88db31b6454d471397e61c4e2fb8bf48e2309a454b470f99261c3e3468c948e1b2a44386c37d0d911c2e1328a968a9f153c53c46f1813e1bc604d86f194f61bc653c86f18bde1bc62b386068dbb0a5c36ec2910dbb0a6436eca9b0dbb2a0c36cc9e50d811b4e54d86d388da1b02368c95114fd1046131841194fe1046132841192a22a5a1bec95306fb104454b437786ee0df2364c9bb15211b0653a8a9a8d6f04b435bc25904511ad66ea86b5900e375a17ccde705f337a417cc2f90d6b0c1454e45bd8b7a2a42359c1e90d67096411546b194fa1ac632386b186521ac604b80f28d572a14355c1f30d5702f4146469b8bca1a562fa832a8cf301a433cc09b01d919de53b8a9a83ab07c40eac1250445074e0ea81d383a62a1a339ca9b0ce729c4339cb2514ed19864db8a908cb32124547465794e22a6a313c09b14f118163028a7a8c4b189c312465590c62412329c7c70ca71f3c329ca850ca707a454146518e4e194639182d48c9f1e2c541464d91d62422325ca7f0c9715fc325c95b0d75191e05e864781860ca2322ca970c8b2294322c45d1421190e4c0863d90be26da31dc15f0c77054419b44f189e22a62318c1e9045118a6415862990622a7a313c2ab0c4f1f2454242ad8c060ab602682ad8b062a32153c2a7055b0ab4313ca870c4b1f4454140c98192189606583288c3f242430fc231120917f60ab85fd82ba2a722eeca790bbb15642eecb090aa111b623685dd93e62a0a2edc9bd0bb72c744da45d994fa176603480ee8ba72a442e9c5630ba726d42e9c9b70ba7) (q (ReplayFast.packedGroup 6 0x11fa1e7c2af07a10dae157843a81a30f3c068401f879e007a19ac4470669078e22381e2803b111c00e414b88fa052a19dc33b06d51a5619d869491b30cec61148d7867623621f2c3e511ad0dde1bb8c1e81bb037460f48d986ee309246bc0dd18490da606e83688ebf1d7c79a4887910e3cd21b2cefb06c9223677c836489f713ec7784885910a3bc2274c4e91119220e441888c91ab13a475b48d391063ada000ce31000121fe718887e91a338bc43f48cf9bfe385a465cdfd1c2d21ce6ff8e188017002c6f2485390e6379220ac853082921ae429886a90a3214443548c79a623522461cd2f1a9122fe6978d4a86e333741b848bb99be0dc241bccdf106d20c64188cc48023004466143f39062330a1b5c36b07e50f9e1f383f28d2b0dac34a48b987ce1a521bbc3771819037606e8c0c911f3cdc79d43d596920f5227ecb4909f922265a584fc89d713ac77744cb89962222446c4cb1d71222e2658eb2882f105c7574889882e3ad206ec0dd17f10cee06e833a86ef03741bb475f9e4a1d7a443cf230ebd0d96781836486cf3c041b344fb9d8a13ea442cec309f513a673284e89107398c27440019c8e000243fce4500011076721841c90fb390420e441b9c7e106a43dce3d0835106671d841890f338e420c487790ee382243ac8751bdd21de43a8dea86b70d6c6ee487586b63762005cdc5001521ce6e1800a86c737041b148719b7e0d8a1b0cdbd06c121be6dd836086bf36e41af486d9b6e0d7a1aec86d06b90dbe6d9835c86b70dbc1ad486d86de36d220acd8d082921ae6c584148827362420948699b0e104a1ffcd8507fd215e6c183fe87fb36041fe48559afe0ff21fac85507e90fae6bd83f486df0dbc1f5485586de35f2429cd6510d921466b1886c909f3584437484d9abe21ba424cd5d10e1211e6ad8870908b356444348419aae221a41ec83d11110f8e6a9888886df0dbc1f1483d9aaa0dbe1b78d36907734ec1b7c36f1a3920e61b78d2086e333d41b8483799ee0dc21f0ccf307c11dee67883e087bf33bc1ef477599da0f7a1eecceb07b91dbe67483dc87b71dbc1ed43d999ca0f6a1b7c36f07b11dbe673836f86de332a3b6cccf06df0dbc6584767996a0dbe1b78c968ecb326c1b7c36f19051d8e1b78c8687f731a41fd43f998ce0fe21fbc76307ed0e0663183f686df0dbc1c0476386de31921f9cc4307e51a5662083f287e330fc1f84507987a0fc21f6c50707d90dce61c83ec86df0dbc1b9450798760dbe1b78c1c86d30dbc610433b86760da21f2c3e506d10dbe605836f86de2fda1bbc36f17f5008601083768a03223c1bb441f9e7e107a27fcf41083d0f5659b83d489fb2ce41ea436586ca20da1b3c3670d290d961b2883886cf0d9c43b44fb89f62102275c4eb0ec513ee27d884489d713ac3b244fb89fa13fa275c4eb09f513f6764884689d73b1c3b344e989d22122265c4cb1099105e20b876c89d3140427444cb89fa13aa20bc417099514062808e9089fb13f47474417882e3a32280c7750a0113f63b78506882f105c27e47759cda213a3b7ce6b10a1105e734876e86b736c41ad441590ae20ea209c86910a50ffe435885487fb21fc43d43f591061dd21f5c87907d735e443e43e39aa222121b8c37110790f8620b887287bf105443a43dd8826222a1edc3ff11190f663bd83d999c60ff21c0cc6107e90dce61b83ea81bb03741c0436f86de0f8a06ec0dd06e50dbe1ec83e081bb03741b743d987be0f665d883d987ba0f665ba83da87ab0f641eac3d5169920464518a8c82a7054c53d42ad855a29ea2b0c4750ac11cee2e7881085330a5c14c44e189c22a4209fc12d027d190e3218a908acb1594543455f8abe2a1a264c0070991139e29384e6873f0e7c548449b89362a5a1c3c863070d00a60148a788e2f1cec54b45db8bb62a4228fc51f150d024e0018092851b0a345424287850e2a12124c2491505145e28b8a9a869b0d3438b47f1937a2a42324c7f1150d0d2e1a586488f3b1e74542431986322a32255c4ab152d22de5378a9a831f063c53f418d831a29fa0c3c18714fd1e163c28a82916b283c54b48b3942a2a5a3c6c78d15051e2e3c58a828f0f1e1c54143a988ba0ea22cac33d0b2922c600288ba915f00244b7465b869e196a2e1c0030b85146628c8a9a850b0a1454245158a2a2a6a1ddc45d0775212e4258a8e905320a45464827800e24b22a8c55114f10f4e22e83d285af0b5c54342d585aa2a1a361c6c314fd12d625a8a96895f12bc54b44b389662a5a362ca0d152d0b3e1678a8685a70b4c54344f589ea2a6235ec6bd14fd1afe3628a7e8d771aec53f46418d7e29fa305c64114f915662ac8a788aab155453c40f181e229f2301c60314f518263058a7a81e703cc53e434386862a3a1bcc35106f10d1e1a38a8e868b0d1454740ef81de29f22d7c60914f500b60168a78804b009453c4349869216ba412c8271519208e4128a8c8647208c54642f586460bd23a0c1ef0e831d0454148ad8af229ea2dbca970b6f272c2dbc9470b6d131e29184c78a4e131e54d84c7952e131e4f08a0e889b131c226c44d1509225e54888978e42225e3f988978bb6225e4bd85628fe72a443f9c9b30fe71fcc4db488186a222023fcc9970ff3266454f473595221cd6431873592aa26ca17ac2f50ff1117622e87348803) (ReplayFast.packedGroup 6 0x122424f47eb819216b23f4c9e111650a861508a9a8d3b1a744ca432d9c3a0cb61968e1a87a71fa41e9c7eb07a526862e589a18bbe0caa4cfc5330bb9185e30b832a89233254248c15519250c1e6fb83079c1e0c1e716830790fa0c1e730830791aa0c1e44283079d7e0c1e44583079cbe0c1e43d83079c4e0c1e71483079c3a0c1e70d83079c160c1e19683079be20c1e19483079bd20c1e1838de6852b0a5424849958d2e0ce230bc4890c2f278c24f46138c26185e30b8995819226561a88995865615c6448895c8ad315c42b4c5690ff1263e77a898f887a3bca4c6c81f0cb5262644f8654930f185c4c3c6130655260e53f89838d86260e58386bc832b2a140cac1f1032b0654145497f94f225fe53e897f8b9625fe305897f832e15624bec76f1a451e1615082d683271e140c9c1930f1525de446888692db2a3c4b6ce3512db25b44b8cdd512e30b846eb419b9992066e0cd8cc692df0b7c4b7c06d004925b66ef896d90fa25b66fb896d9cc225b6707896d91aa25b6713896d910a25ae43d896b9d7e25ae72f888a82631f1c098c65302632a14098c2ab0749048e0988123824625ae31d89698ec606224b3c09f0c051b9616e83ee8dc71b94371c6e306710de616d837892cb22942d34963939a258e4628963900222024b0c4891255257e42c890492bb1224485495b8b02180a043c31d010f021c18b493b92a224ea4acca9b12b30a9c28b495784860e9a4a9ccc912a720bc663473d95561cf609b873c929b171c4a6c5d709112516541894584b218c249ec047127b15d40c4483596e220d60238b72905b3874416ce1b105b20d4416c82d153d146e77a851b8a363bca49dc37d1277253c49dc301127701345464939992a24e60b08c928603061c180cacf03190bde17b8300926f175449bc5770c0512264738488926b16bc055c0b3015702ac19441fb90b207ee48381fb83f626fa2ddca7f0b7719a43b6416982d216ea499ca8f126701b42c84931952e24c64e58931929a16d22cdc59b125f11ec384480d813e203604d880d901a180a062cc1b018b031460c48359c3a20d641a8e1a860737a4181c3031bcd24b6127892d81fa094a495c90b12572cc448345918b222a3a494c0510b75249e4c184da924b0884492cad70445248e33489238cda248e53c89238136088a490c665124319ec2b149018cd6240632e880e836b06d4480c1b30f1511e648086c8836f06dc23c449182ee1242219c43309b5247e0af8464923b253c1cc41bf837e1e1248dc63b049524664f28738922f096431847f5951a1fd62bb87f58fea0c8a48ac1eb0455244e53e8913812e244e079891380821d72488c09f1223026c2a747478bae1d1a486c81f0ac5115653f845592aa1152425c54f1097212c486c551121b159c486c14d153d23d64b983388a9b153453c46078c0e156245cc3391173158c45cc9e10d8115362bb854c90ef0b842a840a7814e094a3b6ca7f0edb15d440c4763881a1d8e203833687ef3bd41fbc99b1de500863b1802180420fde28383f787f20fde64483f787ee1db61f6876d996e1db641c876d8ede1db645c876d87f61db6645876d99421db665e876d802e1db61f9876d994e1db665f876d91761db666c876d8ef61db6463876d8eda21de66a88778eea21de69688779a5221de43b88f59a8a23d66a088f59a7a23d643588f5909e23d642488f5908a23d642988f590d223d642b88f590aa23d646588f590e223d643788f590da23d66f188f59bc223d66ef88f59bf223d66fa88f59be223d670988f59c1e23d670588f590fe23d671688f59c5223d2481c1c5120714bc481c1c9120714a4481c81f12071fe41a649019666124a42ec2f50c9d056654681599156056654681598fea05664a781598aee21720a7c14f02b3056419b48fb8bc60caa47ccdfb11f337dc47cc8d111f117ce2f98a9e91f3384c47bce0f11ef38ac47bce2711eb21f43f3c87b0fcf39843f3ce5f0fcf23543f3c88b0fcf3afc44247c58f8a1f9e3e787e685e32a44178c93f05e31b24178c2f1116923ce25c88f3898623b654d88ed8f8e2a12474c4bd11d32a6c474c5630d8122b60228a7887370e6c546485d90ba0c8a023c047115b22b453c4607823a181a471c09511c7027419448a78726229e4538a96902f205c71248dd9c0e389246cce071c3d235e6ed8dec86b70d6c6f943eb9bb637ca1afc3eb06bd0dbe1f5836e908b34e442243e39a720f8a1edc3db1a3d0f661ec8d1e90ef0f6c69247658eca333241eccb3199920ee3b28cd2907332cc6694821990a32621f6cc85193d0e061f6838086e70dcc1c04817907a0fd641d835b86b60d761ae83f587ea200e41c880390421db640b83db87b61d9e3b687658ece1d8e3b287638ec60fde1fb83ed86d20fb2280c803150d008601088d881bb140406e43e58a020f9219dc50106751a56280869490eb140446c483d8a0221da41dc50110e90d6e280835a86bb14041ae43f58a020fd241cc50110792086280883a902f140441c43db8a020f6a3b6c5010ed91d9e28087668ecb14043b247638a021d8a1fbc50107ed0fb628083ec86ef14041bb43698a020da2409c50111ad1fae3f589f88d471fac40b468191f2237226ac9a1104111fe4d0881288fb2684351444793421a0221dc9f713b50abe15784d4872f0abc1cb43d1855e)))) (q (q (ReplayFast.packedGroup 6 0xcee66c833b8ef60cee695833b9a8a0cee008833b86e20cee461833b909a0cee20a833b90a60cee409833b867627b61fd89ed991627b665089ed997627b666a89ed8eea27b669389ed9a8227b642389ed882627b643889ed9bc627b646789ed8a0e27b61fc89ed991227b664e89ed996e27b666889ed8ede27b669189ed9a7a27b642089ed87fe27b643789ed9bc227b64f789ed9bbe27b643689ed90aa27b61fe89ed9aea27b61f189ed818a27b64f683d8902730244094a1b934a286a51cca791473026c51cc581147315d451bca79146f0b7c0124a35868228d657283429443148c510ca21153523562aa88d582e2153a227c44f11ab2a4446aca2f11a92766311879c92d32a644b4c5a709b5235654c88d589b623561db88d593022a3a463c11d0aa5113e53d844f9522113e22788c784c6231e54c88c7945e231e29188c78a4e231e54d88c7952e231e45288c79302231e54788c7876e231e46388d585ae235648288d5935a23561cc88d5916a235654188d588ba235626988d58f6223563d088d5950a23560f488d5922e235626188d584a21192463ca7b118f2a44463c44f118f2a64463ca2f118f148c463ca9b118f149c463ca97118f2604463ca8f118f0edc463ca27118f29e4463ce35118f25ec463c975118f2294463ce89118f3bf4463c3f7118f3cc4463cf1d118f13fc463c88f118f221c463c88d118f23c4463c9c5118f3aec463ceeb118f098c463cc5d118f0af4463c2a1118f36bc463c4c7118f288c463c339118f2a0c463cd4f118f0d3c463c665118f27dc463c29b118f0a74463c291118f2a14463cd75118f2764463c9c1118f011c463c575118f15dc463ca8d118f380c463c32f118f231c46ac86711ab170446ac34311ab0b7446ac4d311ab043c46ac76311ab18ec49e48c7952e231e4528904865f24e4197cc81065f005c197cca5065f32bc197ccbf065f20c4197c953065f3364197c837065f25c4197c835065f01bc197c065065f0184197cce1065f0be4197c7ad065f1e9c197c77b065f30d4197cd35065f34ac197c8c7065f1a54197cd45065f2144197c3fb065f2134197c853065f322c197c869065f232c197cca1065f21c4197ccbb065f378c197ccd5065f37e4197c775065f384c197cd27065f21fc197cd41065f211c197c857065f21bc197cde1065f37d4197ce0f065f38b4197c87d065f3984197c8d5065f2214197cebf065f222c197ce5f065f21ec197ce27065f3874197ce1b065f273c197c32f12d305744b449d99532276651789d9889a134a4e0ca9b13832a5c4e0ca27138329e44e0c66513832c744e0c8a5138327644e0c8e7138323bc4e0c8e1138323ac4e0c74713831c044e04a27914a289e4c48a27944e2412519c2e1067d28c64598a3194be176a4e0ca79138315644e0c985120522e645c8a9a930b21941a4444f9522113e53d844f94fe113e2c4844f930a113e58e844f9302113e4ba844f952e113e54c844f951e113e4a8844f876e113e452844f898e113e22789c18d76270632589c18aea270654689c194f227063388904932b2704542461d9836187630e8c188f0b1fb43c2485b951a216e42d87f483272a6c0c9c1931329131e54884c78a4e131e54b84c7927e131a0e1c06f038528be4c28a90922b049448a474b889a1f720f7c1ef0e971d2c1134a29876e2a3a150c2a70541289e3388a8c944b0b845464a239532288e4c28a23952e288e54d8a23871a288e4d18a238db2288e22684d29443218c510ca1b0741287e4758a9e943b2a4450ecb33143b11e450dca5f121d286623483a4844b04ac112c1eb0449102e07e8464880b102c20249f1921227c6595890a887f10f421f496b9bf625ae709896b90fe25ae478896b9d7625ae6fb896b93e225ae707896b9c3a25ae70d896b9c5a25ae197896b90fa25ae19b896b9cc225ae181896a942b242450aca570fe127c675d89f0833306641454a1385ce1322508c90314231f7c40f4a0f9bd2283e5748de6941b3754506c2ef1bad280614f82d293ff0a4416949fd9a3227f63a08d1a92d737c44b5c8d512d7382c4b5c88512d738a44b546159836185630a8c1892fb21544beccd112fb25f442049f9992a27e63f38c9293ef34644fbc1ef1a3525f64be8d3c93eb23ac33b49f388c20ca21e3ceab078f3ab41e0c3c707830f0419449ef91e227be4e289ef9d7627be6fd89ef9c2627be43f89ef93e627be18389ef9c3a27be4f78e1a93e73aec4f9c9c513e323c447c49ef865e0cda4f6c83d13db0ddc4f6c373104127a670e89e995da386a4f3c409066d276e244890893b3195c4ecc9a5121d275e27e89d78a6a0f524e9c133044127466ea89d18ffe375a18dc31906372b9418d49cf9c3a273e70d89cf8662273e1938a9c880b101419b49c7825a08824e2ce59138b219c72b4943928627164a583389387122432b42ff9bd20bfe17f8de6875b0eb44e1c64701e127060f483a48a6f13f429bc53707a926f621c882e8c831afc320cb170c8126ee0f98226937323bc1a549b78e6a2a321d6c3ad136f0ecc19449b59c3a26d61978e1a93671f544d7c9e50f1526866938d408fcf0e243f3c00902d1177e1f585df9c22177e71685df90fa177e46b85df9c1a177e71487e68ae326842b8c5df0ae115ae2b58a9e91e33aac478c8f11d5904260848344932b) (ReplayFast.packedGroup 6 0xedc07648a380d6228e2d288a3945203b2307ca830c1f1ddc302418594f20616470818591ce06163a381858ab206162a781858c1e06164008185830a122241aca9b106b279445b483384ca08a2418ca7d10632c4430547f794f61fde2e687f78aea180a174c2e90fef1fdc546475b9c3a1d6e4198e1a8e8300fc016442f94f610be2ba842e883321e420cc4190e831a5c46c469580a60cda22cc3b708b1189e54b86278f72189e1c8862687e7095c3184375813e0dd63ad89c683eb07d41bac74115090cee00b833b87e60cee657833b995a0cee19d837599260dd65688c94865f0dc4197c695065f30d4197cc33065f0dd419746979c661a5e4f48e348b033a1c2c0c5810d2f2a3434bc8a71d111606743858191463a221f3ceed07cf28bc7754017802e04e62c0813994f204e61f3813994fe04e66408139827231fa2c0cc810b0319f463f43e798fe0f9e3368c8086e329ec1b8cb7306e32dc41b8c83506e3160453f433b994a20c2197c87507cd019664a80658d2e324a00ac971002b2744546401183b2004654c8011877a0046517801189da004677e80118542004678e8011952e00460ec80119522004654c8011877a0046798801192f6004658e801189fe00462918011857a004615b80119536004644780119b5e00461fb8011910e00464468011948e0046524801192a200464a78011951a0046701801194f6004651f8011914a00465118011950600466a780118536004614e80118522004654280119aea00465178011953200464c08011951e004653f80118dca0046657801192720046008801593ee00564b88015906a00564bd801592ea005619c8015869e00564a9801591e200564e280159d7600561de80159c6a0056775801598ba005631f80158e0a005637e80158f4e005661a801599c2005664080159a6a005634a801586e2005600b801587f600564618015994a0056645801590a2005665f801599420056429801599b2005665d80158ef6005666a80159a5600563ba80159a8a00566938015909a00566a0801590d20056423801590e2005642b80159bc600564378015919e00566f080159bf60056709801590fe005600a80658142019604d8065812e0196604806594f2019629b833a802b29fc00acc5d002b03b400ac01500cb0194197c32f11ef0be447bc04311ef37d447bc9cf11ed29265488a4983b2292654b8a498542292654c8a498a46292653d8a49914a29262da8a49953229265178a49877a29262698a49889a292610c8a4992f629264c08a498c7e29263ab8a49879a29264ef8a498d02292646d8a4984be292632b8a49934a241a523ca9b148f0a94523c993148f2784523c5d3148f23fc45b4a458afe180a521ca7f148715d4521c6690d7524464f28420836f027c0dbc1b7122129060c78a41956e064251fce89147f22a47434a3d94be241a513c9e3116928864f2882a83b30764510ca91144328bc510c98114432a3c2274a1b95d612ca4e0cb050b5d1bce5f986f381562fd235eca990d7b113427a447f88fe2a3a349c4b70c4f0e3c19445d58cd2175631387b48b2337542c8c2e91bad125e53f84978d86125e35e84979306125e336849685130a24542449794f2125e03489ec88ff01a42c8401581da005600a80f2889f2a64227c3b709b50cfe0d08a8483b32a440ecca7b03b32a640ecc52703b32a5c0ecc8a503b3076419fc9ad12090afe3ef8a9e83b329ec0ecc44f03b32a440ecca2f03b3125c0ecca9903b3149c0ecca9703b326040ecca8f03b3148c0ecca9b03b30edc0ecca2703b329e40ecc4d303b322940ecc97b03b325d40ecc1d9057f0adc15fc2bf067f0e6419fca83067f175419fc4c7067f16d419fc8b5067f0ce419fc45d067f288419fca1b067f0d3c19fc665067f2a3419fc493067f0d5c19fc865067f216419fc9c1067f011c19fcb05067f159c19fc90b067f23bc19fca65067f240c19fc47f067f154419fc06b067f1bcc19fc597067f0cfc349c3430d272a7c349c2db0d2702c4349c34d0d271a4c51eca3d0b5d11fe547847f951a11fe372847f950611fe10e847f85c211fe1a3847f878a11fe087847f88fe28fe31d8a3f8ec628fe4ee8a3f874a28fe0c58a3f841e0f3251ec0ab0495270654889c1945e27064c089c1951e270654c89c1876e270626989c1889a270251dc47f147727741e649c19522270651789c1952e270654d89c192ea27064bd89c18672270645289c1916a27064e08a3b94ca242a51cc4fd147314c41ea46e5826a103620686e494671564519c54f14670614519c21d0911287641e83d88bab29e42eaca990bab149c2eaca970bab22942eaca910bab26042eaca8f0bab148c2eaca9b0bab25ec2eac9750bab07642eaca2f0bab0afc2eac17f0bab15d42eac6690bab131c2eac8b50bab1b1c2eac3390bab28842eaca1b0bab07142eaca8d0bab0d5c2eac5d5143b154c50eca330ab1175604f85d58baa088224bca91092f29fc24bc497143b254450ec589152d27be04d82208f7f01bc3dfc5750f7f1efc4f64497889e125e53f8497892e27be53d89ef952227be51789ef953227be29189ef8a4e27be54d89ef952e27be45289ef916a27be50e89ef951e27be1db89ef944e27be53c89ef8aea27be33486ba93db15fc4f6ca8d13db15d451c433b802e0cee652833b997e)) (q (ReplayFast.packedGroup 6 0x1f8e0b486c28da329fc368c63b1481013654b804d8b6a013602686d0855712a4155c45d15d50a9e15582a7854e1f8e54187e38fc62a6a575ca8315d724d41274ae98ee62a0a56bcad709ad1a7634e81548b0729ec2c1c8a50c0515e62bc85838b062ba653c8ae9808a2a32573ca9115cf264c573c56315cf23d4573c947102925de54d8977911e25de1fb897695cb07a4572c75315c720743e44ae18b8e29b2089ca8f0227042c089c113146929a65348a86877b12ec54d43b987720ef61de8a7c95bf03f40c54add94f62b7634d85ae95b717bc56dc5e90ab91a76004869c95af14142594ad594fe2b561338ad583122b560c88ad5824a1012568c63b15a305543c54acf83ce2a7a565c28d159704442d64ac985162b26060828c958f380c563ca0f1c012b165468ac588d62b161c784ae958728bc2274ac195362b065418ac18e722b062438ac18d362b062b18498957f29fc55fc577157f15e455fca8d157f103c0c34abd845a02660518098957712f436c4ab9945e288a476c4bb11db131447649af82ce26be0af89ae956f11ec32d48a38b46228a55ac99712192abe54d8aaf8ff22abe54f8aaf91d622da500c52314012ab62918aad8a4e2ab61c68a9a94472a44511c85f09c119f64a7881489d729ec275c89509d717d42d7436589d60d9200bc0171981172e00b8cbe865f0cbc51141458cfa051653c8144877b0ef454c45718b9615c24b8c97115350eb61d68a7c8247048c53f4901962624023f9c7f31521228e4518a7c82631f3c098473d8e7a29fa178c2f1152d147628e8a86878b09a41e240ed81da29f20dbc09b036d2aae1c88378936726cc54149639132258a491c66712451b9621586e49483290453f4301860229fa23cc479152114de29b8a789553130427b41d391ea074a553c9cd154f2274552c9511547279450b4aa1950a2a8614b8aa1897a0a2a54ac009067119063208a7e92e7130c27a494392a21b1247ac97911e91fce42f87f38fe6250e4bc894392e6250e2b18943928611e2544ce0b15133834544ca891c0523960118a9c894b23942524745802a1d163a28a8e9527105c7604a2194422a5a545cd19151707d468d491b92362a0a544ce011513283c46b478795061e1e34d87869503397c27441bf950606fe4f281bf837e24624d7c9af150502fe05f837a94ef107453bc4e914ef397c53ac87b14eb106c53ac6971c4529ce0998a73828a1b0a538c1a10871246648c8a8294df000c19446798cf229f2536ca7914db04cc536c06914db0114536c2df14db026c0124393952e0e4e1338393872612aa17eca9705fb099c52d42f385e60bf617e86c0905332dc414ccb9105332b4414c9391041046e191811b823620a2534c26314d307441674a63914a29ea52eca9914bb0ebc2774a5b8956296e04484b294b3117452cc2410f0d10a653d84299142293a056c0ad085302c421440c99836032660c80c98c2a03260648a848873254c21cca4d0871287642a8a1d87fa28766bb8a1d87c628764d08a1c8197306c065c0cb183128a62758ef687f30fe451440938026024a52bc2ef14f127f664e8cb6934333244d0c6db198d22164348885882622166bb8885908e22164fe89a089d33984274c4e9110b222c44245d18ba20caa448c89114af226419543c5952e0f1612e83c595060f165108a7a85c32a34170ca8f05c30b841e24967808e259a52ac13313dd28361be8a0d808e061a00aca0d002b005453c409981320ca2265c4e90997132c442cebf1109294e1db84f6949f180c527c1650c0929366648a4d998e069e36d81a7834e2a123c6ca830f1b1e34526cb250f0d292e23484b29493218c5484a478efa181251fc43109b525b621884f68eb305a4649473790c62a422dcc5e70e6d116638e84598e6a116654c84598b7211665178459952e1166293845989b6116622c87598f6e29f2336c09f0cdb19b43acc75904411cde2fc87378e6e02aa4b5c8631521219e4338a9092af027c4abc5cf044d23e64e98a788e37109c38d422b8eb208aa0b2c16511f124de3a98a848b7329ec2dcc8ab0b7316e449bc57f126f181449bca91126f059449bc86311f3255c48345998b3229fa45dc723152120ee49b8a7a8b0304ec4f743e78b020f9e1f3896a8bbf0f9c2efc5810bbd0dc61f383718b0223e2183c3e7060f16044b641398b0204e61f38306804304e4010c58100430dc4010c3e70041132e2c084ca87eb04e41fac37107e90d7609c835d86e20d72401c13910070dc4401476786e21d9e09c876686770cec45d4837867620da06ec37101b90f961b883e486ef0dc41bb436986e20da2409c37110250fee1b883fb827220ea1f6c13907d90e061b88380865f0cbc1fd487586e221d240bc139102f0dc440b48838b02220a1adc13906b70dc41ad44e98b0213a227dc3e709f5208609c8820910b0f9c44244eb87ce13aa469c58111a5222e2c0888a882f160420b476586e21d9609c876487b70dc41edc13907b528a609c8c88944704e46454017802e329a4fbc0490d7527ae0bb89eb84f20caa1c9c393102127a622e89e9891622d24e8ca9113a325441c1438989060e261c483a2938b113426b4971891225c61958971945a127a47bc45d11ef27941254421952e108644a842193d6108246cc85f15211b2e36b86cb8d962a7a076c06901db) (q (ReplayFast.packedGroup 6 0x1a16127868581161a16257868586fa1a1624b86858d0a1a3e34785c992f617225a2ca99168b0edc5a2ca97168b136c5a2c4d3168b29ec0b1ca9902c72c0c0b1ca9b02c72d040b1ca7f02c725440b1c72302c70edc0b1c7b702c7290c0b1c163168b29e45a2c649168b0b3433c416394fe058e4a881638e46058e37e81639486058e0b18b4594f22d165468b4588fe2d164338b4586ae2d165338b45914a241a5a0ca9916830edc5a0cb4109a5029e05383a496832d045a2cb3f168b2a645a2c7a1168b2a145a2c7b1168b09645a2c723168b12f45a2c4c3168b13145a2ca9b168b2d145a3cb0b168f04d45a3c465168f18ec5a3c131168f11dc5724b458f422d165428b4595322d163d88b45898a2d162618b4583d22d1612c8b45922e2d165728b458c922d162328b4588ee2d16148825096832a645a0c72316830edc5a0cb41168b1f145a2cb45168f136c5a3c5270c912d163d08b45950a2d1625e8b4595362d162268b45952e2d162c98b4593ca2d164d18b45916a2d164528a7a96832a645a0c3b709a5163644f858c967f2a0c59fca99167f0edc59fc723167f2cfc5a04b438a4619225a0ca9716832a0c5a0ca991683136c5a0c4d3168311345a0cb031683164c5a0ca9b1683268c5a0c9e51683298c45a4b3f95322cfe26d8b3f89a62cfe2938b3f8f8a192259eca99167b29fc59ec483167b1b0c59ec951167b2a5c59ec4db167b134c59ec527167b1f143244b3b9d762cee47889948eb31d6464a4b399be22cde7058995963a265246eca8711bb098c46ec1d105ad106646e841894ef0cbc53bcc5f14ef2a2c53bc01514ef2c7453bcca114ef32ec53bccd514ef1dd453bcd2714ef350453bc84714ef0f9453bc50714ef0fe453bcc9d14ef32dc53bccd114ef1dbc53bcd2314ef34f453bc84114ef0ffc53bc86f14ef378453bca8514ef35dc53bc0c514ef215453bc0dd14ef21b453bc37314ef377c53bc82114ef37dc53bc83d14ef383c53bc3d914ef38b453bc3e314ef000453bc36f14ef0fac53bce0b132b38a453b40bd950a02f60f980bd950a02f605e85ac8e8b1c4c3a2c6f31505106e197841b8676106e00b841b9516106e00a841b963a106e66c841b8ef6106e695841b9a8a106e45f841b90d6106e429841b995e106e651841b9976106e66a841b8eea106e693841b9a82106e427841b90d2106e438841b9bc6106e467841b87da106e65b841b99a2106e3b7841b9a46106e69e841b9092106e42b841b90de106e6f0841b9bf6106e709841b94fe106e2e5841b90aa106e436841b9bbe106e6fb841b9c1e106e716841b8002106e3a2841b9be2106e34b841b9c16106a2e5ca8b0b9520de54188378f4220de15e899486f70da41bdc0dd06f70f541bdcc1b06f730641bdc0c906f700fc1bdc37b14f91d161978745802e1d1619d8745963a1d1600a874595161d16461874599b21d163bd87459a561d166a2874590d61d16429874591961d16657874599461d1665d874599aa1d163ba87459a4e1d166a08745909e1d16434874590e21d166f187459bf21d16709874590fe1d1653f874587da1d1665b874599a21d163b787459a461d1669e874590921d1642b874590de1d166f087459bea1d1670787459c5a1d1643e874589d21d1672f874590f61d1671487459c161d166f887459bbe1d16436874590aa172e42085cb908a172e6a685cb87b2172e49c85cb904220f218dc31b15190cee00b833b906e0cee19d85cb93422a1219dc017067720dc19dc33b0b97066c6704017865e005e00b85cb9942172e3a285cb9506172e2e58b37927232b23a2c32f0e8b005c3a2cca10e8b172c2c8c70f195d00563a28015951a005600a85918b222a3a41bccd9106d2cd653c8b358aee2cd63fe854e96670c04599c4a108092cc647383a6865f317c1974b2f87ca2cbe2838b2f87e22cbe6198b2f818a037235aca7b0d6b0cac35ac69b0d6b224c30245918d6a16462c88a7892df25bc53c4b2d8a161caa595c7310f192ca67558b29894a3ab2592c62315092c8e3ba8b2387be2c866708b2183363342507cdfb141f384c507ce15141f3804507ca0f1be928fe51f8a98963f10c4227412182421e7240dc81b149d22ee53d88bb952222ee20788bb951a22ee45088bb8caa22ee1dc88bb89b622ee51788bb9176115a2e7c09f0b9d295e450839c8f9302843e4443f887e2a6a3ffc7ff14ad2a060f486b68837389c20dce230837107420dc41b1501133e54284cf8452133e57284cf903a133e32384cf88ca133e26785ac963b396458ec8671cad2c5e1be8b17881e1b12256c45d095b27942564b11881e2c423d7c7270f5f103c3d745cf8b9e0882589c425066d1af651786bc96232a44588c863151916fe22e85bf86fa16fe50184b2821304242df4b0b964e2c2e3e28b0b950a2512584c25d161309a4584c399150515e653d85798af22c264528a4e960f1c9c583c723059d2bfe6f88aff90f62bfe7088e2695fb12f427a49ff93fe2a1a4beca8512fb35d44bec9a112f9239654788e58b7e23961a088e586a6239257dc647146f13142d648ad915a28da518ca31120d2be63688a8c95ef217c482447992a211e257ac8a514f52bce14882d6869729841a5ca5f06970d2c3fc48078522201e14b8807900e2a0a578ca9715db22942da47e395061f8e1d287e38c76) (ReplayFast.packedGroup 6 0x5965a78165950a0596062816581ba05961b9816587da059665b816599ae05961f08165969605965918165969a05966a38165909a0596434816590e205965a381659a820596423816590ae05964378165969205966fd81659c26059619d816590a20596429816590e6059675d816590be05961c1816596e205960b281bd928e06f652c81bd92a606f634e81bd992629da0c6ca7b031b22940c6ca7f031b027c0c6c1c1031b109c0c6c42d031b10c40c6c1bd031b0cdc0c6c763031b2a3c0c6c85f031b15e40c6ca4f031b06345bbcb0516ef03f45bbca7916ef00945bbc2e516e104e6469813982720cda5bac0bf01b92dce4318b738e462dce3ae8b738ca62dce54d8b7396062dce2c68b73945e134a5b8ca9b16e324ac5b8c64316e30f045b8c43d0a292d6e5ad882095b30ddc1b94199898606622c6c5210b1b20542c6c94f152d105e2c68a96849b21e420b419d907206763b7819d96aa067669e819d908206761ff819d91ae0676437819c8497092c126cad9049913a66fa84e99c5613a670784e990fa13a671384e990f613a24f8c48913e12cc6598890695170dcc545c36f15172084545ca8b07c52dbe1fc86158a0e18561f88615986a185630a80dc90f721ec5a24b6d86e62082300c60112b92dae05c832896cf1cdc5b3c57f10352d965888a889437286c54848d39c6a234e54788d381c2234e4da88d3931e2d9a3b3c3ff0bbd0fee5f983fb8b722fd21f5c9fd16a50d9641e836590da0d961ec836596a60d961f183659bee0d961b78b64860b22944b0419d96920676436819d9bea06765a9819d9c1e06766f8819d9c5a2daa09bcb25026f32ec09bcb4f026f0f9409bc507026f0fe409bcc9d026f32dc09bccd7026f0f8409bcb4b026f351409bc84d026f2c8c09bcb4d026f350409bc847026f104c09bc871026f2d1c09bc3fb026f1d9c09bc3dd026f2d5409bcd3d026f210409bc3ff026f21bc09bcb49026f37ec09bce13026f215409bc86d026f2d4c09bcdf7026f383c09bce2d026f21f409bcb37026f0cec09bc415026f214c09bc8cf026f21fc09bc3d9026f0f8c09bc36f026f04dc0cec3eb033b00540cece29033b21ec0cecb45033b222c0cecebf033b0d940cecebd033b105c0cecb51033b10640cec8d3033b0fd40cecde9033b379c0cec30503392dae7058b3a90bb21743604b6996aa2da63b78b6987ba2da66708b69833620f25b3cae3111927f643689fd8a0e27f64be89fd87f227f25b2ce1516c70fac5b1ce1116c700544cace2d13292d8664e8b6196a62d8665b8b6192fa21b24cac00113290b9e173832a96bf382c5afc41716bf388c43cc87916a11b8e42b85df90de2d220d2ccc9034b1b8c66340bf983602fe05f8c18826f177c09bc3eb026f2b1c09bce11026d0676664819d998e06760d2819c96bb1dbc5aa473d94fe1cf6130873c96b703741b94a71999229c65388cc696b32fcc5acc5f917e92d5e42a8a9d90da2d4a0cec19d15392c761738c18951720f41ec4a8986fa205232ccefd06c90a0e45e8283921e0a0e1418658943b2a5c50ec95115e125f6545897c802b005454443f998be0fe2274cb1d09d1235e5458a1c87cf2c741f345df802a177e58e85de86e32c741b84307963a0c1a09ccb1d0271008662f8021802a008658e802087eb2a2c1facc5f07eb00541fa435d95160d7662f835c90072a2c401cc5f10051d9e62f876687f7317c1fd438198be0e021b9cc5f06e5002e00a800a902f005440bca8b102f317c40b48d3802a235a441cb1d11050d6e545835b98be0d6a1f5c01507d5230e58e88d28ecb317c3b24853802a214a1edcc5f07b72a2c1ed43d995160f6219dc33b11872a2c46148bf951622fe19d88be96ab2a2c6914b53802a377a5a8cb1d1cb9005e00b8cd8865f0cbc6514b4f802e336a5a6ca8b1a4d2d2e5458d2a969300546f04b47802a378a5a2cb1d1cbd2cde58e8e60964b0cbc6504a1b9dfa25da30fce0f0c3f37c409bce2d166d049e0938137826e0cda26fc39109bd0fbe50d84b085cf306c173c0c516490506204814185ce0506216814182820fba26fc2e509bd10d6449896085272424149c61f05270a4c195436b8a460dae293836b95360dae54b836b89120dae452890e815f0dac057c3cf015f10d4057c3cb015f02bc2ec4b4191422d064548b418f722a323a1caf515ed14663a18a7e894b129428c4b3f8a462cfe2938b3f94422a6a59ec3b70bb12bfe53c8aff85ce2bfe09b80248cf719ec57fc66506712b8e58e8ae39bf62b8e6fb8ae39c2a2b8e7158ae390fa2b8e0008ae389d22b8e1b88ae39cbe2b8e5638afe826304c454849298c76029a20dca8d0837380c20dc3030835058e0a281638c76058e494816394fe058e39486c282632cfc098c72302632a64098c3b7026304c40b1c16315c72a5c571c25b15c7136c571c4d315c7149c571c52115c72a6c571c64915c7194c571c8ed15c71ec4347cae3044d058e53d81639532058e1db81639302058e26d816382c6134a342c6250c9104c63428131930204c2342cb410d0b1c8c342ca990d0b0edc342c97b0d0b25d4342c6fd167904c65a0813194fe04c659f81318e4604c654c8131876e04c65a2813184b604c626d813188d604c626981318a4e04c62908131953604c653d813182c604c632481318c4a04c632981318262))))) (q (q (q (ReplayFast.packedGroup 6 0x24dc54142e5861a1002143c8930e8d05c60b8888883ab228432a41c1898a0ca20deca8f037b38d40dec9cf15c506ae64a81ab8d3a324a0a7ce1d029f386c0a7c9b5029f0cc40a7c327029d06a64a08492827338d409cc87f0273263c09cc88d02732a3c09cc3c70271063628383f882cb223409bc8870e5503ae1968ae281b304d406cc25901b3119406cc63b01b311c41d24065878e01961a88b2880c70f9430a4015802a2a6202fc13500bf124402fc46500bf0c0c0104015802a2a42017c639005f11d42b840158eaa005654b801594fe005604f801594f60056452801592ca005600a802f951a00be431802f929e00be214802f916a00be582802f94f200be099802f924a00be541802f93ca00be54d802f960600be269802f945e00be58d858c803f189400fc2bd0c91005600a801f8f42007e542801f9636007e54b801f94f6007e4b2801f914a007e3aa801f94fe007e04f801f8ea6007e110801f93a6007e3ae801f938e007e541801f828a007e53c801f960a007e2e3801f8bae007e527801f8d6a007e302801f90ca007e42c801f8bd2007e2f7801f803e00be581802f968600be269802f8f9600be3bb802f945e00be54f802f916a00be178802f8b2e00be4a3892e803f2a5c00fca9b003f194c00fc38d003f279400fc9a7093100563aa801594fe005612c80159506005653d8015952e005616280159636005632480158f9e005654d80159dfa005679880159e3a005627f80158e56005644380158f4200565428015818a00563128015959a005658580159aee005638980159a9a00566d6801592ca005645280159812005631b8015986a005675d80159a6a00566578015813e00563ae801583aa0056269801596e600560fa801583e6005651780159c0600561788015831a00566708015805e00561a88015826e0056003801581b20056215801581d6005654780159c66005642f8015870600563218015802a007e2bc801f949e007e482801f911a007e582801f917a007e779801f8a36007e53c801f95fe007e288801f8a06007e222801f8886007e032801f80d6007e031801f80be007e755801f8382007e210801f874e007e0b8801e826f0d4409bcce1026f380c09bca2f026f29fc09bc09f026f1d7409bc1f5026f075409bcefd026f29ec09bca83026f1c4c09bcc09026f031409bc0dd026f0dcc09bcf31026f3c7409bc4ff026f1f3c09bc72b026f221c09bca9b026f1f3409bc7cb026f0f9409bc507026f0fe409bca97026f229409bcebb026f34d409bc98f026f223409bc015026f2a3c09bca6d026f109409bcae1026f2c1409bc337026f2ca409bca4f026f181409bc1bd083500561a8801599c200566a68015995e0056604801594f6005654180158e2600561f280158a0e00561fc8015865e005665d8015969e0056062801581ba00561b9801587da005665b801599ae00561f08015969600565918015969a00566a38015909a0056434801590e200565a380159a6a00566a08015908e005642b801590de00565a480159bf600567098015952e0056452801585e2005619d801590a20056429801590e6005675d801594fe005604f801590be00561c180158c8600562bc8015949e00564828015928e00565828015917a00564a9801594f20056536801599a2005617280159c6600563b78015804a005643f801596aa005603580159a7a00560e080159082005621080159056005642a8015874e00563b9801590da00560b88015992a00565a98015911200566fb801586ba00561fa801586b600567078015802a04de20c81379c5a04de714813794ea04de5a8813790fa04de5a28137966e132a017ca97005f29ec017c625005f2a0c017c7cf005f027c017ca7f005f2a14017c1d5005f2594017c4d3005f1d74017c1f3005f0634017cce1005f2294017ca2f005f0bc4017c1f5005f3bf4017cf31005f3c74017c4ff005f1cac017c887005f2a6c017c0c5005f1f34017c7cb005f35dc017c713005f3534017cc09005f3aec017cd35005f32bc017c3c7005f0594017c007005f0364017c42b005f03ac017ca8f005f38cc017c85f005f24ac017c383005f190c017c579005f293c017c905005f0f04017cb05005f086c017c8bd005f29e4017caff005f1444017c063005f017c017c06b005f0704017c645005f1084017c82b005f1454017c3a7005f1dcc017c445005f110c017c171005f325400fc889003f04dc00fc02f003f02ec00fc019003f0a1c00fc01f035320bc0d4c1ab035107064fd81c1879a07063c381c193ba070617a81c1888e070638481c1836619fa0b2ca8502cb07cc0b2ca9b02cb0f1c0b2cd7702cb30240b2ca7b02cb1c4c0b2c3e502cb141c0b2c3f902cb0cbc0b2ccbb02cb2d3c0b2c0c502cb03740b2c37302cb0fb40b2ccb702cb335c0b2c3e102cb2d2c0b2cb2302cb2d340b2cd4702cb21340b2c86902cb21c40b2cb4702cb35040b2c84702cb215c0b2c86f02cb2d240b2cdfb02cb384c0b2c1f502cb0cec0b2c85102cb214c0b2c87302cb3bf40b2c8a502cb3aec0b2c98f02cb22340b2c16503832a3c0e0ca6d038310940e0cb05038312440e0ca4f038318140e0ca77037b21940dec859037b17bc0deccc9037b331c0dec6df153d059654d8165878e05966bb816587ca0596283816587f2059619781659976) (ReplayFast.packedGroup 6 0x234057c671120d023651786c8801b18dc006ca9b001b0034046c521153101c612283d2801b3c74006ca97001b2a6c006c4ff001b1cac006c015001b29ec006ca87001b1d54006c09f001b2a64006cf31001b2c0c006c41d001b221c006ca91001b2a14006c729001b2544006c965001b2294006c01f001b1924006c8b5001b27a4006c4d3001b28bc006c4cd001b1cd4006c4e1001b288c006c715001b07ec006ca8d001b380c006c867001b1084006ca8f001b1094006c42b001b079c006c8a5001b2a44006c951001b2a1c006c729001b2a14006cefd001b1d54006ca9b001b027c006c069001b2cf4006c74d001b0b7c006c0bb001b263c006c43d001b0d14006c88d001b1454006c071001b0034046ca43011b2c14046c7530c1d0036542800d8eaa0036034800d8f66003616f800d99c20036517800d952200364a8800d950e0036394800d9d76003661a800d9b5a003669a800d813e0036536800d995a003624b800d8ee60036541800d9a9e00360f4800d924a00363ac800d82c60036145800d92460036604800d84920036046800d93ee003640c800d805a00362fd800d801a02be5fa80af816a02be0b880af816e02be66480af815e0d6e36f81b18362202a0b8cd7702e30cec0b8c01702e31dec0b8cb4b02e335140b8c86b02e3214c0b8ca8502e303140b8c87502e3141c0b8c3f902e30cbc0b8cc9d02e332f40b8ccd502e31dd40b8cb4d02e335040b8c84f02e321a40b8c87102e32d1c0b8c8cf02e3211c0b8c85702e321bc0b8cb4902e337ec0b8ce1302e303740b8c37302e320840b8ccb902e333440b8c76f02e32d540b8cd3d02e321040b8c85502e321b40b8cb5302e337dc0b8ce0f02e338b40b8c00102e30dd40b8ca7702e30d6c0b8c17100c9108653c84219486108658284218cd210863a9842195d21b1a20eca87083b2a4420ec729005d106606e8a8a87eb297c495424d849a3af21e9c3d30fc90dd643e8375883a0dd634b8e2686b72cdc1adc3f506b70d6c1bace0d06eb38a41baca7506eb10641bacb4506eb2d4426540198036006210dca87005f2c9c3244015813e005653f80158eaa005600a802f950e00be131802f953200be293802f8a4600be54b802f953600be548802f94c600be53d802f843600be10f802f94aa00be53c802f960a00be2e3802f891200be01783758ea60dd6541837587320dd6485837596620dd635a8375934e0dd61398672805f0054017ca87005f2a64017c21b005f087c017c523005f2a6c017ca7b005f1d54017ca7f005f098c017ca55005f29e4017c5c7005f1224017c527005f2a5c017c09f005f298c017ca91005f00bc1bacc3506eb08841bac13506eb04941bac37508433384210c4ff08433bf4210cf1d084336bc210cd3508430cec210ccaf08432a14210cd7508432684210c01708431dec210cb4b08433514210c86b0843214c210c90b08432cc4210c30508433024210c96b08431084221ca8f088738d4221c443088b3cc4222ca8d088b380c222ca83088b353c222c3f9088b25dc222c939088b2134222c32f088b3274222c869088b32ec222ccb7088b21c4222ccd5088b25f4222cb47088b1dd4222c86d088b233c222cb4d088b2d4c222cd41088b0f9c222c8470dc5108654b8421953610861cc84218faa10864d38834843729ec10dc01504372a1c10dca990437149c10dc52304372a6c10dc7550437027c10dca7f0437288410dca8304371d4c10dccaf043729fc10dc01504372a1c10dca990437149c10dca9104372a5c10dc52304372a6c10dca7b0437288410dca83043724e410dcb25043732ec10dcb4f04371d5410dc2630437027c10dc9150437353c10dc4ff0437298c10dcefd04373c7410dcdaf043734d410dc33b04372a1410dcd750437268410dc8510437335410dc85304370f8410dcb4b0437351410dc84d043721a410dc87104372d1c10dc4210437086c222c639088b30d4222cc09088b10b4222ca8d088b380c222c8cf088b271c222c221088b2954222cce1088b04d4222ca79088b1dd4222c5c7088b2d34222c305088b3504222ca8f088b38d4222c847088b215c222c86f088b2d24222cf31088b25dc222c3e7088b2d4c222c86d088b25f4222ccb7088b3274222c3f90887141c221c063088721d4221cbf508872d64221c9eb183510b6548842d952e10b6431842d929e28c2210ca7b08430054210ca8708432a64210c52708432a5c210c52308432a6c210c755084329fc210ca630843098c210ca55084329e4210c5c70843175c4ae441b9aea106e592841b9976106e5a7841b950a106e4d0841b99aa106e1f0841b9696106e6a2841b909a106e434841b90e2106e5a3841b80c6106e1fc841b993a106e65b841b99a2106e1ef841b969a106e6a0841b908e106e42b841b90de106e5a4841b9bf6106e709841b8676106e428841b90a6106e467841b91e2106e75d841b92fa106e436841b96a6106e6fb841b96c6106e707841b86de106e716841b87c6106e000841b9676106e1ec841b9c16106e41e841b9be2106e410841b85fe106e5ba8372874f29fc1d3ca87074f098c1d3c1d1074f23741aec23314810cc658c879c864f1c9c38440158eaa005653f8015813e005600a832795320c9e29383278a420c9e548832795360c9e3ae83278ca60c9e3918648861b)) (q (ReplayFast.packedGroup 6 0x47e548811f801a047e54b811f9606047e78e811f89fe047e395811f9e62047e443811f82d6047e3db811f986a047e3d0811f950a047e062811f90ea047e283811f87f2047e197811f8f62047e69a811f8676047e6bb811f823e05ce70181739d7605ce77e81739b5a05ce670817394f605ce60481738b0605ce2dd8173914a05ce2ba81738ade05ce2b381738c9205ce00f817392ca05ce2d7817385e205ce657817389a605ce0d18173997605ce5a781738ef605ce5a581739a8a05ce435817390a605ce0d28173814205ce04b8173878e05ce0f381738e2605ce3e581738eee05ce3b081738ef205ce3b8817381ba05ce45a81739a9a05ce64a817386e605ce4a38173909a05ce64e8173904205ce4a9817390d205ce65b8173907205ce41e817399aa05ce4388173964605ce3b7817387b205ce5a38173969a05ce5aa817387c605ce69f8173908a05ce467817283cf2a140f3ca8303cf245c0f3c1e903cf0a2c0f3c10b01b106966d681a59aee069669a81a58676069667081a5950a069606281a590ea069628381a587f2069619781a5997606965a781a58ef606965a581a59a8a069643581a590a606960d181a5952e069645281a5950e06962dd81a58eba06963a981a583ea06960f981a5950606966a681a58e2606963e581a58eee06962f281a58ee2069642681a581ba069645a81a580ca069664a81a590d206961b981a5928e069664e81a590e2069641081a592a6069665b81a5968e069641c81a5907a069666a81a59646069646781a58ede06961ec81a5969a06965aa81a587c6069669f81a5908a05ce6a0817387fa05ce424817387fe05ce436817390de05ce5a98173969205ce6fb81739bf605ce70a817394ee05ce44681739dea05ce77981738a3605ce4ce81738cca05ce40f8173956e2a7a0b8c2190f0d05ae54c816b960605ae548816b945e05ae4c0816b951e05ae1db84d280e316b4038c0c30555003e54d800f9532003e581800f950e003e00780718f6201c63d08071953601c608f8071951a01c65428071952201c653c8071813601c654b8071950e01c6006807194f601c645280718c9201c600f80718b5e01c6038816b94fe05ae536816b8ea605ae547816b950605ae42f816b89d605ae2f2816b920a058e45e8163918a0caa038c1a300e32a5c038c8a500e30bc4038ca9100e32744038c71500e32544038ca8f00e3079c038c8b500e329b4038c49700e31df4038411f9522047e431858c801f2a44007ca99001f28bc007c981001f2a3c007c3b709a50036006800f801e047e2938a98811b047c3024015952e005644a8a26801f003c00ac015011b1c84548400f94f6003e00a800f952e003e78e800f811a003e27f800f8eaa003e006800f813e003e54c800f9e62003e291800f9522003e77e800f92ee003e4a8800f914a003e273800f916a003e2da800f9506003e4f1800f843e003e12b800f83de003e113800f83d2003e542800f8c6e003e00781638b8e058e3a38163945a058e0b1816b92f605ae38a816b94c205ae58c816b8f3a05ae13c895c82c729ec0b1ca9702c700340b1ca9902c722940b1c01502c72a440b1c95102c7139c0b1ca8302c71d540b1c09f02c702340b1c25702c7089c0b1c1e902c72a140b1c8b502c7278c0b1cf1d02c73cc40b1cefd02c713fc0b1c52302c725dc0b1c4c702c719b40b1c92502c718dc0b1c00f02c71d1c0b1ca2d02c7290c0b1c17f02c705cc0b1cb0502c71b1c0b1c5c702c727440b1ca8f02c70edc0b1c5b502c707bc0b1c21f02c70f340b1c49d02c727740b1c47d02c7058c0b5c2b902d7293c0b5c60502d725740b5c8f702d721640b5c86502d7047c0b5c5ed02d709e40b5c26b02d71e740b5c7d902d72a7c0b5c69f02d7165c0b5c1c50b29058e5428163945a058e07981638f0a2762007c00d001f0054007ca7b001f1d54007ca91001f2544007c09f001f2294007c4e7001f2a0c007c925001f04fc007c9d1001f2a3c007c257001f089c007c1e9001f2a14007cce1001f0154007c66d001f353c007ca79001f04cc007c069001f050c007ca73001f03b4007ccad001f1aec007c64b001f17ec007ca8d001f380c007cc09001f2fd4007c9f7001f0b7c007c063001f00b4007c3f9001f1d54007cd35001f0cec007cd75001f2144007ca85001f2684007c017001f1dec007cb4b001f3514007c84d001f21a4007c00b001f0cbc007ccbb001f3354007c775001f2d34007cd41001f211c007c857001f0d8c007cb47001f233c007ca8f001f0edc007ce35001f0034007c08d001f0054007c101001f040c007c2cd001f36bc007c86f001f2d24007c3e7001f2d4c007c86d001f25f4007ccb7001f3274007cc93001f1d64007c00f02c705ac0b1c42511c902ee54280bb9aea02ee0d280bb90aa0d92046c00d011b2a6c046c5231531003600a800d950e003638e800d801a0236543808d811a02ee54180bb8f9e1922046c00d011b023405dc7550177027c05dc25b0177089c05bca87016f194c32440b590d221c2046ca91011b023454c40af8dfa2402046ca97011b0054046c951011b2a1c046c729011b29ec046c755011b0034046c09f011b2294046c965011b1924046c8b5011b194c046ca61011b2994046c75d011b088c046c145011b1db4046c64b011b29e4046ca8d011b) (q (ReplayFast.packedGroup 6 0x6de45281b7953606de67081b7801a06de37281b78a5e06de05081b7981206de0db834390ce0d0e4b58343935a0d0e701834385120d0e1cc83438a9e0d0e6a7834384a20d0e2ba8343950a0d0e65783438f420d0e3d683439b5e0d0e61a834388360d0e1fd83438de60d0e10c834381620d0e0ec834381c60d0a0dbca8f036f1b940dbc44d036f003c0dbc263036f29540dbca7b036f22940dbc523036f2a6c0dbc00d036f174c0dbc443036f146c0dbc34f036f14540dbca85036f0a240dbc291036f07a40dbc631036f13140dbc4c3036f06dc23bc68f08ef119423bc63b08ef1d8c23bc04708ef0bec23bc4770aa70954045c08b063514be69a852f8dde14be664852f802e14be3bd852f969614be6a2852f952214be4c0852f9c6a14be547852f8e0214be4ba852f927214be592852f94f214be19d852f89fe14be291852f9e3a14be798852f943614be452852f953614be48a852f8ea614be542852f9aea14be3d0852f8f5a14be435852f9b5e14be61a852f90a614be28d852f92d614be4d6852f9c0614be144852f873214be2a7852f9a9e14be2ba852f909a14be657852f90d214be65d852f90e214be66a852f968e14be3ba852f919e14be5a6852f9a8214be423852f90ae14be437852f969214be1f3852f96a614be436852f92fa14be65b852f993a14be1fc852f8a0e14be43a852f902614be60d852f8a6e14be3c788b88a3729e428dc8a50a372a6c28dca910a37174c28dc4430a37145428dc2890a37153c28dc5510a37159c28dc56f0a3714bc28dc7f90a37124c28dc9fb0a3719dc28dc6c10a3723ac28dc7d9103d145653c8515952214562bb8515834a14562ee8511930a14464cb85119332207a281c1450a072a44281c67b0a072484281c0090a07069457c44eb824a1b421aec20b06b9047653c811d88860476482811d920e0476475811d953e04762b3811d8c12047608e84eb8bc613ae2a984eb842a122224eca83093b1274275c82f09d72a14275c29109d707a4275c25105150c062bc830089c33384270cb2509c332ec270ccd509c31dd4270cb4d09c33504270c84709c3204c270c50709c30fe4270cc9d09c332dc270ccd109c31dbc270cb5509c334f4270c84109c30ffc270c86f09c32d24270c3e709c32d4c270c86d09c325f4270c8d709c30314270cad91041132e2cb84cb953e132e2b38602894f17a42d7448b8fbe193a223ca9b088f2a44223c859088f23ac483444597e611165fa84458bda17ca221c8ef120d10860508421981210863a2836884a32a0c128c26304a30a44128c4c504a3130c128c94504a307a4128cae504a31194128c47704a110762b3855287a722941e9c52307a72a6c1e9c39907a72a0c1e9c26307a70a441e9c35b07a718c41e9c4c308c90dd626183758c760e8a1b2c4c30c750d6e452835b8a460d6e54d835b87320d6e4f4835b95060d6e0f4825085e32a6c178c7d50db10b8654882e192d619f205ac0b5168d0b3653c82cd80d222b215cca97057324fc3f442ab8ac60aae0e482ab8aa20a2610e828994760b820f3ca9103cf149c0f3ca9703cf253c0f3c8b503cf148c0f3ca9b03cf2a440f3c52703cf2a5c0f3c96b03cf28f40d2400f950e003e58d800e81d70674000c87f00030004075c6971c5501ee547807b9c6a03aa03cc8ab073901de4cf8a78801f2a64007c077001f01e4007ca7b001f079c007c00f00f701ec144ca8705131924144c7a105131f3c144c65305132a0c144c25b0513089c144c81d0513026c144c0970513295c144ca79051305ac144ca8d051311ac144c38f051312bc144c37d05132d94521407780f201de53d8077801e01de5438077801a01de2458077894e01de3d880778f4201de54c8077914a01de3248077803e01de3e780778ca601de1138077903a01de04b807780ee2baa03cc0790c91088e54b822391562472085ca8302170a2c085c2890217042c4944079801e01e6543807994f601e654b80798f6201e615580798f9e01e65418079953201e63d0807984b201e603c82239522088e4b282238f9e088e541822384b2088e32982238c4a088e54c8223950a088e3ae82238142088e0b58223814e088e0af8223922e088e11182b988ca0ae614582b98216134a155ca9105572a5c155c00f055729ec155c1e7055729fc155c71505572544155c64905572984155c8a5116909e6548827990c609e64a4881484930e0c5474245952209162b185bc84472a0c111c6250447194c111c8ed044723cc111c22904471a3c111c1351251079e51781e79522079e4c081e7951e079e543813080f71ec45434079950a01e603c807b80f62b9203bc07702d506a66bb81a9867606a600b81a98ef606a65a581a99a8a06a643581a990a606a654281a9818a06a643a81a98a0e06a61fc81a9865e06a664e81a9997a06a666a81a98eea06a65a681a99a8206a642781a990d206a643881a9968e06a646781a99c6a06a665b81a999a206a63b781a996aa06a669e81a9909206a642b81a990de06a65a481a99bf606a670981a990fe06a654781a9908206a653b81a990aa06a637981a990da06a619681a99c560c1a0d2c94f034b218c2ed4173952205ce43181a882d718940b5c32902d723b4144400f9536003e007816b8a422a6208fc5f111f5003e543800f801e047e54c811f9536) (ReplayFast.packedGroup 6 0x98c1a1ca55068729e41a1c52306872a6c1a1ca7b068700341a1c227068707d41a1c343083b1c2420ec54f083b154420ec47b083b159c20ec1c9083b0ce420ec325083b1b3420ec85d083b1f8454f434395060d0e00783438a460d0e54d834394f60d0e006834391460d0e16383438c060d0e2538343927a0d0e26583438d3a122a155ca8305572794155c8a505572a44155c6610557174c155c44305571074155c70905570aac1a1c2f50687071c1a1c64f0687299c495426b94f209ae007826b8a4609ae54d826b952209ae53d826b801a09ae517826b930209ae37e826b8e0209ae4d6826b934609ae2e4826b951e09ae144826b888609ae1db826b8a9e09ae2a8826b89a609ae2b7826b942209ae22689f4836f003c0dbc263036f1d5c0dbca55036f29e40dbca7b036f22940dbc523036f2a6c0dbca91036f06dc135c14504d71bf4135c92104d71994135c22104d710dc135c2e104d71b24135c64304d70ce4135ca8d04d72a3c135c00904d71b94135c63b04d7259c26c41b7801e06de13181b78eae06de52a81b794f206de27f81b78a4606de78e81b79e6206de50d81b794f606de45281b7953606de54881b7801a06de0db826b886e09ae170826b951a09ae701826b88ee09ae432826b90b209ae42f826b951e09ae144826b8dca09ae1a1826b981209ae13584458d92111638a844593f611166578445888a13a638484e98a9e13a62a884e988f613a624e84e98ace13a60e484e9894e135619c84d58d9a2a7a222cc09088b217c222ce35088b2a3c222c859088b2194222c953088b24e4222c00f088b098c222ca55088b29e4222cd35088b29ec222c8a5088b2a6c222cce1088b0034222cb0f088b30d4222c3c9088b0314222c631088b0494222c3fd088b35dc222c35f088b13f4222c53d0c050d7e00b835f8ef60d7e5a5835f9a8a0d7e19d835f964a0d7e65d835f99aa0d7e3ba835f969a0d7e6a0835f909e0d7e20a835f90ea0d7e283835f87f20d7e64e835f996e0d7e668835f8ede0d7e5aa835f9a7a0d7e424835f88260d7e005835f86ee0d7e1b9835f90420d7e2e5835f907a0d7e1ff835f87b20d7e1b1835f968e0d7e467835f90aa0d7e1b0835f96920d7e1f3835f96a60d7e1af844587c6111640184458e26353a1fec79107fb1e6436043c9961e0f2661a83c994f20f262cb83c98dda0f2667083c992a60f2600b83c98ef60f265a583c99a8a0f2619d83c9964a0f2665d83c999aa0f263ba83c9969a0f266a083c9909e0f2620a83c998120f2605083c994f60f2645283c995360f2654283c99aea0f263d083c990d20f266d783c980160f2643883c9968e0f2646783c987920ff619c83fd94560ff617883fd8d820ff66a783fd8fb20ff6222841a879330241e4ca7907932a6c1e4ca7b079300341e4c34f079314dc1e4c4e10793353c1e4c6f107931f541e4c73f0793129c1e4c90307932abc1e4c6910cb509ae007826b952209ae42f826b951e09ae1db826b9c6a09ae42c826b90ca09ae3ab826b9a6a09ae670826b92a609ae00b826b8ef609ae5a5826b9a8a09ae701826b927209ae592826b84c609ae52a826b94f209ae19d826b89fe09ae291826b9e3a09ae798826b943609ae54d826b91e209ae75d826b94f609ae006826b933209ae2b1826b934e09ae29b826b873209ae409826b9a9e09ae24e826b909a09ae384826b882a09ae587826b8b2e09ae20e826b986a09ae222826b82b609ae477826b8a0e09ae1b4826b921609ae1fc826b86e609ae10c826b993a09ae414826b879a09ae65e826b99ae09ae668826b93ba09ae4ef826b8eea09ae3b7826b89aa09ae340826b969a09ae442826b96aa09ae46d826b9a8209ae005826b9a7a09ae104826b963a09ae13583c9908e0f2642083c987920ff63b283fd9c3a0ff61ff83fd9bd20ff61ec83fd86c60ff646583fd87c60ff65a383fd91a20ff61fe84e99bf213a61b084e99c2613a65a484e88687003c1a1ca91068711dc1a1c85f06872a3c1a1c3b7068721641a1c2e10687098c1a1c757068729541a1ca79068729ec1a1c8a50687148c1a1ca9b068700341a1c1ef06871d4c1a1ca8506871eb41a1cb1906871c241a1c06b0687228c1a1c0ef06870b1c1a1c511068710741a1c70d06870d0c28ac6030a2b1f6428ac93d0a2b05841a6441d883a158a288ca850a231f6c288c8ef0a231864288c90b0a2326e4288c79d0a230864288c5e10a2317ac288ca2d065511de007847785c211de2918477953611de21b847784c611de3ab847794aa11de53c847794f611de4528477952211de00684778cc211de2e98477888611de4cb8477933211de1a18477883a11de384847788f611de24e8477839211de37884778ab211de2b787f8883b266420ec997083b29e420ec59d083b169420ec597083b207c20ec289083b10743fc43438ea60d0e542834396320d0e38483438b3a132a0dbc00f036f098c0dbc757036f29540dbca79036f29ec0dbc8a5036f148c0dbca9b036f2a440dbc00d036f1c040dbc1b706872a341a1c96b068715dc1a1c1a5068717741a1c5d30687110c28841b7801e06de51781b7952206de4c081b7951e06de1db81b789a606de22681b78e0206de49c81b784c606de3ab81b794aa06de53c81b79a6a06de27f81b78a4606de78e81b79e6206de50d81b794f6)))) (q (q (ReplayFast.packedGroup 6 0x38620a80e190a6038646780e1801e038612e80e194f6038600680e1858e038630180e19812038629e80e1927a038627e80e182a21382018c0e109d5006e53d801b801e006e548801b8a46006e54d801b914a006e02f801b9286006e53f801b9442006e541801b84ba006e08c801b951a006e701801b803600c63d680318c7e00c6542803183b200c60f4803181ce089a00dca7f0037003c00dca910037260400dca8f00371b9400dc3b7003728bc00dca7b0037148c00dca9b0037288400dca830037097400dc939003732bc00dc1210037026c00dc133003719e400dc045003711fc00dc06900370b7c00dcb3d003700c400dc10100370b1c00dc10300370d4c00dc01b026317f40c84121801e04865488121930204865478121826204866d7812189fe048629181219e3a048679881219436048654d8121857204862e48121869e04864bd812192a6048671a812194f6048651081218a6e0482098ca2f026104866708121964a048665d8121969e04863bd81219696048669a81219a8a048645f81219a9e04864268121882a048666a81218eea04864428121801604865a681219a8204864238121986a048640981218a0e04861fc8121993a048665b812199a204863b7812196aa048669e8121908204861ff812186c604865a38121919e048660484e08233003c08cca7b0233229408cc52302332a6c08cc42d00bd02be604837680bf13fc02fc00f00bf148c02fcf1d00bf3cc402fca1b00bf29ec02fc8a500bf2a6c02fca9100bf338402fc75700bf34d402fc33b00bf017c057ca7f015f32b4057c0af0233254408cc9d10233131c08cc8b50233192c08cc6c302330e6408cca4302331aec08cca8f02332a3408cce0302332a0c08ccd4f023329e408cc119024315ec090c3b70243095c090c09b02430894090c9ef024307bc090c2270243050c090c1e902432a14090cd7502432684090c7a102431eb4090cb1902432144090c017024336bc090cc3502431764090c77b0243214c090cb4b02431444090cc0902433514090c84d024321a4090c87102432d1c090c8cf024306dc090c97b02431c54090c70902432984090ca51024304843fc41b793a206de71a81b7951e06de54881b793f206de27081b7911206de0e281b78b92203a02fc75700bf29ec02fc00f00bf229402fc52300bf2a6c02fca9100bf098c02fc05f036f001c0dbc2e3036f25ec0dbc947036f0b640dbc399036f1b240dbc815036f0e0c0dbca83036f21940dbca8f036f0edc0dbc1b705970284165c2cb069b1c241a6cb19069b2a141a6c291069b07a41a6c2510687042c26942cb94f60b2e02f82cb93920b2e00782cb914a0b2e29182cb95360b2e54882cb928e0b2e1cc82cb95060b2e17182cb92f60b2e16c82cb8d920b2e40a82cb90ca0b2e1c182cb951e0b2e1db82cb836e0b2e05082cb87f60b2e60482cb92720b2e6a782cb84f20b2e70182cb951a0b2e00382cb84c60b2e3ab82cb9a6a0b2e27f82cb9e3a0b2e79882cb94360b2e58782cb986a0b2e40682cb995e0b2e15582cb85220b2e31882cb87a60b2e1ad82cb824a0b2e58984d285573384155ca850557106c155c7a11b5d06de00781b784c606de3ab81b794aa06de53c81b78a4606de54d81b7952206de53d81b7801a06de0f781b78ea606de54281b78f5a06de58c81b78e1206de03581b78b2e06de07781b78a2206de3fc81b78ace06de463860880bf003c02fc26300bf1d5c02fca5500bf29e402fcd3500bf0cec02fc4ff00bf148c02fcf1d00bf3cc402fca1b00bf29ec02fc8a500bf2a6c02fca9100bf338402fc1b700bf2a0c02fcd4d00bf1c4c02fc22300bf279402fc38d00bf131c02fca8d00bf380c02fc95100bf254c02fccaf00bf005c02fc77b00bf2d2c02fcd4500bf213402fc41500bf017c155c14505572484155c67b055708a4155c64305570024155c1f505573024155ca8f055738d4155c6e5055706ac155cb25055732ec155ccd505571dd4155cb4d05572214155cd410557002c155c847055709ac155ca85055735dc155cb2f055707c4155c85705570fe4155c33705570d8c155cc9d05570c0c155cb47055732dc155c8cb05573344155c76f05572d54155cd3d05572104155c85505570d84155cb4905570f9c155cb53055721b4155cdaf05570b2c155c7ed05572b44520426b953609ae51582f080bf29ec02fc00f00bf229402fc75700bf098c02fca5500bf2a0c02fc52300bf2a6c02fc9e500bf131c02fc26b00bf0df402fce0300bf2a3402fcd3500bf2a4402fc00d00bf0aac02fc86500bf216402fc85f00bf2a3c02fc28900bf1b9402fc34300bf1bc402fc4a700bf017c1a6c709069b15441a6c47b069b072426a405f801a017e53d805f801e017e452805f894e017e604805f8de2017e548805f90be017e547805f8dca017e0d5805f876e017e71a805f934e017e42c805f90ca017e4a8805f995e017e263805f92a6017e1be805f8a46017e54d805f93ca017e389805f94f2017e131805f91e2017e75d805f99c2017e587805f8dda017e2cb805f8792017e61a805f953e017e062805f87fa017e3ef805f9aee017e360805f869a017e226805f8d32017e269805f8c06017e49e805f884a017e023805f8a7a017e165805f89b2017e27e805f9b5e017a1a1c00f0687131c1a1ca830687) (ReplayFast.packedGroup 6 0x6de3fc81b78a5a0c1208ccd750233215c08cc86f02332d2408cc7ad023330d408cc939023334d408ccce1023338d408cc3e70233005408ccb53023305d408c4031806229fa0bacc1902eb187417341218f5a048653f8121951a04863728121801e0486131812194aa048629181219536048653d8121801a04860ba8121898e04820baca7902eb148c0baca9b02eb2a440bac85f02eb110c0bac5db02eb02940bac55902eb15440bac56702eb08740bac84302eb20fc0bac7f902630dac098c61b0b29048653f81219506048649c81219a9e04867018121951a0486007812184c604866578121801a048671a8121851204862a78121808e048607081218672048600481218c760486368812183120486203846481c330d4070cce101c33324070c01701c31dec070cb4b01c334d4070cd4501c322fc070c84d01c31054070c85301c32c94070ccbb01c33354070c77501c32214070c87101c32d1c070c8cf01c30d3c070c53701c3302427040a59522029622180a5956a176a02fca7900bf229402fc52300bf2a6c02fca9100bf25ac02fcb3500bf253c02fc1a500bf0e7c02fc5dd00bf110c486401b80be006e53d801b801e006e291801b9536006e510801b914a006e548801b9286006e53f801b803602963d380a58c8a029620b80a5950a029654680a58936029603880a5951e029632180a594be24aa038ca8300e30974038c1e900e30e8c038c3b700e31b94038c071014b109431d4071950601c612e807183d201c6372807186ea134a00dcce1003729ec00dc00f00372a4400dc52300372a6c00dc8a50037017c00dc943003732bc00dca7f0037288400dca83003724e400dcb25003732ec00dcb4f00371dec00dcb4b003722fc00dcd4f00370ae400dcf1d003713fc00dc00d003734d400dcd450037213400dc4150037006c038c2e100e32a34038ce0300e33cc4038ca1b00e301c4052c7b7014b1eb4052c62f014b18fc052cb0f014b36bc052ca85014b35dc052cc1b014b242c052c905014b257c052c853014b21a4052c875014b2194052c85f014b21c4052ca8f014b38d4052cb47014b29b4052c6e5014b233c052c0a501c3251c070c95301c33354070c77501c32d34070cd4101c3211c070c85701c321bc070cb4901c30384090c3e702432d4c090c86d02432154090c841024334f4090cb5502431dbc090ccd1024332dc090cc9d02430fe4090c3f1024302bc090c1210263026c098c1330d65048647781218a6e048627e812187aa048619c81218a56048629a81218a6204862448121953e048644081218d9a04862a1870881c32a14070c1251289029645980a594be1b22038c00f00e3148c038ca7b00e32a6c038c05f00e32884038ca9100e32294038c94300e329fc038c01b00e32a0c038c25d00e30ae4038c071014b2a3c052c0a501c329e452a407189fe01c600780718a4601c678e807194f601c654d807180be01c65108071952201c64528071928601c653f80719e6201c650d8071950601c612e807180e22952052c00f014b148c052ca9b014b2a44052c643014b0e0c052c5a5014b2484052c947014b1c2424e4071801e01c600d807185c201c6546807194f601c654880718a4601c654d8071914a01c602f8071928601c653f8071944201c6541807184ba01c600680718dca01c605280719b5e01c615e80718f4201c63228071950a01c641b807183d201c631d80718eba01c62618071814201c2052ca7b014b003c052ca91014b148c052ca9b014b2294052c05f014b250c052ca7f014b006c052c2e1014b2a34052c6e5014b0edc052ca79014b30d4052ce03014b34d4052ca21014b2a0c052c25d014b32bc052c2b9014b1914052c6c5014b2c5c052c947014b254c052c0e1014b0294090ca8502430a44090c1e902430e8c090c63b0243130c090c28b024320bc090c709024301ac090c5a50225029658c80a5814a1c22070cd4f01c33384070ccaf01c329fc070ca8301c324e4070cb2501c332ec070cb4f01c31dec070cb4b01c334d4070cd4501c32134070c00f01c32a44070c94701c3254c070ccd501c31dd4070c88501c321c4070cb4701c32d34070cd4101c3211c070c6e501c30974070c52301c32a6c070c14501c32484070c67b01c3140c070c64301c30024070c2b701c318ec070c3a501c307a4070cc0901c30484070c0a1044102963d080a59a9e029667080a59506029649c80a5964a029665d80a5969e02963bd80a5969602966a280a5909a029666a80a58eea029644280a590e202965a380a5969a02966a080a5908e029654680a58dca02961db80a594f2029661a80a59c06029600780a584ba029629180a59536029603580a58b4a029607080a59146029607880a5812e029605080a59812029609080a5875a029613f80a58522029605380a5849e029616b80a582ea0296052808a82433384090cb25024332ec090cb4f02431dec090cb4b02433514090c8bf02432134090c4150243214c090c8cf024323c4090cebb024335d4090c857024321bc090cb49024337ec090ce1302430004090c2ab02432fcc090cbf502431bcc090c0b302430cb4090c0bf024338ac090c307023321d44fe40e194f203862d280e19c6a038667080e19272038659280e1997603865a780e18ef603865a580e19a8a038645f80e1909a)) (q (ReplayFast.packedGroup 6 0x1bd4052ca91014b1c64052c725014b1c84052ca7f014b098c052ca55014b017c052ce03014b1c8c052c727014b148c052cce1014b2a0c052c0a502332a1408cc25102330a4408cc1e902331d4c08cc2d7023303542d640a59522029639180a59b5e029637480a59992029600b80a58ef602965a580a59a6a02966a280a5917e02966a780a5909a029620a80a590a6029639080a5995e029653f80a59506029649c80a5964a029665d80a599aa02963ba80a5910a029643880a5968e029646780a5969a02966a080a5908e029654d80a5914a029654780a590be029622180a59c66029639280a58e32029637a80a58dee029637c80a591e2029675d80a58f5a029661a80a5814a04664fd811993520466223811987fa046609081199aea046642b811990de04665a48119823204c653c81318ace04c62a08131905a04c627e813186e204c640983ea823324fc08cc947023329e408cc5590233207c08cc339023328ac08cc131115d02963d680a5986a029666480a5802e02963bd80a59696029669a80a59a8a029645f80a59a9e029642680a5882a029642980a5995e029653f80a59506029649c80a5964a029665d80a599aa02963ba80a5910a029643880a5968e029646780a5969a02966a080a5908e029654880a5951e029642f80a58886029671980a594f202962ed80a5932602964cb80a58242029616c80a5843a02962b180a5814a04661e681198a6e04662ac811993ba046640981198ace046623e81198a0e04661fc8119993a046665b811999a204663b7811996aa046669e8119908204661ff811990de04665a48119823206de3ca81b78cb606de0b086a08243212c53c41199522046642f81198bb60466221811994f2046647881199d7604662b18119814a046629b81198ab2046640981198ace04662838119905a04661fc811996c20dc2070c00d01c3003c070ca7b01c3006c070c6f901c31bdc070c6f501c32a44070c71901c31c94070c72101c329fc070c26301c32954070c05f01c3380c070ca8d01c313fc070c52301c33c74070cf3101c3286c070ccaf01c31ba4070ccc901c31c8c070c72701c32294070ca9b01c323c4070cebb01c33384070c6e501c3038408cc71302330e3408cc37d0233251c08cc9a9023326c408cc1ab0233111c08cc119024304840dbcd4d036f06dc0e2c63f120906de6d781b7802e06de3bd81b7969606de69a81b79a8a06de59281b7997606de66a81b78eea06de5a681b79a8206de42781b79aee06de43481b790e206de5a381b7908e06de42b81b790de06de5a481b79bf606de70981b7917e06de20a81b790a606de46781b7986a06de6048a7682432a14090c26302432954090ca7902430a44090c1e902431d4c090c2d702430354090c603024316b4090c3651279046629181199536046645281198886046653f811980be046654681198dca04665488119928e04660d58119898e04664f281199c06046653c81199a6a046665781199992046667081198f5a0466135811987fa04661788119986a04666048119867204666ba81198f2e04661a781198a6e046640f8119983604661af8119824238d2070c00f01c32a44070c01b01c31c84070ca7f01c30034070ca7b01c31be4070c6f701c31bd4070c71901c31c94070c26301c32954070c05f01c32a34070c6e501c30edc070ca8301c3038408cca8502330a4408cc1e90233094408cc81d0685038600d80e18e4e038600780e19522038639080e194fe038613180e1801a038653d80e18df2038637b80e18dea038638c80e18e4a038652a80e180be038654680e18dca038654180e1806203861db80e194f2038645280e18a46038654d80e181c204663c881198f3204660f4811984a204662698119884a046631d81198ec604661d18119927a046622e81198c120466519849e81c31eb4070ca8301c3003c070ca9101c3006c070c72101c329fc070c00d01c329ec070c6f901c31bdc070c6f501c31c64070c72501c3098c070ca5501c3017c070ca8d01c31b94070c4ff01c3148c070cf1d01c33cc4070ca1b01c329e4070ccaf01c31c8c070cdaf01c31ba4070c72701c32294070ca9b01c30464070c37d01c3251c070c93f01c326a4070c9b101c3111c070c44301c303840dbc121036f207c0dbc339036f00240dbca2b036f18ec0dbc8af036f24f4098c6070c51048653c81218ab204862a881218ace048610e81219086048641f812182622a7a070ca8301c324e4070cd4f01c3380c070ca8d01c329e4070c00f01c3098c070ca7b01c30034070ce3501c30a24070c54f01c324f4070c0e102432a5431d4119803604663938119801e046654881198e42046653f811984c60466006811994f6046637c81198dee046637a81198e320466392811994aa046602f8119951a046637281199506046601881198e4604666d7811999c2046637481199992046600b81198ef604665a581199a6a04666a28119917e04666a78119909a046620a811990a604667018119995e046649c8119964a046665d811999aa04663ba8119910a04664388119968e04664678119969a04666a08119908e046627f81198a46046678e81199e62046650d811994f2046645281199536046609081199392046616c81198a9e04662a881198ace046608c81b790be06de22181b78bb6) (q (ReplayFast.packedGroup 6 0x4c654181318c7604c650c8336824302845554009801e00260048588823f029454f411d8bf20caa004c009153104666fd81199c2604660008119931e046644681199bee046646981199c1e046619b81199c5a04661818b3881c30d4405dcbf301772fd405dcb590177179c19540a588f60292057c7f9014b165c3844071934e19ca02fca7f00bf25442cc403191de00c64758031953e00c60ed81de8037159c00dc11f0c11002653d8009801e002600680098a46002654880099536002645280098036002639380098e42002653f8009801200c63d38031950a00c6018805f9442017e1e2805f8c8a017e20b805f8d8a017e541805f951a017e148805f8b5e017e49d805f80e2017e0f4805f8266017e547805f849e017e53c805f92c6017e2f3830480631d5c004cce10013006c004c6e900133324004c01700131dec004cb4b001322fc004c00f00132a44004c721001332bc004ca7f00131c8c004cdaf001329ec004c8a50013148c004ca9b00133c74004c4ff001334d4004cd4500130294004ca2100132a0c004cd4f001324e4004c84d00133cc4004cb2500131054004ca1b001332ec004c85300133354004c77500132d34004c88500133504004c8710013211c004cb4700130024018ca8f0063217c018c05f006335dc018c857006321bc018cc0900632d24018c42d006337ec018ca8d0063380c018c8730063384c018405f801e017e548805f8036017e390805f94fe017e131805f94aa017e3d6805f986a017e53d805f801e017e291805f9536017e452805f9522017e004805f951e017e42f805f8886017e719805f8036017e391805f9b5e017e052805f9442017e6a7805f9a6a017e670805f8dd2017e664805f802e017e3bd805f9696017e6a2805f909a017e390805f995e017e53f805f9506017e49c805f964a017e65d805f99aa017e3ba805f910a017e438805f968e017e5a6805f9a82017e423805f917e017e20a805f90a6017e27f805f9e3a017e798805f9436017e15c805f8e4a017e38c805f8dea017e37b805f8df2017e478805f9d76017e006805f94f2017e02f80af8b6a02be70180af928e02be4d480af919e02be07080af8a0e02be1fc80af993a02be65b80af99a202be3b780af96aa02be69e80af908202be1ff80af823202be43780af90da02be5a480af96a602be57180af8eb602be41680af867202be2b380af8a521562004c00f00132a44004c01b00131c8c004cdaf001329ec004c52300132a6c004c0a500132884004cd4f001334d4004cce100131ba4004ccc90013005c004c77b00132d2c004cd4500132134004c721001332bc004ca7f00132a0c004c93900132c94004ccbb00133354004c77500132214004c87100132d1c004cb4d00133504004c847001322fc004c4150013214c004c4ff00133c74004cf310013286c004c8a500130024057cd77015f215c057c86f015f3024057cb49015f10b4057cdfb015f2a34057ce03015f21cc057ce13015f00c4057c9b10b6900c647880319d7600c64838031920a00c631f8031986a00c653b803197e600c65fa80318bce00c6244803186a200c646281a88013003c004ca910013006c004c721001329fc004c26300132954004c7ad001330d4004c00f00132a44004c01b00131c8c004cdaf001329ec004c52300132a6c004c0a500132884004cd4f001334d4004cce100131ba4004ccc90013005c004c77b00132d2c004cd4500132134004c721001332bc004ca7f00132a0c004c93900132c94004ccbb00133354004c77500132214004c87100132d1c004cb4d00133504004c847001322fc004c4150013214c004c4ff00133c74004cf310013286c004c8a500130ae4004c26300131c94004c71900131bd4004c6f700131be4004c727001323c4004cebb00130034004ca790013017c004ca8d0013380c004c6e50013233c004c031001316d4004c947001326a4004c9b10013110c004c0e10013141c004c3f900133274004ccb700133344004c76f00132d54004cd3d00132104004c3ff001321bc004cb49001337ec004ce1300130004004c119001321b4004cb53001337dc004ce0f001338b4004cb3b0013382c004cdf100130c0c004c2ff00130cdc004c009015f0ce4057c537015f0474057c0af01770dcc05dc821017702ec090c79502431e44090c799024307a4090c6d30243195c090c3a3024323ac090c1611319047654d811d9836047630e811d817e04763c7811d8f2e04761a889c2823329e408cca7b0233338408cc00d023325f408cc8d70233031408cc82102330dcc08cc0af023328e408e40e194f2038654d80e190ea038640980e19836038627e80e187aa03863c780e18f2e038609780e18a56038650f8656814b003c052ca91014b006c052c721014b29fc052c263014b1c94052c719014b1bd4052c6f7014b1be4052c723014b29ec052c8a5014b148c052ca9b014b3c74052c4ff014b0034052ca55014b3cc4052ca1b014b0384052ca8f014b217c052c283014b110c052c0a502330e3408cc947023326a408cc4470233048408cc21d02330f3408cc69b023310ec08cc7c302330464098c1c50f81046653c8119953604663ea811985e2046641a811982a604663c981198f2e046624481198a82170a052c00d014b003c052ca7b014b1be4052c6f7014b) (ReplayFast.packedGroup 6 0x96c05bc00f016f096405bca7f016f2874548401f83b6007e141801f8e3a007e548801f84d6007e0ed801f8c92007e593801f950a007e0f4801f816e007e006801f8452007e00f81b7828a06da00fc283003f09ac00fc1db003f192400fcb27003f2a1400fc1e9003f007c127c0b7049f0024127c00d049f1604127c227049f08a4127c81d049f29e4127c80d049f04f4127c575049f226c127c24f04ff16e405440b783b602de14180b78e3a02de13f80b7801202de13580b7816e0a2e54d828b8a422a6205bc0b70d6d0a0e13f828385060a2e2908a9885070a0c145c1db05171c8c548428384d60a0e54d828380120a0e53f8283816e1ada13fca9704ff003c13fc00904ff2a4413fcaf104ff287413fc37d04ff29fc13fc12d04ff09fc141c727050726c4180427f801e09fe548827f943a09fe0ed827f84d609fe324827f964e09fe004827f94fe09fe096827f950a245a135ca9904d7003c135c00904d70034135c52704d72a44135ca7b04d72a5c135ca1d04d72294135ca7f04d716d4135c12d04d71e24135c0470c05076e0ed8a7a8477229455241db950e076e0ed823b8a4e2a620edc00f03b708ec0edca8703b7003c0edc00903b729fc0edc12d03b7098c0ed424f828a093e105824f827e093e320824f84a6093e4a587e6848b29ec122c0a9048b180c122c89b0d3508ee50e8a9083b72a5c0edc00903b729fc0edc1d103b700340edcaf503b7180c0edca0d0b690386070874482d7384c0b5ca0f1c05044e547811380de044e08981c2801f29ec007c1db001f2a5c007c00f02d72a6c0b5c5211531003e122800f8476003e54c800f801e05ae0ed816b952e05ae004816b952205ae394816b8c9205ae3e7816b8ca605ae3e3816b950605ae542816b84b605ae318816b844e05ae40e816b827e05ae04b816b94ae05ae1be816b958a05aa122c1db048b2a5c122c527153108ee0ed823b952e08ee543823b8a4e2a620edc1db14f5089610c890483b7003c0edc1db044b0024112c225047708ec122c7bf048b2a3c122ca99048b2c0c122ca91048b2594122cab909a508ee0068582844b2a6c112c23b044b2a44112c1db044b2a0c112c7cf044b0894122c00f048b1ca4324423b952208ee007823b83b608ee004823b801a08ee4a8823b8e5208ee09f823b924a08ee04d823b94f208ee2ba8582844b003c112c1db044b0024112c00d044b0b14112c581044b29e4112c5750b05076e53d81db801e076e54381db83b6089654c82258a4e089629182259522087654d81ef92a207be452839883bf1c8452141db950e076e45281db801e076e00481db9506076e12b81db8b02076e53c81db8aea076e006860283b321f459b417190e22d1a0aeca7f02bb08a40aeca4102bb07d4568411194be1fc2007c009001f003c088c11102bb05c40aec15d03b32a6c0ecc521153105c60078171822205c654b817183b205c654d8171953205c653d8171950e05c60048171801a05c65818171952205c645281718e4605c64b281718b5e05c638181718e0a05c6324817189a605c63bb81718ef205c63b081718ee205c62188171951e05c642f8171920a05c6141817083b3057400441c59c1626520aeca8702bb1f3c0aec6fb0c91044600781118012044653f811184c604462c08111822205762938a9882af275c53c41118222055e54d81578a462a62088ca7f02232a5c088ca7b022329e4088c26302230024088c00d02232294088c39902230df4088c3e90c05003e004800f8dfe003e004800f8df6003e004800f94fe003e541800f825a003e48b800f950a003e00781118222055e3d08a8682232a6c088c5231531018e548806390c619f2007ca7f001f0024007c12d001f2a0c007c917001f2a14007c00f00c71e84543400f801e018e2938a98801f2a0c007c00f00c73c74031ca9700c70024031ca7f00c70744031cd4f00c734d4031c33b00c704b4031ca8300c7245c031cd7500c72144031ccaf00c724e4031cb2500c732ec031cb4f00c72a14031c9a100c73354031c3e100c72d2c031cd4500c72134031c86900c7002c031c25900c71604031c92500c71adc031cc0900c713fc031ca9900c73cc4031c52300c70b84031ca1b00c73aec031ca8d00c7380c031c8f100c72904031c15700c70574031c23b00c72fcc031c06302230fe4088cc9d022332dc088ccd102230f7c088cb4d02233504088c8470223215c088c36302232d1c088c8cf02231e84088c7ad022336bc088c3a7022330d4088c86f02230404088c10302230354088cb4902233064088cdfb02230374088ce1302230dcc088c821022320f4088c3dd02232d54088cd3d02232104088c855022321b4088cb53022337dc088cb63022306f4088c36f02232364088c64302230f8c088cae7022314dc1ed400f8012003e53f800f83a2003e12c800f8b02003e096800f922e003e542800f94f6003e006800f945e003e2c4800f8e0e003e154800f952e003e54c800f8a46003e548800f9302003e547800f80de003e1db800f8386003e269800f889a003e088800f8a36003e4b5800f8b82003e546800f85ba1b42004c00f001300240e2ca97038b149c54c41b794fe06de0f481b7844e06de04d81b794f206de2ba81b78c8206de3bf80a8835326d45714161894205865998161880a1cf20a9c2790489)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbce30482f3920e0bce17983c18ff60f063fe83c1852a0f0624e879c84d709ac15ec10b057b2a1c15ec00d057b2a0c15ec259057b2a6415ec2d5057b074415ec727057b2a4415ec221057b028415ec229057b07b415eca55057b29e415ec3fb057b29ec15ec8a5057b217c15ec981057b0e0c15ec643057b003c15ec3eb057b24ac15ec93f057b127415eca9b057b0f0415ec3e3057b12ec15ec991057b0ca415ec4730a2d09ae085826b9b5e09ae54c826b87f609ae543826b84a209ae6ba826b9a9e09ae69a826b950609ae49c826b84b209ae110826b94f609ae452826b901a09ae657826b85c609ae050826b981209ae063826b802209ae073826b986a09ae0c6826b993a09ae65b826b99ae09ae15c826b9a8a09ae426826b90d209ae0b8826b867609ae428826b90a609ae006826b85aa09ae0e8826b99c209ae155826b9a8209ae423826b90ae09ae2ef826b9bf609ae439826b92fa09ae54e826b8e4e09ae78e826b813e09ae114826b83da09ae0f5826b883e09ae547826b9c6a09ae561826b80c609ae546826b9c0609ae372826b84d60af61d18f3084d72a0c135c4bb04d712e4135c32904d718ec135c76304d711cc135c18b04d713e4135c04704d702ac30440119e3a004654180119272004612c801195320046110801194f600464528011901a0046657801185c6004654880118b4e004605080119812004606380118452004608580119b5e00466a780119a6a004619d801187f60046543801184a200466ba801190a200464298011801a0046167801194d200461c5801184d600463938011839e00460eb801199c2004611a801180220af654d82bd93420af600b82bd97e60af603182bd99aa0af66a282bd951a0af670182bd85560af642682bd9a820af643482bd908e0af60b882bd90ae0af646782bd8bbe0af66fd82bd9c260af600082bd96de0af664e82bd996e0af64be82bd953a0af66fb82bd9c1e0af671682bd857a0fae21b83eb95220fae54c83eb95060fae12c83eb94aa0fae53c83eb82160faa15eca9b057b23c415ec259057b08a415ec233057b0a7415eca99057b07ac15ec00d057b107c15eca8f057b38d415ec6e5057b076415ecf31057b136c15eca1b057b041415ec337057b1d8c15ec303057b062c15ecdf1057b010c15ece0b057b273c15ece2905790fae54383eb90be0fae00783eb893a0faa1fdca7b07f722941fdca9907f700341fdca9107f7169c26b43f991460fe658383f196321c221f7ca2f09e10fb654783ed87ea190a1f5c64307d7262c1f1c5a507c719ec38443e18856294a085ca8302172a64085c10b07c31e841f0ca8507c313141f0c4c307c30f841f1c13507c70f8c1f5cb1b06c50f8e54183e38c760f8e0f483e384b20f8e0538ae487c32a0c1f0c2590c61042e548810b94f6042e541810b84b2042e452810b9532042e006810b8b4e042e1f0810b826a042e391810b8f42042e542810b83d2042e1b1810b89ee042e40e810a87c32a0c1f0c25907c31e841f0ca850c610f7e44f842c850f29ec143c9c1050d009e01380ee87bb16741a443db887a16f203dc1b700f50d7e57a835f94f60d7e1af83db960a2b721e9c5770c050f3654383cd801a0f3612b83cd853e0b521e4c1db079312cc1e4c4571519031e43a80c787ca031e60d80c79832031e06386f28767089c1d9c0ef076707b45b5428781520a1e1438604875b38d41d6ca8f075b3bf41d6cebb075b107c1d6cf1f075b076c1d6c3a3075b144c1d6c119026d0e9e53d83a78aea0e9e1d383ad8bae09121d3ca7b074f15d41afc35f0d690e8e54d83a387ce286a1c0ca7907031c941c0c6f707031bd41c0ca9f070314b42ac437791420dde43183778aee0dde4838377929a180a1bac5ef06eb159c30243738fea29e21b8c8a507250dbe21f871486d70df41b5c95109550d965768a9686c70a443424361950a0d86235836188d20d86323836195960d8634a828c86bf171c122435d914e20421a6ca7b069b0d3453f435b8afe0d6e22c842886a7203453d434d8aea0d36523898285671894159c2b30c9101ee194807b878e01ea0b6c16d07490af643d82bd9c460af644582bd90f20af654982bc868738d41a1ca8f0687053c1a1c0ff0687389c1a1cde7068721ec1a1cdf10687222c1a1ce0b06873afc197ce23065f0934514432b910613ea15ec8c309f50ae65a782bc802f005c15c4307969e0ae2180c32f19790b9e1978cba85c72c9465d42e187020fb2165c37307d90b1e1c08820858b0d8c5a342bd87c22d2a15cc77b16950ade1ef8b4c85571dd45a6426187e20fe20b0c26102c1006e00d8a7a845f08bc1ae40d981b22a0a145c9011521003e0078a9083bf077c53f4289894e29ea0d2c1a515210a0e59e8a7c84ff148c57e426b94022a1a127c575157d077639381dc828f05140a3412187660482125c2d9051100fe1258a82803300fc00c41db87de2a5a00fc3b909d9003e4a3800f92f22052006ca7b001b076c006ca91001b1c8c006c1db001b007c006ca83001b0034007c7cf001f09ac324400d952200360ed800d8e460036007800d9532003654d800d8a42003600f800d9506003654b800d914a0036415800d84d60036006824f8c92093e3bb85ae836f2a340dbce03036f0bfc30f40b784ce02de09680b78142088200fc01f016f) (ReplayFast.packedGroup 6 0x9e2d38027824a009e1fd802789b6009e08280278ec6009e541802784b2009e53d80279532009e52a802794f2009e0308027844e009e119802781b2009e49e8027846a009e5f98027846e009e0f680278216009e6d7802787f6009e543802784a2009e6ba80279a9e009e69a80278022009e096802799c2009e4d08027801a009e5488027951e009e56180278f5a009e61a8027859e009e6048027818e009e0c680279272009e64e80278602009e66a80278556009e6a08027908e009e42b80278bbe009e03180279c06009e0818027853e009e54d80278156009e47880278536009e14e80279c6a009e45280278b4e009e00b80279a8a009e426802790d2009e0b88027826a009e092802788ca009e79880278116009e657802792a2009e0c080278c06009e38a80279336009e200802782ae009e40a8027896e009e43380278612009a0abca9102af25440abcd7502af34d40abc9a102af005c0abcd4502af21340abc86902af05c40abc33b02af21440abc85302af233c0abca9b02af00340abc41f02af3c740abc3a302af2a740abc36502af25f40abc01502af087c0abccb902af05d45ad40d994f6036654180d984b2036608580d99532036652a80d9802203660a280d9825a036600680d99522036654780d99586036654380d980c2036614f80d99536036605580d991e2036645280d98b4e03666d780d987f6036612880d99aea03666a780d99a6a03664d080d999c2036600b80d99a8a036642680d990d203660b880d9826a036609280d994f2036649c80d98e4e036615a80d982fa03660bf80d980c603663d680d987f2036665780d99c06036661a80d99226036679880d989b6036605080d985c6036608280d99812036666a80d988ca036615580d99a82036642380d990ae03662ef808a81572a44055ca7901572294055ca8d0157253c055c57701570e7c055c1a50157218c055c06301570c8c055c1cb01571fec055c9070157110c055c8e101572534055c4890157006c1c040619532018600680618022018609680619522018654780619586018653d8061914a01862d38061821601866d7806187f60186543806184a201866ba80619a9e018669a8061934201866708061802e01866a28061909a0186434806182e2018609a8061824a0186541806184b2018652a80619272018616a8061871601863288061839e01860eb806182f601860b7806182fa01860bf8061820201860318061995e01866048061951a0186701806185c6018666a8061855601866a08061908e018642b80618bbe01863d68061986a018603080ab953602ae47880ab9e6202ae26d80ab820a02ae23280ab8156036611380d9903a036604b808a81572a6c055c8f1015730d4055cd75015734d4055cce101570b8c055ccd501570aac055cd410157211c055c8570157177c055c01701573514055c84d015721a4055c17101570cec055c8510157214c055ce030157233c055ca8d015738d4055ca8f01572a44055ca990157169c055c00d0157107c055c20b015707b4055c08b01570d44055c2db01572aac055c02701573c74055c8670157286c055c90701571384055c1570911022e71a808b9bf6022e709808b8606022e6fa808b9c1e022e716808b83b2022e548808b9536022e1fb808b801a022e20f808b911e022e69a808b8676022e6ba808b90a2022e429808b919e022e75d808b951e022e77e808b818e022e0c6808b993a022e65b808b92fa022e54e808b9be2022e1d1808b87ce022e705808b9e3a022e446808b9c52022e234808b896e022e3af808b90f6022e1c7808b86ce022e445808b8652022e75f808b865a0cba030ca8d00c32a3c030ca8300c30964030c4bb00c312e4030c46500c30364030c47100c3082c030c1ed00c313e4030c08b00c30ca4030c37900c30b6c030c02700c3219c030c30b00c31984030c4410801009e5468027951e009e18e802785ee009e0308027804e0d12045ca8d01170bec04540119506004612c801184420046114801194aa004653c801182160046543801194f600464528011952200464068011802202ae0ac80ab857a02ae14f80ab845e02ae54d80ab8e4e02ae0e880ab93020faa008c01101572a0c055c25901570884055ca7b01572294055c09f015708a4055ca55015729e4055c10b01572a1c055ca8f015702ac0c7c233031f063c135c2b504d7093c301418f801a063e085818f9586063e541818f84b2063e110818f94f6063e452818f901a063e04f818f859e063e3d7818f8316063e023860281572a3c055c01101572a44055ca7b01572294055ca990157169c055ca8301570964055c22101572034055c0a10157027c055c229015707ac055c3fb0157042c055c00d01570b54055c38b01571c9c055c0e301572b0c055c06301572d94055ca8d01571b94055c4db01570414055c63b01570cdc055c18b015711a4055c047015712dc055c91b01571824055c31301570c3c055c0ab031f02c41a240119506004612c801195320046110801194f600464528011901a00465488011813e0046114801183ea004652a801194f200461fd801182160046543801184a2004622680118022063e135818f8542063e14f818f856a063e119818f845e063e0c782f383220bce54682f386fa0bce02382f390c60bce41182f38646)) (q (ReplayFast.packedGroup 6 0x136c030ccd500c3233c030cb1900c31134030c10500c30aac030c49100c33504030cc9d00c3211c030ccb700c3215c030c97d00c3177c030ca9d00c3018403dca9b00f70bc403dc921015d0186546806180c201ee78e807b881e01ee282807b89761a4a030c41f00c3143c030c50900c31cac030cef300c3221c030c88d00c33aec00d40438c0a010e58285ae8037380c00dcdfb0037384c00dc001003737dc00d402798120f9200dc3c700f500563d08a8680232a64008c10b00232a1c008c3fb0023004400aca8504a100460088015825a005609a8015824a005654c80159506005612c801594aa005653c801587f60056085801594f600564528015801a005654880158b4e005600a801b90be006e0ac801b9302006e013801b9536006e1f5801b8e4e006e38c801b8e86006e495801b8886006e45e801b918a006e26d801b91d6006e4a6801b8912006e082801b8036010e31d80438ec6010e49e8380804f2a0c013c259004f2954013ca79004f04b4013c5a5004f2a44013c981004f0514013ca87004f0f34013c4b9004f1c9c013c465004f003c013c709004f0d6424e40159522005653d8015914a005654c80158b4e0056541801584b2005652a801587f600560858015950e00560068015951e0056561801580c2005614f801595360056055801581b200566048015802a009e39080278086009e0508027903a009e1bc802785b6009e11a80278466009e5f9802787ca009e013808b820a022e087808b868e022e189808b86220622021c00d00872a3c021c3fb0087010c045c105089d010e0858043950e010e54c8043801a010e541804384b2010e06c8043859e010e6048043818e010e6d7804387f6010e12880439aea010e6a780439a6a010e0088043825a010e4d0804399c2010e00b80439a8a010e426804390d2010e0b880438676010e428804390a6010e49c80439522010e00a80438e42010e657804385c6010e66a80438556010e6a08043908e010e42b80438bbe010e6fd804390e6010e75d80438206010e53d804394aa010e54780439586010e0308043853e010e54d80438156010e47880438536010e14e8043826a010e0928043883e010e31d804388ca010e3b180438312010e021808b804e022e113808b812e022e073808b986a022e0c6808b993a022e65b808b92fa022e54e808b837a022e798808b9436022e04580e39e3a038e70180e388d2038e18a84b6804f38d4013c10b004f36bc013ca99004f0fec013ca87004f0944013cd75004f353c013cd35004f0044013c12d004f2684013cce1004f005c013cd45004f2134013c869004f05c4013ca83004f24e4013ca91004f0054013c721004f32bc013c2e3004f3354013c2ab004f3504013c847004f215c013c5df004f37ec013ca7b004f0964013ca55004f0034013ca8f004f2b0c013c061004f0a7c013ca9b004f02ac013c465004f0c0c013cdf5004f3854013c29d004f0364013c2cf004f040c013c29b004f04d4013c63b004f0494013c763004f0624013c043004f273c013ce2b004f0764013c33b004f2144013c853004f21cc013cc09004f3aec013c3f7004f23c4013c41f004f223c013cefd004f08d4013c237004f2fcc013cb6f004f3274013ccb7004f25f4013ca9d004f06f4013cdf1004f2234013ce11004f389c013c87b004f222c013cebf004f3cc4013ca1b004f1d7c013cf1d004f0d9c013c4b7004f28a4013c315004f3af4013ce0316bd00560858015950e005654c8015801a0056541801584b20056604801594f6005652a8015802200560968015952200565478015958600560308015853e005654d80158156005671a8015914a00562d380159b5e00561fd801584a200566ba80159a9e005669a8015934200566708015802e00566a28015909a0056434801582e2005609a8015824a005619d801590a2005642980159272005620f801580c600563d680159c06005661a8015919e0056013801586a200560508015903a00565558015846a005678e801597e600561f2801596de005664e80158602005666a8015855600566a08015908e005642b80158bbe005600a80e392fa038e54e80e387463cc200ac3e5002b2dbc00acc9d002b32dc00accb9002b32bc00acb6d002b254400ac0dd002b00540ba40279532009e0858027801a009e541802784b2009e06c8027859e009e53d802794aa009e5488027951e009e5618027950e009e0308027853e009e54d80278156009e45280278b4e009e1fd8027804e038e071815782ae06060828181821e28d20abca7b02af22940abc02702af20340abccaf02af025c0abc10b02af36bc0abca9902af0fec0abca8702af09440abcd7502af353c0abcd3502af00440abc12d02af33840abc9a102af00340abca8f02af2b0c0abc7ad02af30d40abca8302af09640abcc0902af031c0abc18d02af24e40abcc9d02af0c040abccd502af0aac0abcd4102af211c0abc85702af177c0abc06302af380c0abca5502af01840abc29f02af2a6c0abc0ab02af23c40abc01702af35140abc84d02af21a40abc17102af04d40abc12502af11940abc76302af3cc4045402794f6009e541802784b2009e08580279532009e52a80278022009e00680279522009e54780279586009e543802780c2009e14f80279536009e0558027914a) (q (ReplayFast.packedGroup 6 0x1ec010cc35004335d4010cce100433aec010c8a5004329e4010cc0900432a44010c7a1004336bc010c9a100433bf4010c71300432c64010c709004301ac010c597004303bc010c0790043188c010c575004314f4010c79d004332bc010c4fd00431f54010c02102c9022e4c7808b8606022e6fc808b9c26022e6ba808b9b5e022e131808b9c6a022e77e808b9522022e006808b883e022e69a808b8e4e022e328808b8e42022e1e6808b8a0a022e287808b8a12022e286808b995e022e6a6808b8e56022e755808b996e022e423808b92fa022e42b808b953a022e2ef808b9bee022e08c808b9c1e022e443808b8ebe022e716808b9e3a022e1b3808b83b2022e25b808b8686022e172818880c307d4030c46500c304d4030c12500c304b4030c14500c329e4030ca9100c31eb4030c06100f7219403dc56f07b9018661a80618502018654680618ec60186701806199c201864d080618e260186604806187ca01865b780618922018664e80618602018666a8061855601866a080619d760186452806194f2018654880618f4201866d78061951e018677e806196320186384806180d601862cb806181de0186020806180ca0186194806185f60186237806180f2018602380618a7a018618d806189fa01861b4806196da01862ba8061995e01861c780619e3a018614080619aea018600b80619a8a0186427806190d201860b8806186760186435806190a6018646780618ec6018665b806199a201865ae80619a7a0186424806190ae01862ef8061907a01861ec8061908a018642a8061953a018608c806180c201ee443807b965a100203cc37500f3180c03cca4f00f31d1c03cc85900f3188c03cca9f00f31f4c3ce405b8aee016e524881a803729ec00dc0110037229400dca9900372a3c00dc0150037098c00dca55003729e400dc0270037010c00dc5e900373aec00dc3750037302400dca9100371e8400dcdaf0037003400dc3b7003710cc00dc9a1003734d400dc2290037088400dc09f0037028400dc0970037203400dc0e70037035400dc0790037180c00dcc350037306400dca8d0037011c00dc56f00371b9400dc4d70037113400dc05b0037338400dcf310037136c00dc1050037006c03dca9b00f70bc403dc9e500f71f5403dc99700f7248403dc7f900f7057403dc59700f71b2c193401b8502006e6ba801b995e006e389801b87ca006e5b7801b81ba006e165801b996e006e668801b96ba006e69e801b951e006e546801b8dca006e248801b96da006e41e801b87b2006e422801b90aa006e54e801b85ce006e66a801b856e006e6a0801b9092006e42b801b8bbe006e701801b8572006e6a2801b8676006e427801b882a006e429801b90d2006e0b8801b919e006e20f801b8976006e00d807b865201ee17f807b80f6022e207808b88c2022e1c784b680f738d403dc71300f70f9403dcb6f00f732bc03dc2e700f7335403dc2b900f7351403dc0dd00f70b2c03dccb700f7334403dc2b700f7350403dc84f00f721a403dc17100f72d7403dcd3d00f7212403dc85700f7177c03dcdfb00f7384c03dc49100f72db403dc83d00f70f6403dc84500f7215403dca9d00f737dc03dce0f00f738b403dc1d900f70f1c03dcdf100f7382c03dce2900f721ec03dc88b00f73afc03dc33b00f7105403dc85300f7233c03dc1f500f73bf403dca9100f73c7403dc06100f7062c03dc4d900f71d8c03dc39900f707ac03dc05d00f71cac03dcd4d00f70f5403dc88700f7205c03dc24d0cb101866fd80619c26018611f806180b201860aa8061827201864d9813680b7098c02dca8f00b70edc02dc1d100b710c402dc1c300b7044c02dc3e900b7016c3b140278022009e53d80279522009e54c8027951e009e00a80278f42009e6d7802784c6009e52a802794f2009e0068027876e009e21980279342009e71a80278e26009e4528027883e009e69a80278676009e5838027859e009e53480278716009e031802799c2009e54680279c06009e00b80278dca009e6a2802780c2009e0a28027824a009e0be802782fe009e0bd802782de009e3d6802787f2009e65780279926009e61a80279226009e04f80278142009e17180278c06009e013807b99aa01ee0c6807b855601ee64e807b9a8201ee58c807b996e01ee427807b9e6201ee26b807b89b601ee384807b99a201ee20a807b84ee01ee082807b80d601ee29e807b96ba01ee429807b9aea01ee232807b81e201ee27e807b9a7a01ee434807b860601ee060807b884201ee424807b82e201ee465807b865201ee5b6807b90ae01ee17d807b907a01ee2ef807b863601ee1ec807b871e01ee044807b908a01ee78e807b880201ee42a807b8a1201ee54e83a280c334d4030ca9900c32a3c030ca7b00c30044030c01500c32684030c00d00c32a44030c7a100c329a4030cce100c3005c030cd4500c30edc030c43300c3098c030cb0700c3018c030ca8d00c31b94030ce0300c30e2c030cdaf00c32954030ca7900c33bf4030c71300c32294030c33b00c308a4030c22100c308e4030c27100c3027c030c0a100c3025c030c80d00c31bc4030cc0900c33534030cd7500c3180c030c28900c332bc030c3e500c32dbc030c84d00c32144030c86900c315bc030c2e700c3214c030c17100c33cc4030c4d700c3) (ReplayFast.packedGroup 6 0x22e495808b8ce6022e432808b90b2022e4d3808b9242022e54f808b942e022e2cb808b8496022e384808b8292022e2a8808b960a1552044c00d01132a64044ca7b01132294044c5a7011301ec044c0630113380c044c00f011336bc044c015011335dc044cd3501130cec044ca3f01133384044ca8501130314044c87501130044044c7130113009c044c26301130194044c44d01131314044c4c3011312f4044ca9b01130224045c38b01173024045c0dd01170984045c4db011710ac045c49101173274045c30101170c1c045cd45011721ac045c85301172954045ca790117010c045c437011717a4045c5e5011701e4045c77901173534045c84d011721a4045c1710117233c045c7df01170dd4045c1010117075c045c1cf01172a34045cf310117107c045c8eb01172384045c94d01171224045ca6701170e9c045c60301171984045c6c9011732bc045c56f011723fc045c947011732dc045ca9f0117335c045c33d01170294045c2ab01170be4045c53f0117151c045cd41011737e4045c4fd01172204045c8470117384c045c2c70117281c045c00101170674045cf1d143501e6452807986ea01e654d807993ca01e636c8079893e01e64cc8079932e01e64908079929a01e603c848881132a34044c263011309bc044c6dd011308a4044c68f0113266c044c17b011305bc044c17d01131194044c2fb01130c6c044c089080101ee51784da801f2a64007c015001f2a14007c065001f12f4007ca9b001f0044007c9e5001f1134007c7c5001f127c007c8ef001f0034007ca7b001f2294007c969001f28bc007c027001f098c007ca55001f29e4007c593001f2484007c997001f2664007c993001f1c8c007c07b001f2a3c007c85f001f1694007c383001f0614007c00f01170df4045c56f0117159c045c3e9023d01ee54c807b94f601ee452807b802201ee00a807b950a01ee013807b8b4e01ee032807b897a01ee54d807b93ca01ee391807b8f8a01ee226807b8b2601ee4c9807b933201ee4cb807b84c601ee52a807b94f201ee490807b801a01ee4b4807b945e01ee24f807b91c201ee477807b91ce01ee3a3807b947e01ee1af807b86ea01e630180798ade01e654f8079814a01e64a380799392285a032ca7b00cb2294032ca9900cb169c032c00d09ad01864a38a16804f29ec013c011004f0034013ca99004f2294013ca9100432a1c010c5a700431c8c010c64900431f1426b401580420056131801594aa005600a8a788037006c3a140218f422a1a00ac01500432a44010c85f004329ec010c01100432294010c905003722f400dc8c500371a6c14340159dfa0056548801594f6005600880158e26005645280159532005669a8015867600560068015951e00561db8015802a006e131801b9342006e219801b94aa006e53c801b8f42006e6d7801b804e006e021801b9812006e1ba801b9d76006e2fa801b8bd2006e2f2801b87ca006e5b7801b803600860a28021825a008609a802199c2008600b80219a8a008626b802189b600862268021820a0086248802188ca008664e80218602008666a8021855600866a08021909e008602d8021951a00867018021860600860108061882a018604f8061812e01861058061901a0186073806181aa018642980618c0601866578061986a018660c80619196018602380618ade018665b806181ba0186668806196da01865ae8061907a018669e806187b201864248061908a0186209806187fe01860b880618bbe0186030806595360196178806593ca01963ea80658ff201964b880658dae01962cb80658e1201964d580659352019648280658432285a030ca8f00c30edc030c00d00c3135c030c4db00c30414030c12500c32a34030c76300c3380c030c46500c33cc4030c13500c336bc030c26300c3107c030c4bb00c314ec030c06500c31a3c030cd7500c30bec030c46f00c32154030c31b00c32a74030c38f00c30464030cf1d00c3221c030c72b00c3142c030c50f00c31004030c16f05a9008654c8021951e00861db8021801a008653d8021802200865488021802a0086219802184c6008652a802194f200864528021808600862f48021803600860a28021825a008626b802189b600860828021824a008602d8021951a00863b1802188ca0086226802186ea0086113802183ea0086010806195360186178806193ca01863ea8061932e01864d780619332018624f8061929a018630180618ade018649e80618d960186265832680430044010ca7b00432a44010ca9900432a3c010c01500431e84010cdaf0043098c010c22700430edc010c00d004310cc010ca55004329e4010c02700432294010c043004317d4010c5e900431794010c01b00430514010c12d0043135c010c281004335d4010cd3500432684010cce10043005c010cd4500431c4c010cc0900430f94010cb6f004304d4010c4db00430414010c49100433274010c30100433354010c2ab00433504010c84f004321a4010c17100430cec010c86b0043214c010c05b0043380c010c8cf004307d4010c46500432a34010c30300430494010c76300431134010cf3100433aec010c1010043040c010ce350043107c010c4bb0043263c010c08b00431eb4010c06100430d44010caab00430d7c010c17500432ca4010cf1d0043)))) (q (q (ReplayFast.packedGroup 6 0x4653f8011801e004654b8011808600465b28011872600462d3801194b6004652a801194f2004600880898142022604b80898652022654c80898b4e022600680898f4202265428089898a135a008c2210023089c008c8a3002305140084079953201e6006807994fe01e60078079952e01e6021807996ca01e61c980798b4e01e652d807994f601e652a807994f201e64e38079816e01e604f8079812e01e6194807980f202261f4860280f32a1c03cc4d700f323b4324406587e20196542806583e601960e084d680872b0c021c981151d0076262801d81820076542801d803a03c201ac563006b0bd401ac1c70c9d00ce1c884b6804f0034013c3af004f13cc013c0c101dd008e1c78804803b01ac1f8401b84ae1d3a00cc669003316941f84015950e005612b89fe80230fc4008c7b700232a14008c0f3002309f426b400f801e004653f8011952200463908011802a004654380119522004654c801194f600464b28011801e004653f8011914a00464a88011801a004600880198032006e132801b84ae006e158801b938a006e541801b803600761c18a8e803729fc00dc951003722d400dc34d003729e400dc9e500372a6c00dc45d0037259400dc80d0037003400dc497003701a400dc77d00371da400dc77300371a1c00dc5af0037181400dc07b003727b400dc1fb003704ac00dc14300370dbc00dc4bd00372a1400dc6370037176400dc01b0661006600a8019950e0066008801982020066007801994fe0066548801992a2006653d801995320066452801992ca00664068019801a00661108019844e00660a28019827e006602a801980be006632580198d760066361801994f2006654680198ada006602480198706006603d8019951e006638a8019902a00660fd801980d2006616f801983ca00664338019805a00661a2801980960066011801980320076541801d803a009e0198027804e00d6384803585ea00d631f80358c6e00d629d80358b5e00d654d80358bca00d611d803593922572013c0270ab900ce547803394f200ce2ec803384fa135a00eca85003b080400ec205003b034400ec01d00671eb414140278c660a2200eca85003b02e400ec01b0199006653f8019952200664a88019901a00661108019844e006602a8019828a006602f801994f200660a18019801a00664b28019827e006603d8019902a00664338019951e006603480198c960066546801985be00660848019866e006635d8019809200660168019809600661a28019950e00660fd80198e2a0066361801983ea00660808019820600660f48019803200763c0801d8efe007645a801d942e00762d7801d82420076201801d843e0076043801d865200761d9801d815a00762e2801d8c72180200cca85003329fc00cc1690033008c00cc3370033079400cca8f003329e400cca8700331eb400ccb190033176400cc4d7003302e400cc44d0033006c00cc0cd00331e7400cc0cf0033034c00cc2a10033007400cc1e300330cd400cc3cf00330abc00cc2d500330efc00cc1dd003329ac00cc471003313e400cc43d003300cc00cc0350033256400cc019004f0ccc013c08f004f0534013c1b10795006e30c801b8c42202a008c01500232a1c008c00f002329fc008ca9100232544008ca7b00232a64008c8a500232594008c80d0023004400dca8f0037125c00dc01b004f0994013c257004f22d4013ca83004f1df4013c34d004f16bc013ca79004f18dc076401b951e006e006801b8716006e110801b844e006e0a2801b80be006e53c801b80d2006e076801b81ee006e136801b8f5a2a1200ac00f002b29fc00aca91002b254400aca7b002b2a6400ac8a5002b259400ac00d002b1ca400ac0150037009c00dca8f0037006c021c2c300871924021c21b0087135c021ca85008712f4021c7c500872a6c021ca830087096c021c8b50087136c021ca61008728bc38a40279522009e4938a228037003c00dca7f00372a4400dca7b00372a6400dc8a50037203400dc01b004f29e4013c7b701d9006e53f801b92a2077a00ac00f002b29fc00aca91002b1ca400ac951002b29ec00aca99002b229400ac965002b203400ac00d002b088400ac227002b051400ac76d002b29e400ac383002b2a3c00ac7b7002b176400ac7a1002b2a1400ac27d09ad0046548801190be00464c08814801f2a44007c00f0023004400aca99002b005400dca850037019400dc4bd00372a6c00dc9e50037113400dc0270037098c00dca55003729e400dca7b0037229400dc00d0037194400dc6dd00370a6400dc9a9003726ac00dc8e10037285c00dc905003708641af400f94f6003e008800f804e003e131800f94aa003e53c800f801e006e547801b914a006a007ca99001f0054007ca85001f0194007c4bd001f2a6c007c00d001f29ec007c8a5001f169c007c07b001f10dc007c00f00871134021c0270087098c021ca55008729e4021c011008728fc021c08900870b54021c04300f30a9c03cc5e900f3179403c408995320226006808994f6022645280898b4e022651f808980f602260318089802a0226542808980ca022625e80899536022621b8089802202264f28089889a0226013808984c6022652a808994f20226021808986ea02262f480898bca022603c80898fbe0226044808b920e) (ReplayFast.packedGroup 6 0x4604f80118022016e207805b951a016e450805b8aee180a008c04b0023025c008c0a10023027c008c01100b71c9c02dca7b00b72a6402dc00f00b72a5c02dca7f00b7295402dca7900b7003402dc39300b712cc02dca5b00b7023c02dc32900b708a402dc3af00b7016c03cc46500f3130426b405b81fa016e49e8602809729ec025ca990097003c025ca97009729fc025ca55009729e4025c00d00971f5c025c05b00972a1c025cb410097012c03cc37d00f3103c03cc40500f32a4403cc85b00f3169c03cca8f00f3109426d404b9522012e02d804b950e012e006804b8022012e393804b85aa012e150804b94f6012e54c804b801e012e54b804b844e012e0fa804b8966012e22e804b846e012e327804b8956012e52d804b94fe012e5a0804b9b5e012e4e3804b99c2012e3eb804b8442012e52a804b94f2012e657804b9a6a012e2d3804b80f2012e546804b9c06012e1c8804b817e012e025808b8652022e04580ad8982135a045c45d011704d4045c72701171194045c1550117117c045c93d01172a6c045c6030117171c045c94d01172cc4045c9ab116d012e54b804b8966012e11b804b9a9a012e604804b9506012e389804b87ca012e52d804b8956012e1c8804b86f6012e130804b85ce012e183804b9a8a012e426804b9682012e09a804b8676012e001804b83e6012e025808b950a022e6ba808b87aa022e4d0808b90a2022e170808b99aa022e429808b996e022e155808b92fa022e6a0808b953a022e434808b908e022e0b8808b90ae022e467808b8bbe022e26b808b889a022e236808b8fba022e282808b9356022e54d808b920a022e478808b8912022e462808b9e620eb203cc37700f32a6c56b405b96360046548801194f6004654c8011801e004654b801194fe004652a801194f2004678f8011801a004669a8011808600465b2801187260046259801194b600462d3801180f20046008805b80b6022e050808b812e022e073808b817e022e194808b986a022e43a808b831a022e04580ad9b5e02b605680b7845202de27780b794fe02de09280b7826a02de0a280b799c202de65780b785ce02de18380b79a8a02de20f80b7867602de54280b79aea02de4d080b787e202de43580b799aa02de2d280b790a602de15580b7951e02de71a80b79a8202de42780b790d202de0b880b7815602de23280b7892202de22f80b781f602de23480b7993a02de54d80b79bce02de6a680b7996e02de1bb80b79bf202de42380b792fa02de54680b79c0602de43980b790ae02de54e80b78bbe02de1d18f30815b027c056c20b015b02b427740af95be0cda056ca7f015b2a5c056cb65015b29e4056ca85015b02b4057c5a5015f190c057c3f1015f135c057c921077902b625980ad94fe02b61c980ad94f202b654780ad8c0602b602380ad8aee02b60c580ad951a02b602c80ad81fa02b637280ad81560cda045c05b01170284045c00d01172a64045c00f01172a5c045ca7f0117010c045cb650117296c045c09701170ca4045c01101170354045ca7b01170e4c045ca55011729e4045c08b015b0aec056c2c9015b023c056c7a1015b28dc54240ab884a2aa2047c09f011f082c047c24f0c05022e006808b9532022e007808b952e022e53f808b8086022e5b2808b94b6022e1c9808b8966022e3d0808b8042022e542808b9506022e0f4808b88d2022e1b184ce80b72a6402dc00f00b72a5c02dc00d00b729fc02dc04300b72d9402dca7b00b701e402dc39300b7169c02dca5b00b7295402dc22100b7089c02dc7d700b7051402dc05b011701cc045c4ef01130514044ca8501131eb4044c3f1011301ac0134073950e01ce09a8073953201ce0068073801e01ce54b8073808601ce5b28073872601ce2d3807394f201ce0398089950a02260f9808986520226313808986a2022654680898aee0226431808986ee02263018089920e022654d80898b8e022614b8089897a02261ed84a480e72a1c039c14500e72a5c039cb6500e70e4c039ca7900e71eb4039c3f100e701ac039c0ef00e70104039c62700e72a34039c57700e7218c039c65500e7241c039c25f00e7180c039c54b00e71d1c039c23d1049016e54c805b801a016e53f805b801e016e54b805b8086016e5b2805b8726016e2d3805b94f2016e02d807380e60226032808980d602262d1802680b729fc02dc01d00b7003402dc00f00b729e402dc08900b707cc02dc62700b7016c54640898f422a1200ec00d003b2a6400ec00f003b2a5c00ec043003b2d9400ec393003b1e8400ec0210619004603c8011953200460078011952e0046006801194fe0046021801196ca00461c980118b4e004652d801194aa004653c8011802200761c5801d81120076050801d812e0076194801d81160076114801d803a023e54284ee803b051400ec7ad003b007426b408b9532022e007808b952e022e53f808b94aa022e53c808b801a022e021808b96ca022e52d808b8726022e2d3808b80f2022e008808b8716022e044808b812e022e050808b8652022e04f808b8966022e105808b846e022e301808b808e022e0c5808b80b2022e07e808b89de022e100808b840e022e1e8808b87522b5a044c00d01130884044c2270113228c044c14501130fc4044ca85011309bc26b401180f2004654c8011801a)) (q (ReplayFast.packedGroup 6 0x10ac5894157950e055e0e882d4829b2a0c0a6c1eb029b029c55e413983ea08a209bc5c50ba1042e22d8a9882130424085413183322a12064c3e501930634064c2e701933354064c2ab01933504064c8470193215c064c5df01933274064ccb701933344064cb5d019334f4064c84101932154064ca9d019337dc064c01701933514064c84d019321a4064c17101930cec064c86b0193214c064cdfb019321cc064c0f701930004064c1b701932d8c064c0c9083104865598226823f1edc08fc7b10233001453e4113828a044e04f822a821f1fac542410b834e26f2084c6db067d03de6fd816a81eb29ec07ac22101eb027c07ac36b01eb22a430140ef953203be21380ef8986156a011c403004503b6148813081cf288454d40e38462038e12185ae81b3202444040d39522034e4bd8278809315d4024c04914f1034653f80d184ba033e53f80cf830e033e0c480cf81ea18ea066c7b10009031e2fa816281830ee4060c3b70183167c48440bf85b60c5a05cc44d157502de1b3875e813b027426f40ad89be191a050c4890143163c483409794f6025e0028097885e025e40687aa811f29ec047c8a11489022e4c9817281132c04257407380e629ea042cadb01e101e62428a8280e716bc039cb0d015101be255806f81f212c2032c03500cb06d4384404b84b21b42020c3a309fd00be50d84fe804325dc27f401d911e13fa008ccd50571003e64e8300801b0ebc006c4bb09ad00160078005952e0016002800d84ce0036132800d94fe0036543800d8e3a0036007800d952e0036002800d84b60036541800d84ca0036543800d953200360068011856600463248011805e00463e780118f8a004654d8011817a004626b8011876e00461d78011876a0046547801186520046042801188c2004625a801186fa0e0a002c011000b001400ec72115210016002801d86fa007600e80218042010604d804194f201065218a7a80430084020c00500830044020ca990083003c020ca9700830034020c22100831f5c020c0e90083136c020c37d008328bc020c0270083100c4db4027866e009e212824880432a64010c00500430df4010c3b700430e0c5474019899a2a42002ca91000b003c002c00d000b12ac002c35d000b0044002c353000b0034002ca99000b003c002ca97000b010c002c011000b1c84002c5d5000b12ac002c35d000b169c002c4b3000b296c002c01d000b32b4002cd35000b0cec002c221000b089c002c7d7000b012c002cce1000b0084002cdaf000b29ec002cc09000b0064002ca83000b3534002c713000b1c3c002c3e5000b0b8c002c307000b3514002c84d000b1054002c853000b016c002ca8d000b380c002c391000b02fc002c041000b0374002c329000b0984002cc9d000b32dc002ccd7000b0aac002cd41000b211c002c413000b05c4002c8cf000b0014013c35d004f169c2774005800a009e6a680279506009e6708027801a009e54c8027801e009e54b80278086009e39080278b4e009e78f80279a6a009e54280279aea009e4be802787e2009e42b8027953a009e03580278bbe009e1d3802794f2009e0a1802780ca009e2d4802680cb107c032ca8f00cb38d4032c0ab00cb0cdc032c45f00cb0e8c798405b8afe016e4aa86ba808307cc020c04100b72a1402dc3f100b701ac02dc7ad01dd006654c8019801e006654b8019801a00662558019809600663eb8019844e006611080198086006600880198e4200662ea801986ba00662d3801994b60066259801983da0066234801983d20066542801987e2006602d80198652006600c806594f201960a18065815a0cda00cc06b00330064032c5a300cb2a3c032c0ef00cb02ac032c0c100cb0f8419b405b8722016e39a8a8c80432a64010c00f00432a5c010c22700430034010c011004312ac010c35d0043169c010ca5b0043016c010ca8300430084032c7a100cb2a14032c1f300cb13bc032ca7b00cb0ca4032c39100cb0d6c546405b83d2016e3d08a8480972a64025c00f00971604025ca7900970034025c4ab00970d74025c5a7009712cc025c0110097012c02dc72700b71ca402dc2d500b72a1c02dca7b00b715d402dca4f00b7217c02dc9ab00b72a3c02dc74b12d9012e007804b8442012e113804b8b02012e53c804b801a012e255804b94b6012e008804b94f6012e2ba804b86ba012e54c804b8b4e012e007804b952e012e006804b827e012e3fb804b92aa012e546804b8722012e527804b90be012e547804b80de012e218804b81de012e27b804b8082139200ec011003b003c00eca97003b0074025c1830097103c025c22100972a34025ca7b009722841ce401d80220076007801d801a00761c9801d86a60076008801d8aae0076548801d94f60076007801d938e0076008801d844200760bf801d8fae0076113801d801a007652d801d8966007652a801d94f2007600e804b85aa012e11b804b80e6012e541804b800a0e9a00ec00d003b2a6400ec00f003b2a5c00ec9c7003b010c00ec393003b169c00eca7b003b089c00ec221003b051400ec4ab003b296c00eca55003b29e400ec011003b0074025c35b00971fdc025ca8d00970e44025c065009701ac025c0ef00970104025c647009702241944011801e004654b801194fe004652a801194f2004653d80118096) (q (ReplayFast.packedGroup 6 0x3e608f80f9950e03e613280f98eae03e607780f986ba03e650480f9895603e625880f981f205b60de816d951a05b637f805a81eb1d5c07aca9901eb04fc07ac11f01eb2a1c07ac26501eb04a407aca7b01eb04ec07ac13d01eb055c07ac57501eb03d40ef413f827604fe09f8a7a829b020c147413f952e04fe4a8813f953204fe08f813f950e04fe09e813f914a04fe1c6813f953604fe25e813f8a7604fe14f8a8e827b149c09ec523027b087454b413b94f604ee094813b823e04ee543813b953204ee541813b827604f6293813d943a04f63ab83f2827729ec09dc13b027b047c09eca87027b2a0c09ec129027b0fcc09ec757143904ee08f813b950e04ee541813b84ae04ee16a813b8e4204ee140813b83d204ee53d813b825204ee419813b897e04ee3a8813b88aa04ee546813b827604f609f813d83b604f6235813d827a053653c814d885e053613b826c827b026c09ec1ad027b026409ec13d14f904fe08f813f950e04fe541813f84ae04fe0f4813f953204fe140813f8e4204fe094813f906604fe3a8813f88aa04fe546813f827604fe25f813f81de04fe16a813f92a204fe02f813f8d8604fe53c813f828204fe04d813f835a04fe19b813f82d204fe53e813f829a04f63d48ac882772a0c09dc16d027711a409dc6c3027725440ed4129825204ee09e813b823e04ee543813b953204ee09f813b952e04ee132813b8a4e04ee077813b866e04ee09d82c186ba01ba09dc13b058329e4160c7f7058329f4160c42f000904fe4a8813f8e4204fe09f8a7a83eb18c40fac22903eb07d43c542838e3613d2047c755011d01b653c806d953201b6482806d877201b60b1806d951e01b6218806d80da0a0e16f828389a60a0e1a082838ac20a0e058828394fa0a0e194828391c60a0e3a08282857b297419442bb950a0aee57d8aea85731eec53e42b186760ac642882b185c60ac618382b19a8a0ac642682b190d20ac600582b191960ac61f282b186d20ac613082b1993a0ac665b82b199ae0ac615582b19a820ac642382b190ae0ac616282b19bf20ac670982b180020ac2159c9d511010ac60ce82b196da0ac616382b1818a30ca157c755055f0014157ca7d055f027c157c5cd11f1059e0b382af8d1a29fa12fca9904bf2a6c12fc4bd04bf12cc12fc53b04bf0a7c54740df94fe037e0c580df808e037e12f860281af2a6c06bc52501af046406bca8501af0a5c06bc45f01af037c06bc0d7055f2a44157ca99055f12f4157c43f055f0994157c2af05631c9c158c7ef05a90abe54d82af8a4a0abe54c82af897a0abe27a82af8a760abe51782af8c7a2a3a14fc4d7053f0ee414ec8a515ed04663d381198f5a046214dc5cd07a507f610481fd83fa0a6e04f8adc850b1a8c2c34281950e0a060e882d484ff109c13fc40504ff0a0413fc52704fd0a06548828188620a06547828189ae0a061dc828190be0a061b8890484ff047c543427d852201e213cc25105a5030e13280c3884a030e13c80c388ba030e21580c394fe030e0b780c381fa030e0aa80c38c76030e19b80c380ae030e02c80c3845a030e061827d8f7629f2061c23f01871f24061c0c304fb131413ec28f04fb162c142427994fe09e60c382798816062213bc37d04ef29ec13bc57504ef1aec13bc8bb02ad09ce08f82d284e311344744165898a0592046ca7b011b29fc046ca9f011b202c046c08d0d7d09b61ae84aa84d702644e942678a722a62131c0fb0639097e04f825f8eaa088212dc42b151d07de0fb8ace84b3008c19b4251852e08fa126c24d04a30334543424d95320936541824d800a093653d824d967e1d5a124ca9b04932a0c124c73904931794124c69b04931224124c4990493127c124c9a7049309cc48740af94fe02be54c80af889e02be21580af884a02be20280ae801b00344f940c7800a031e53d80c78eaa031e2d780c78892031e0638904848b090c56e401992a20062121c9050487097c483423f800a08fe3d38a84813b0ed404e423d963e2a6211dca9904770edc51f423983a208e61348564846f2bd43014235876e167a0c7c18f152d022e0458a90846729e4119ca7f04672a34119c0450b0908c6547823194f208c617783c2845f035c1a1406580ca158a0f2c727079100c60188a9a835b06b40f2404b809629fa115c8a5168100360068a9881570eac055405b80b629fa10fc6b1152d05860b08a7e84370d741ca41578402055a105c27f1531081e3338004801f0b9c007c591001d08163d38a848403047c100c263150d07b609981ed808a061a026c2c1009b01340c341eb94fe07ae35d81eb8cda18320f2c44b03cb06bc50941e383c62412056c283015b0edc05641e39136276a0e5cb6714f5071e54381c784ae2bca0e2c8590c99010654680419c06010209bca7b026f091409bc7a5026f224c09b41c1871e070620484b6837b2a5c0dec4ab037b1ef44f341b7951e06de218893282db2a0c0b6c46902d906c602381b192b629fa0d4c7a303531e7c08c41a7808e069e1be81a78d72061a0ccc10b1509063e4e6818f91321ac20c2c617153504562a78115822a15420c1ca8f030738d40d44181983606064c38c1882eb15cc2b541739bf205ce6f881739c2607120b5ca9702d710140b5ca4b066d05961d584f682bb0ee40aec44d09ad0426084828c82b3) (ReplayFast.packedGroup 6 0x2384054c8e70153217c054ca7b01531d54054ca830153080c054c73301531794054c0a902531e34094c6a702531ab4094c68302531a2c094c8f5025326fc094ca670253297c03c411d90be04762fa811d8bca03e60b181e2815b29f4056c8e3015903d615580f596420ada077c8e30599035e54380d78a4a035e12882d48137179c08e4097800a1d52036c25700db18c4036cab30035017e543805f852e017e29182d4809b2a44012c06d004b2a5c012c11f004b2a1c012c025009b29fc026c1d1009b04b4026c201009b2a64026ca7b009b0abc026c05f009b2294026c04d012f0fcc04bca83012f139c04bc1a70c05013654b804d950e013654c804d914a0136291804d953601363ab804d882e0136510804d8d8a0136546804d950601361be804d809a071a02fc06d00bf2a5c02fc11f00bf2a1c02fc02500bf29fc02fc1d100bf04b402fc20100bf055c02fc50100bf157c02fc2a700bf2a0c02fca9b00bf279402fc22300bf2a3402fca4100bf025c02fc74900bf1d5c02fc21f00bf16dc02f4097854e025e09680978402025e54c80978f7a025e114809783ea025e137809782ce0a0a036c11f00db2a1c036c02500db29fc036c12d00db0804036ca9900db149c036c15700db01b404bc833012f1ef404bc26f012f156c04bc27f14f501b6012806d94fe01b608f806d950e01b60e8806d953201b6293806d8a0201b6541806d94f601b63dd806d94fa01b611d806d951e01b6115806d8f36031a02fc89d1581009608f8025950e009653d8025804a017e148805f9506017e14b805f9536017e02f806d952e01b64a8806d914a0e6202fc11f00bf2a1c02fc02500bf0a4402fca8300bf017c036c09700db2a3c036c79b00db01b404dc0c714f901b6466806c812f025c04dc11f01372a1c04dca99013729ec04dc02501370a4404dca83013704f404dc23d01371eec53e409780be025e08f8097950e025e54c809794f6025e01280978522025e5418097827a025e09480979066025e137809789e6025e13380978772025e547806d8f36241202fc11f00bf2a1c02fc26500bf2a6402fca7b00bf009402fc29100bf2a0c02fc13d00bf04a402fc05f00db01b404bc833012f1ef404bc26f012f1c6c2ad406d823e01b6543806d84ca01b654c806d94f601b6012806d852201b6541806d827a01b61ae806d86d601b614b806d953601b6153806d8e9201b63a8806d914a01b644d806d912601b6115806d896201b622e806d8e7201b603c806d8bfe01b62f2806d91c201b624c806d8d7601b624f806d935601b60ae829280bf0d7402fc11f00bf2a1c02fc26500bf2a6402fca7b00bf009402fc29100bf2a0c02fc13d00bf2294037402594f6009608f8025950e009654c80258276009609e8025827e00961328025804a017e1ae805f80be01b6452806e80bf047c02fc13b00bf2a6402fca8700bf29ec02fc13d00bf055c02fc13f00bf009402fc06d00bf099402fc7bd00bf1c8402fc0ef00bf1c6c02fc55b00bf017c04bc8a11519017e3de805f866e017e003805f86ba017e1b5805f94f6017e0a0805f837a017e53c805f80be025e50280978aea025e4c180978366025e0f5827080db2a64036c11f00db2a1c036c26500db04f4036c35d00db0dac036c2d500db1c84036c0ef00db055c036c12900db1d44036c45500db19bc036c6c300db1aec036ca8d00db29e4036c68300db1a2c036c04900db0504036c06d012f0cdc04bc1f1012f08b404bc09b012f1eec53e406d951a01b61ae806d880601b6255806d896e01b607d806d863601b618c806d951e01b643381d2804b047c012ca99004b2a1c012ca7b004b04ec012c13d004b04fc012c265004b1c84012c157004b04a4012c06d004b1d44012c755004b1154012c449004b10bc012c95b004b2a34012ca79004b009404bc4c5012f12f404bca9b012f025c06bc02301af026406bc22d01af25bc06bc1f301af2a3c06bc32901af0d444b040979532025e08f8097950e025e53d80978276025e09e8097827e025e13280978252025e0368097885e025e53c809782ae025e39080978ea2025e22a8097951a025e0a0809781de025e19b809783e2025e04b80d78f7629f2012c11f004b2a64012ca87004b29ec012c13b004b04f4012c157004b04fc012c265004b1c84012c129004b01b4012c751004b1154012ca8d004b1d54012c95b004b10bc012c449004b03d4012c2d5004b156c012c1af004b06ec012c02501af1c6c06bc1f101af065406bc09701af1ea453e402584ce0096547802589e600963aa802584ca009606b80258046009601280f9829a08b2012c3b9004b29e4012c213004b009407cc2e901f322044b0406d81de01b608f806d950e01b6132806d953201b653d806d800a01b6419806d844201b63de806d94fa01b60f9806d813e01b63fb806d92b601b6301806d8b5e01b653c806d8afe01b62f2806d8bea01b6051806c81eb047c07aca9901eb2a1c07aca7b01eb04ec07ac13d01eb04fc07ac26501eb1c8407ac0ef01eb055c07ac12901eb1d5c07ac83301eb088407ac7bd01eb07cc07ac09f01eb03d407cca7901f3028c07cc0f902db256c0b6c60302db16bc0b6c1fd02db15fc0b6c5e500db2a34036c14100db0cdc036c0d700db008c036c32900db1314036c26700db2a3c036c79b00d9))))) (q (q (q (ReplayFast.packedGroup 6 0x29e4016c387005b241c016c245005b1224016ca83005b000c016c46b005b0ca4016ca5d005b1e9c542401382ce004e293801384ca004e0d6801380f2004e0828013889a004e0028013811e004e546801394f6004e3aa80138126004e5418013847e004e52e8013805a004e04a8013951e004e21580138e42004e09f801392b6004e21780138892004e53c8013802602a616f80a9804602a620180a981f602a605680a9863a02a64338560812b2a0c04ac005012b217c04ac0c7012b047404ac8fd012b04a404ac46d012900b6049802d835a00b6002802d94f600b601680a9951e02a642f80a983c602a60548908805b08fc016c167005b149c016c265005b06b4016c079005b0414016c005005b023c016ca8d005b29ec016c755005b10ac016c721005b04fc016c95b005b10bc016c905005b29e4016c867005b0b7c016c013005b100c131401394f2004e16f801380d2004e293801394ba004e078801384ca004e19b8013802600b652d802d871e00b61be802c8027004c53c40938a4e024e1328093835a024e03c809382ce024e0828093800a024e234809388d6024e06080938856024e19b8093812603ce09f80f38f4e2a12049c00501271d54049c42f012729e4049c7a701272a14049ca5d0127191c049c1f901270ca4049c9350127238c04940c18a4e030613280c1835a030607880c194f6030654780c1818203ce46280f381e606be21a80f881e711ac079c52701e7000c079c32901e72974079c1191509030654780c190be030648280c186ba03061b580c18e42205203cc00500f3023c03cca8d00f329ec03cc4d700f3099c03cc3b900f30ed403cc23500f303cc03cc0c100f3259403cca8f00f3078c03cc07903b506b600281ad811e06b654681ad84ca06b629381ad953606b612881ad832a06b626b81ad84ce06b61dc81ad951e06b63a181ad83b606b654d81ad89ae06b61da81ad801a06b608c80bc832b12f411f41678a4e059e27a8167810a059e54d8167897a08fa078c0f102cf2a6c0b3ca2f02cf149c0b3c98102cf2a3c0b3c3b702cf13c40b3c4bd047d05363b5814d8ec20536398827080932a34024c31b0093011c024c04914fd03ce1dc80f3875e03ce53781e281e328bc04240b9926a095204ac72d0fe502162938085829a021653d808584ca0216002808589b602162278085877202161d78085846a02162d38085818202164b28085951e02160f1808586ba0216115808589620216001808594fe0216194807988d602a2035c5bf00d7268c3604043808601ae293806b84ca01ae066806b84f201ae54d806b94f601ae060806b91ce01ae470806b876e01ae547806b846a01ae1dc806b859e01ae393806b84e601ae150806b800a01ae321806b94be01ae0358079852201e608c8a8480d701e4035c20303c5010e29380438086136a030c89d00c301841384043819a010e293804384ca010e1678043808601ae393806b945e01ae0358085951a02164318085902a02161be8085929e12aa03ac119150901ae03a806b94fe01ae207806b945e01ae066806b847201ae132806b808601ae293806b84f201ae54d806b859e01ae393806b84e601ae150806b94f601ae002806b812a01ae148806b950601ae256806b89ae01ae3dc806b889a01ae13a806b817201ae14c806b932e01ae4cc806b845601ae470806b91ce01ae0a0806b942e01ae4a3806b84e201ae032806b837e01ae0358084812b04645424075847e01d6293807589b601d6293807584ca01d61398075852201d65418075800a01d653d8075808601d6066807584f201d654d8075859e01d639380758eaa01d65178075812a01d6546807582ce01d6226807580ea03c63dc80f1853203c655380f1827e03c64708adc812b1cdc04ac955102901d606680758a4e01d61328075859e01d6517807584e601d6002807594f601d602180758e4e01d613a807586d601d640a80758cde01d642f807594f201d6547807580d201d63dd80f08087010c03ac1191509010e2938043808601d651784da8087149c021c26500870014021c04300eb0d7403ac0cd00eb01d404ac2cf012b1c9c04ac735012b2a3404ac38f012b0e4404ac167012b131404ac329012b1eec04ac0f3012b02540cac42f14f1059e29384f280eb099403ac52700eb09cc03ac27509e5010e021807584ca01d6293807584e601d626b807584ea01d608c8a8480870334021ca7f008708e4021c2650087149c021c27900870b3c021c727008701d4021ca8d0087010c0b3ca9b02cf00140b3c75502cf2c540b3c7bb02cf03cc0b3c0f102cf01ac0b3cab102cf13440b3c5dd02cf07240a94075823201d6542807582ce01d62628075871e01d61c88075865201d600280758f7601d20b6c0dd02db2db40b6c7bb1869059e29384d6829b0ed42d54141854205064e6814184fa081209fc265027f010c09fc721027f001409fca7b027f0d7409fc8a5027f228409fc22b027f0dac09fc4ab027f12c409fc06f027f2a3409fca43027f146409fc409027f29e409fc049027f027409fc02d027f0e0c547402d94f200b652e802d889e00b6212802d80d200b616f802d866e00b640a802d863e00b604880138652004e4718013802600b209ec1ef152d03e642f80f88277218409dc5a102771c7c1a44129950604a63418b2a8153) (ReplayFast.packedGroup 6 0x904014c033005312cc014c1db005312c4014c16b005305f4014ca8d005301fc014c05d005320ec014403380c600ce5b2803380662a3202ac05500d307a4034c119150901562d38055800a015653d80558eaa01562d780558bee015653f805589b6015626b8055820a015631d805584aa01565b2805581be01563d3836080072a0c001c005000729ec001c755000716bc001c6030007045c001c1b1000700fc001c013000729fc001c0f100070994001c52700072d94001c5a70007136c001c4d700070414001c0d100070744001c06900072a6c001c00300ab218c02ac15300ab034c02ac06300ab16f402ac08b00ab15f402ac44300ab0d3c02ac66300ab1fe402ac16b00ab166c12d40038a4e000e1328003800a000e53d80038eaa000e021800381e2000e009800394fe000e01f80038c06000e0d880038b4e000e26d800389ae000e541800396ca000e082800381a2000e15a800383a2000e03480039536000e2d78003822e000e54680038006015653c80558ade015633a8055812a015621b805580f2015631d80558316015602a8093874a083a02aca7f00ab2d9402aca8300ab001402ac67500ab10dc02ac07900ab18ec02ac18b00ab2a3402ac46900ab123c02ac09300ab0cdc02ac35100ab015404ec253013b026c04ec5e7013b090c04ec961013b219c04ec0bf151d025653f809596ca025654180958e2e02562598095872202562348095812602564c980958c86025654780958856025631d8095866e02560c5809580aa025608c836081272a0c049c46901270014049c675012729fc049cb65012701e4049c63b01270cdc049c18b01270154049c11906c101e60038079885601e60528079951e01e642f80798c8601e622187f88007149c001c26500070014001ca7b00071d54001c0f10007004c001ca7f000700fc001c603000706c4001c5a70007136c001c4d700072a0c001cb6500070414001c06900072a6c001c09d000701e4001ca5b000712cc001c4690007049c001c18b000718ec001c42b00072a3c001c92b0007038c001c0f900070814001c003057901e604e80798a4e01e61328079800a01e653d80798eaa01e6021807981e201e6009807994fe01e601f80798c0601e60d880798b4e01e626d807989ae01e6541807996ca01e6082807981a201e615a807980d201e654d807980f2024e235809388d2024e2478093824e024e1c380938316024e48380938c76024e07180938856024e1028093951e024e52e809394de03e203cc09d00f3001403cc75500f3099403cc52700f312dc03cc38f00f3046403cca8300f32a1403cc1e9057501a625e806982322a1201fc013007f29fc01fc005007f29ec01fc755007f099401fc527007f1c9c01fc02d007f2a3c01fc44f007f08ac01fc425007f180c01fc1b1007f00fc034ca8300d3033c034c16100d3103c1cd403f8a4e00fe393803f802600fe53f803f94f600fe115803f84ca00fe066803f81ae00fe54d803f81e200fe01f806988ba01a62df806993ca01a62598069962201a60888906807f149c01fc013007f29fc01fca7b007f08ac01fc005007f112401fc727007f00b401fca8f007f099c01fc44d007f1d5401fc603007f06c401fc5af007f113c01fc42b007f109401fc265007f033401fc0d7007f2a6c01fc2d5007f0a8401fc0f1007f127c01fc6c1007f122401fc9ab007f26a401fc1e3007f00fc034c21900d30854034c7a700d3209c034ca8500d30534034cad115a900fe0a2803f819a00fe06b803f953600fe53f803f800a00fe3aa803f8c0600fe0d3803f8fe200fe4c5803f93261142016c02d007f2a0c01fc85f007f099401fc0cd007f035c01fca9b007f004c01fca7f007f001401fca7b007f1d5401fc527007f021401fc22b007f180c01fc5a7007f06c401fc4d7007f041401fc0cf007f058401fc37d007f103c1b9402d90be00b6009802d94fe00b653d802d8a4e00b611580c680270014009c013005b1e9c54240138a4e004e1328013835a004e03c8013800a004e0478013951a004e009802d83b600b657a802d805a00fe483803f90ce00fe0b3803f89c600fe495803f94f600fe217803f94f200fe547803f80d200fe16f803f868a00fe058803f81e200fe390803f8e2a00fe4cc803f886e00fe215803f803200fe4a8803f83f600fe3aa803f846e00fe2bd803f8ada00fe2d7803f832a00fe082803f889a00fe14c803f807e024e50b8093893e024e4e580938346024e0fb80938ac6024e23d8093869e024e2688093866e024e2ae8093804602b201fc667007f279401fca83007f1f8c0f4402d800a00b6293802d84ca00b6047802d951a00b6009802d83b600b60b3802d8e4200b6333802d92a200b6078802d835a00b657a802d885e00b653c802d813a00b603c802d820a00b63d3802d950a00b652e802d805a00fe244803f939a00fe38a803f94be285a016ca7b005b1d54016c5af005b000c016c449005b179c016c329005b2a0c016c03f005b0704016c63b005b05a436140138a4e004e1328013800a004e0478013951a004e53d8013802600b61c8802d813a00b61b5802d94f200b6217802d8456077a009c45d0027149c009c1ad00270014009ca7b00271d54009c013005b2bd4016c48f005b2544016c48d005b285c016c95b005b10bc016c9cd005b)) (q (ReplayFast.packedGroup 6 0x3e25e800f80e2003e002800f84ba003e541800f8eaa003e1e2800f939a0912006c005001b1d54006ca7f001b000c006c2ad001b180c006c5a7001b069c006c187001b0644006c399001b2a0c006c151001b18ec006c763001b0394006ca8d001b079c26d40038026000e53f800394f6000e29380038456000e01f80038026000e53f800381e2000e001800d96222a22001c02d0007010c001c2b5000708fc001c0050007000c006ca7b001b1d54006c5af001b0994006c527001b003c006c4bd001b099c006c4d7001b2a3c006c3b5001b0474006c25f001b003400ec1190179003e53d800f8026003e132800f8006003e007801d81be0076002801d8eaa00762d7801d9536007608e801d951e007653f801d805a00760e8801d847e007601f801d81e20076293801d94ba0076042801d84ce0076215801d884a0076226801d803a00a60a98029951a00a60198029824e00a60118028806700fc019ca9b0067004c019ca7f006700b4019c0f10067010c019c0050067149c019c2650067000c019c23f00670744019ca7b0067003c019c0df00672974019c7550067180c019c5af00670474019ca8f00670214019c42b00671094019c26700671134019c01d00670514019c1cf00670ad4019c1b10067040c019c10100671194019ca7b00670014019c7550067180c019ca79006715bc019ca9b0067054c019ca8d006716bc019c11d00672a3c019c26700670a24019c4490067045c019c023006700cc028c24500a31984028c35100a31fe4028c32900a31e9c028c59700a31aac028c6df09a100ce1ac803394f200ce54d803382a600ce5468033889a00ce433803390b200ce019805180a2015633980558ff2015619e80558b2e015617b805589a2015618e8055829221da028c48900a323fc028c809056500ce2b18033814a00ce3648033953e00ce2df80338fbe09c200ec145003b29ec00ec755003b180c00ec5af003b2a6c00ec11d003b2a3c00ec289003b045c00ec2a3003b0a9400ec34f003b0cdc00ec01d00672a34019c023006700a4019ca79006715bc019c0a500671fe4019c6c900671984019c5bf00672164019c2bf0d8100a63dd80ac803b20ec00eca790265003e001800f94f6003e002800f8eaa003e021800f8c06003e2d7800f9536003e08e800f9c6a003e547800f91e2003e1fb800f803a003e604800f8e26003e1f2800f8052003e11f800f818a003e06e800f84c2003e0078033802600ce53f8033805a00ce0e8803399c200ce1838033917e00ce77e80339a9a00ce0d88033807e00ce657803381e200ce75d8033820600ce0808033819a00ce6d7803384ca00ce29380339e6200ce0b78033810a00ce2158033884a00ce0a78033892200ce0aa8033993a00ce65b803399ae00ce07a80339a8e00ce4268033882a00ce4298033806601461518051869e01463988051887201460578051866e014666880518966014607f805196ba01460318051936601466f380519a86014670180519aee01464658051908e0146434805191a2014642b805182e201462ef805182da014607b80519bea014641e80519c560146707805187b201460ec80519c4e014669f805190f6014642080519116014642a80519d7e014654e8051865601461178051911a02da019c003006729ec019c029006708fc019c013006729fc019c02d00670014019c7550067010c019c603006716bc019ca9b00670474019ca8f0067149c019c265006703c4019c03f006706c4019c2b500670214019c42b00671094019c155006705bc019c051006700cc02ac7d500ab26cc02ac64f00ab11740f2403382a600ce546803394fe00ce547803394ba00ce02a8033815e00ce19b8033896600ce01980578046015e194805783e6015e3e4822c80ab015c02ac05900ab0a3402ac0d50459014654d80518026014653f8051805a014607880518006014653d80518052014611f8051800a01463aa80518c0601462d78051823a014654780518a4e0146132805183620146042805188560146212805182aa01461338051889a01463b580518ec201460a68051832601464ea805180c201460f2805194b6030a016c005005b29ec016c755005b180c016c1b1005b0994016c013005b00fc016c0f1005b29fc016c0cd005b035c016ca9b005b2d94016c189005b061c016c051005b149c016c029005b08fc016c2d5005b00b402aca8f00ab0a8402ac5af00ab000c02ac5f500ab112402ac08500ab099c02ac42b00ab109402ac44d00ab0cdc02ac0fd00ab12cc02ac29900ab279402ac8e100ab122402ac48700ab05040304029800600a6002802994f600a63aa80298c0600a60d88029807e00a6009802994fe00a60788029819a00a613280298a4e00a6014805585aa0156123805596ca0622014c0030053010c014c00500531124014ca7b00531d54014c5af005317d4014c055005300fc014c013005303c4014c2650053149c014c2b500510156293805580aa017626d805d889e01761dc805d95ee2a3a02ac42b00ab2a3c02ac16315ed00a6002802994f600a63aa80298b5e00a63bc80298f0600a62fb8029889200a63018029836200a653f802980aa00a61a88029876a00a62d5802989ae00a62268029820a00a631d80298052017612a805d88c6017654d805d8912127a014c0050053) (q (ReplayFast.packedGroup 6 0x865418021844629ea005cd77001700fc005c00b00430c0c232400b9532002e548800b8006002e019800b9536002e54b800b800a002e00c800b9506002e4f2800b8b6e002e11f800b94e2002e01f800b8356002e062800b9a9a002e006800b8012002e670800b9e62002e77e800b9e3a002e0058020803f2a5c00fc033003f2a6c00fc005003f273400fc89d043d004e53d8013952e004e4b28a9880172a64005c003001729ec005c00b0027004c657400b802e002e45f800b90a2002e171800b99aa002e155800b9a8e002e426800b90d2002e005801f9196007e43a801f8066007e54d801f94f6007e604801f819a007e389801f9b5e007e06e801f82e2007e130801f993a007e65b801f99a2007e5ae801f9a86007e423801f90ae007e2ef801f9bea007e707801f9d76007e00f802d91e200b60b9802d986a00b654e802d96da00b642a802d907a00b6420802d87b234fa00fc005003f29ec00fc755003f2a5c00fc033003f2a6c00fc8a5003f063c00fc47515b9006600c801f800a1d5a00cc03f0033097400cc00d0033002400cc019003f007400fc1191509006601f801984ba00660068019801200660198019953600665488019953200660018019952e006657a80198b4e006653d8019843e006632280198032007e15a801f8232007e542801f803e00b6007802d82de00b61d281e8803f2a1400fca99003f130c26b4019807e006612e8019801a00660048019805a006608c8a84801b2a64006ca91001b000c006ca97001b00fc006c005001b0744006c00d0033006400fcaf5003f1b1400fc93b025900660198019953200660018019950600660738a7a801b2a64006ca91001b000c006ca97001b00cc006ca9b001b0014006c9cd001b003400cca830033093400cc23d00332a3c00ccaf5003311244b0400d952200360068019951a006601f801984ba0066002801994f600663aa801983a2006654c80198006006654b80198232006637d8019950a0066016801995ea00664b28019855a006600c801f8086007e213801f8986134a006ca7b001b00fc006c1d1001b00cc006ca9b001b2a44006ca99001b000c006ca97001b22ac006c1cb001b2624006c12d001b079c006c00d003f109c00f4043807e010e12e804383a2010e01980439536010e54c80438246003a01fc03f00870334543403f952200fe53f803f8e4200fe54c803f800600fe54b803f94f600fe53f803f914a00fe2d3803f8086006654c80198006006654b801992a20066002801994f600664528019916a00660198019953600660478019885e0066546801994f2006601f801880272a64009c00300272a5c009c8a50027169c009403380a200ce5488033953200ce01980558006015654b80558a46015653d805592ca135a028ca9900a312f411f4033819a2a1a014c11f150d004e54c80138052004e54b80138066004e0098a9080872a64021c033008700a4021ca970087004c5484039810200e2019c11f150d00a60148033819a2a1a014ca910053135c014c72100532bd4014ca9900530334014ca7b0053136c014c105005300cc014c02900872a6c021c4bd008704645424029953200a60018029827a00a6541802980ea00a654c8029801e00a614880298052010e0bf82d480670014019ca990067136c019caf500670414019c033008712f4021ca9b0087003c10b403382322a1200ec29104e5003e001800f952e003e00e800f92a2003e45a800f93ca003e541800f801e095a00cca8f0033000c00cc8b50033169c00cc009003306dc00cc867003328f41ab400f801e006600c8033803a00ce3908029805200ce0018033952e00ce002803392a200ce2d380338e2a00ce2498033945e00ce4318033951a00ce3388033885e29e2014c00300532a5c014c005005324c4014c98b00532544014c8b500532984014c45d0053197c014c6c300530e241b640198006006654b8019803a00664a88019916a00664f280199506006622e80198b4e00660148019801200660e880198e42006600c8033840e00ce26980338066010e148804380a2010e52f8043920e010e495804392d6010a028ca8300a30a44028c00900a30744028c00300a32a5c028c01900a3081c028c95100a311e4028c3a100872a3c021ca8d0087070c021c40d008709ec3f1403f87ea11e2019c205000900a60018029952e00a64a88029916a00a64f28029950600a62d3802989b600a65178029805200ce007802d852200b606682d480532794014ca8300530014014c727005305e4014c7150053297c014c2050053025c014ca5d00531514014c1cb005316bc014c0b3005324ac014c42f00532a34014ca8f005303bc53c401d8006007654b801d8b4e0076002801d94fe0076006801d83a20076004801d8eaa007611f801d803a00a65418029889200a610f8029873200a64e68029938a00a626b8029897a00a61228029891201c200ec01d005300143ab401d94fe0076006801d83a20076004801d95a60076002801d8eaa0076001801d952e0076156801d8e4e00762d3801d895200762da801d89b2007631d801d89b6007621583ec801f0464542400d94fe0036001800d952e00362d3800d800a0036006800f84ba003e584800f9506003e11f800f849a003e224800f843e003e4e2800f939a003e26b800f8912) (ReplayFast.packedGroup 6 0xa34001c05300071404001c0670007000c01bca9b006f00dc074c07f01d329ec074c35d01d3047c074ca8701d3023c074c22b01d31c5c074c0e9020d006e08f801b950e006e00d810f813e043e03a80288007047c001ca870007000c087ca8f0a75042e1dc8654820f051c083c1dd020f052c0f04103823e040e08c8103950a040e08181079536041e54381078006041e547853a820b1094082c4c309e1040e54b8103811e29ea079c72701e70184384408f914a01fa016ca7f005b19a4016c599005b15d4016402980c200a2042c9e1010b264c33b401984ae0062012ca91004b0094042c1191509000e0018085823e2a1a001ca910007000c042c0d314f5000e0018085953602160798a9080070144001ca970007095c001c08f0007000c042c0850207118c081c1db02070464081ca7b02072a34081ca85020703e4081c06d0a99040608f810185220b52047ca99011f148c047ca91011f03cc54d400384ae000e0a28003810a000e1048003841a000e047800383fe000e08c8003950a000e148800383d2000e08980038052000e0018101953204060648101906604062d68101952e040625e8101953604061828a7a81f3015c07cc75501f301b453c40d581aa2a42079c20901e70834079c08f01e707fc079c85f13b503c62938a96803f218c00f40ef9a6a1d5a073c269055d003e023800f801e039e48f8ad4807300e435f40e58232066205dc8730177233c05dcac71bf102ce05d8a7a812f1ffc512408d92a22a42016c02d0d7d022615086c0809b1ae4026c2af0c0500e654c802d805a00e64a58a90805b0df4016c6af005b1ab4016c6a5005b1aa4016c2eb005b039c016c039005b29ec016ca97005b1484016c11f005b0184016c119005b2a1c016ca85005b0994016c04d005b082c016c53b005b042c016c089005b28bc016ca8f005b0ee4016c35d005b1c24016c59b005b0394016c605005b180c016c1cd005b1a24016c483005b032c016c5e9005b00b4046c13b011b023404bc629012f0c9404bc8df116100e601c809794f6025e04b80b3823e2a1a04bc0e7012f2a5c04bc6ad012f0df404bc265012f149c04bc097016712ac059c35d0c0500e6030803880fb0ca403ec099137500e60738039952e00e608f8039950e00e6293803984ca00e617580398d5200e635280398d5a00e61be8039823200e60288039895600e652d80398b7e00e61ae8039950a00e608f8039950e00e6293803984ca00e601c807d8e1201f6517807d89ea01f626d807d898a01f603e80b3865202ce0f980b394f602ce059860280730d7401cca87007306e401cc2f5007320bc01cc33900730c9401cc03901df2a0c077c6c101df1dc43024039950a00e60f48039852200e600d8039851a00e6564803881cf254454840e5950a039654180e583d2039655080e5905e039638480e5945e082a071c20113a501ce3aa807281132a5c044c0890955037e176837e81af113454c40d58a4e035654b80d380e20a72068c72101a31944068c20114fd033639080cd94fe033606680d1960e0802066c0cd01a32a64068c72101a329fc068c11f01a31c9c068c52301a32a6c068c3c501a30b5c068c0d101a70a44069c1191509010654680419e62010654c8041951e010671a80418dca0102068ca9901a32a0c068cb3f14f5033639080cd94fe033608f80cd8e4e033610080cd85ae033606680d19506034614880d182322a12066c721019b29fc066c201019b0334068c2af14f5033654c80cd819a034629180d19536034606880d38406034e10880d3955a034e4d8809481a32a64068c0cd01a3149c068ca9701a3148c068ca9b019f29ec067c8a5019f01fc56e40cd8e42033653f80cd960e0802002c29b0009000e00182b8819704dc00240c9930e0012063c10f00090026002800980120322062c1810009030e0048b6c818300240c640bf8b9e001205ecadb000902de06580048167255c00240b18fee0012057c7f7000902b600188308153000c4bf409d8c26001204bc73b000902562b0800481271374002408f89460012042c5a9000901fe23a800480f32324002407591820012038c8cd000901a62d1800480c32c3c002405d8b8a001202bc5cd0009015631a800480a31eec00240438006041a01fc611000900ce3168004805b18ac00240298006182a010c04d00430464542401f8ac2001200cc11f150d004e16f80138856004e0a184c8801f093c007c047001f058453c400d833e00360bb8918801706a4005ca85009900260018c32800b29f4001c02900072a44001c00d00070024001c0190007002c001c03300072a6c001ca8300071f54001c00500071cbc001c03300072a6c001ca990007000c007ca97001f2a0c007c9e5001f29ec007c021001f007c007c8a50491002e54c800b9522002e001800b801a002e004800b8066002e54d800b8016003e009800f805a003e26d800f89ae003e082800e805b2a44016ca99005b000c016ca97005b229453d40219532008600180218066008654d80219506008653d8021807e00861cc822a802729ec009ca970027259454c400b9532002e11f800b8042002e701800b951a002e016800b8016004e26180139522004e0018013801a004e00480138026135a016c03f0269008601980219536008654c80219522008600180218032)))) (q (q (ReplayFast.packedGroup 6 0x2a6401ec6e5007b219c01ec03d007f047c01fca87007f099401fc527007f0b7c01fc0a3007f011401fc423007f0c7401fc18b007f0ca401fc059007f03fc01ac0ab066d009e08f8027950e009e132802780a2009e0038027828a009e1148027804e00d60668014804f04645424015953200560388015951e005608f8015950e005629380158772005626d801588560056212801580f200560f8807a800f2a64003c051000f047c003ca87000f149c003c015000f02bc003c0b9000f041c003ca79000f009c003c3b9000f01c4003c4db000f2a3c003c425000f0334003c007006b01ac53f4007820e001e53c8007817a001e08f8007950e001e13280078452001e0038035824a00d2013c027007f229453d40279532009e02880278172009e083802794f2009e03480279522009e03280278052009e00a8027817a009e08f8027950e009e13280278452009e057802792f6009e00380278a4e009e4858027920a009e57b802792ba009e4778027951e009e01f80278152009e0138085810a034606880d98986036636480d980f603662b480d9824a29fa05ec899017b01e405ec9c901b102e605780b9802a02e603280b983d202e654180b993ca02e605c80bd913202f64e48a16817302bc05cc065017307a405cc0cf150502be08c8a8480f7019403dc07f00f700d403dc1e900f72b74541403580ca00d603f8035823e00d6543803584ca00d6083803594f200d6035803595ba00d653f803581da2a0a011ca8d004707c4011c1f300470ca4011c38f0047008c03d4013820e004e009803580fa00d60f88258804f035c08740159522005654c801580ca005608f8015950e00562938015802a009e06b802782ba009e35e8027942a009e42f8027951e043a00aca91002b2a6400ac051002b008400ac065002b047c00aca87002b099400ac527002b009c00ac029002b262400ac1c5002b2a3400ac0af002b01fc00acaf7002b242c00ac905002b2a3c00ac8ef002b039c00ac0b9002b2a0c00ac9e5002b2a8c00ac0d1002b29ec00ac3d7002b16bc00ac0cf002b06c400ac085002b005401ac24b006b0d4401ac4c5006b044401ac6d9006b00d405ec999017b269405ec0bd0e1104462f7811190ca04463ef81118ee2044605e8111953e04463618111825e044620781118aa20446211807c81a30344088c9ab0db9039e08c8a8481732a4405ccaf701732a3c05cc90b017300a405cca990173014405cc11f01732a1c05cc2650173149c05cc6310173040405cc291017307a405cc06d01731c9c05cca790173021405cc4c30173131405cca7b017316bc05cc02d01730a5405cc4650173057c05cc351017311a405c40af914a29ea03dc0af066d009e53d8027914a009e54c802780e2009e547802780ca009e08f8027950e009e29380278772009e26d80278856009e21280279522009e03d802780f2009e03a802784ca009e53d80278c06009e2d7802795ba009e04d80279506009e07380278d92009e2b180278232009e1a78027950a009e0138111852204460f4892c81cf1c9c073c721001f003c53f40cd914a29ea057ca8d015f1024057c2dd015f0704057c0910641019654d806580ca02be1dc80af953202be29080e480cb2a6c00ac11f002b2a1c00aca91002b046400aca85002b14ec00aca8f002b03a457b400d823e0036543800d801a00562938a98801b047c006ca87001b0444006ca91001b0054006c051001b0034032ca7900cb2a64032c10700cb0334032c38300cb2a3c032c08500cb09bc032c1191509003608f800d950e0036088800d9522003600a800d801a01961dc806589b601962798065945e019606b8065819a019640a806591fe019614c806582322a12006c11f001b2a1c006c0af001b0084006c069001b0444006c2a1001b2a44006c015001b044c006ca9b001b2a64006c0cd001b0e0c006ca8f001b0214006c0d7001b29ec006c8a5001b039c006c08f001b2414006c0ad001b00a4006ca85001b0a44006c807001b1b74006c9a5001b0194006ca17001b003408ec9c90309044e08f8113950e044e13281138a3a044e08c8a8482232a64088c11f02232a1c088c2650223149c139410f810a2a62057ca91015f29fc057c11f015f2a1c057ca99015f149c057c265015f03cc057c2d3015f0144057c0af021f041c087c06b14f103ce13380f381922a3a057c26f015f0464542406b94f601ae45280ae802b29ec00aca99002b2a4400ac0d3002b2a3c00ac085002b0054035c1191509005606b80159532005608f80159522005654380158042005613280158a4e00561698015854200561678015892a00565018015802a01ae28e806b84e201ae36e806b953601ae03580f3836a03ce01a80f2820f047c083ca87020f0994083c1211065040e28f810395a6040e1688a8681d3229453d40c98e422742045cb570081021608f8085950e0216293826680cf01c457b40539522014e33080538926014e49f85c8806f2a4401bc08b006f17240a9400380a2000a012c1ff004b0834012c07513e1006e0428a9a80072a64001c003003704645424019814600660a980198762006626f8a8c80070064001c0250007040c001c11f00072a1c001c06d0007149c001c01d0007006c001c631000707a4001c29100070464001c1ff00070824001c0c90007) (q (ReplayFast.packedGroup 6 0xa61258550802f008400bc015002f007400bcd35002f0cec00bc01700533514014c06500532134014c04f005302ec014ccaf00530b8c014ccd500530aac014cd410053211c014c04500530804014c2af0053306c014c029007b015c01eca99007b327401eccb7007b334401ecb5d007b34f401ec841007b215401eca9d007b00f4020c0d5008100f60ae803c800f001c45a4099800e16d204bc0070951024e2338a9681230e4454b408d8e220052044c409152d021e2078a96810b1c2c00a408381e20052040c025014101ee0648a90800b001453d4073804201ce20a885280cb0084032c86b10a501661f280c080af21d4060400d80420032027c021016901260108766808b008437140439522010e4aa804390c6225a009c025002500fe53d803f8bca01ca01ec11f007b005401ec727007b194401ec05f0111006e548801b803600f633b803d8b9200f64fd86c8803b3c7400ec0071e3d002e021800b808a002e005801d803a00f608c8a84803b005400eca99003b29fc00ec03f003b007401eca9b007b00f45414045914a29ea021ca7f040100fe08f803f8206005201ec0071221002e08c800a804f0d4456e400b802a002e548800b800e002e53d800b8016009e51080279536009e0698027951e009e542853a80170054005ca9100170144005c385001729ec005c8a500172a64005c00700172a0c005c11900170184005ca8500170404005c7270017002c013c3df004f018c013c10b004f009c54d400b802a002e53f800b9506002e548800b870a002e54c800b950a002e080800b83ae002e393800b8522002e0f4800b94f6002e069800b951e002e452800b801600f6003803d807e00f6099803d82f600f60be803d82de00f653c803d874a00f6053803d84a600f602b803d88ba00f6027803d916600f6021803d928e00f649f803d821a00f61e8803d872e00f601e804588ca011607d80458636011610d80458102089a01ec015007b2a1401ec291007b07a401ec0db007b041401ecacb007b0eec01ec3b1007b020c01e403f94fe00fe5428944807b005401eca85007b12f401ec297007b148c01eca7f007b07a401ec6b3007b2a8401ec0c7007b051401ec82f007b00a401ec709007b0ee4013403580aa2572013c4bd07dd008e60d80239832008e06280238066008e1aa809c8043047c6d74015823e2a1a005ca7f0017002c00ac157002b29fc00ac201002b0054010c1191509005653d8015914a005653f801583a200560038015852e005600c8015953600565418015802a04b200fc095003f224400fc899003f01d44ed401984ba040200aca7b002b0e6400ac1a7002b02fc30140138b1e007a007c973153100362098170800f0194003c00d000f001c007ca0b001f01fc007ca99001f047c007ca87001f0994007c527001f004c007ca79001f29ec007c08d001f0a1c007c057001f29fc007c603001f011c007c019001f0ee4007c071001f01e4007c4db001f2a3c007cadd001f026c007c425001f10ac007ca83001f2a44007c00f002b18ec00ac2b5002b136400ac253002b046400ac20f002b0054542401994f60066009801994f2006600380199416006602b80198c0600662bb8019951a0066032801980420066046801994fe0066023801980fe00661438019940e0066034801986fa006654c8019823e0066543801984ca00662938019921600664828019805200660568019852a00664338019950a00661a88019817a00664408019900200662a38019951e006613380198dca00665488019812e006606b8019898600662628019934e00664d680199362006604380198046006636e80198e12006604e810880270194009c0070027282c009c07f0027281c009c37d00272a64009c11f00272a1c009c2650027149c009c01300332a3c00cc019004f027c013cab3004f16bc013ca7b004f0234013c603004f037c013c117004f29fc013c047004f062c013c495004f2a44013c94f004f2a34013c027006b0e3c01ac099006b02ac01ac63b006b2a0c01acadd006b179401ac079006b220401ac095006b152401ac865006b08c401ac2850465009e00380279532009e0328027823e009e54380278032009e04680279566009e132802794fe009e04f80279416009e3018027808e009e5488027929e009e0d38027892a009e393802786fa009e0c580278026009e547802781be009e53d80278a4e009e25b80278092009e1c3802781fa009e04880278ba6009e04c8027869e00d200cc11f00332a1c00cc26500330064013ca7f004f04cc0494019811a001a009c0710027001c009ca0b00272bdc5484007800e004e009801994f2006602b8a7a80272a64009c0650027047c009ca8700270994009c0070027027c009ca9100270144009c22700270464009ca85002707a4009ca8300270884009c1450027009c009c98900272a34009c5270027038c009ca7f00270324009c72100272a3c009c6c30027099c009c68b00271a0c009c4c300271314009c5c900270064009402780aa001e0288007823e001e543800784ca001e0038027828a009e11480278442009e013803d8dfa00f6032803d94f600f6452803d952200f6069803d951e00f6482803d931200f60a2803d851600f601e803f94f200fe490803f8dea1b2201eca8d007b29fc01ec40f007b) (ReplayFast.packedGroup 6 0x2607780098002002600f800995220026431800990be00266578009802e002653d80099812002600480118036004654d801180fe004601480119a9e0046541800d803a0036010800d804e0036100800d8676003649c800d95020036318800d85c60036670800d824a0036008800d99aa00366a2800d855600366a0800d909e0036039800d993a003665b800d99a200365ae800d9a7a0036424800d801a00ae05d802b908200ae08c802b809200ae6bb808a80532794003402780ae009e02c8027816e038200dc0150037000400dca910037217c00dca8f0a75002600a80098402002653d8009855e002600080099522002642f8009951e002600b80098c060026023800980360026004853a8037005400dc12d0f11002600a8009802e002653d80099536002603f800993f6002600f8009952200260008009936200264d38009935a00264a38009927e0026028800984020026157800990be0026547800990c6002654680098dca0026011800990ca00266708009803600261f980098012009e0138a828037014400dc145003704cc00dc24b0037018400d4009802a002600e80099536002602880098402002653d8009855e00263018009808e00265488009928e0026604800987e6002609c800989b2002654180098d3a00264d980099aee00267988009801200ba00dca790037045400dc5510037029400dc7090037072400dc33900370c9400dc03100350026010800995360026478800981de0026548800990c6002665780099d76002654180099a9a00260d5800994f600263898008803f005400fc06b003f29e400fca7b003f005c00fc051003f01b400fca83003f080400fc01f00530134014c00700532794014ca9b005312f4014ca9101e5007e00a801f9522007e4a88aac802f229453d40018002005e4528a7a800329ec000c0150003000400bc02b002f27ec00bc035002f00f400bca91002f253c00bc947002f24fc00bc953002f034c00bc2af002f241400bc243002f2a3c00bc079002f14ec00bca9b002f025400bcadd002f005400bca91002f034c00bca8f002f14ec00bca9b002f0abc00bc051002f2a0c00bcd4f002f24e400bc631002f2a0400bc06d002f051400bc125002f046400bcce1002f29e400bcd77002f01a400bc029002f007c00bc563002f005c0294001803a000600a8001806a00060158001807a00065488001929e00067018001951a00064a38001927e00064a98001995e000653d80018016000606980018a46000659f8001920a00061218001920e00065478001953600067988001950600066a7800180f200064738001805e000649c8001852200060598001818a0006171800180ae0006008800199aa000664e8001917e000665b800181ea000666880019a8e0006426800180e6000602880019a6a0006372800183d200066a08001908e0006006800181760006604800181ba0006061800196d2000669e800190820006000804199c201060e88041825a010608c80418262012a000c02100030124000c0f700030004020cd35008323c4020cebb0083235c020c19d00832a74020c3030083060c020c465045100f600a803d95221042019c03314f500a653c802980ee00a6299802880570054015c905005701c4015ca8f0057001c015c53b005700ac54d4035802a00d601a803d807a010653d804180d60106019804194f20106028804180da010607180419506010604f8041844a091201ec951152100d64528a7a8067229404c402b947a176a011c0150047008c015c20100570104015ca8d005700f4015ca9b00573324015ccc700571b84015c6d500571204015c05100571b7c015ca91005701ec015c89700571c84015ca8f00572194015c6e5005729c4015c2a9005719ac015c2d900572724015c7150057010c015c02b006701b4019c9d300672a0c019c09f019d00ae53c802b80d200ae01580338ff200ce2b48033822a00ce46a80348057056c015c8ef005701fc015c90b00570154015c03300571544015c0070057278c015c02b0695010e4528a7a807b047c01ec201007b017c01ec03d00871c9c021c9d1151d010666380419992010636a8041808601060208a9a80470804011ccc90047331c011c6df00471b3c011c6d500470684011ca4d00472a44011c023008b227c022c94f008b218c022c1a5008b0104022ca9b008b00dc022c997008b158c022c727008b1b9c022c725008b1bac022c2d9008b2724022c081008b241c022c8ef008b1fe4022c11b008b1d8c022c1ed008b29e4022c17511a9010608f8041802a010602f80418e4e01060318041945e082a011ca910047008c020c03d00832a3c020c0e900cd00f600a853a80470074011c02100472a34011ccc90047331c011c1a100472934011ca91004729ec011c0d300472a3c011c6e500470cdc011c3030047380c011c19b00472684011cd77004703bc011c33b00473384011ccaf00471244011c2e300470c1c011cd4500470194011c8cb004729c4011cf31004700bc011ca9b0047023c011c9c9004702cc011c8a500470804011c2af00473024011cadd00470164011cd4f00473274011c84d004732dc011c04f0047335c011c0f50047008c01ecdf9007b350401ec0dd007b384c01ec847007b030c075401f81a6007e00f803d914a00f60cb803d812e))) (q (ReplayFast.packedGroup 5 0x1e02880079522001e45280078232001e54280078002001e53f80078012001e4a88007800e002e005800d94f20036008800d950600364f2800d95360032005c06b14fd0026004800b94fe002e000800b82322a12004c11900130144004ca8500130014004ca8f00132bbc004ca9100131c84004c00b00130214004c0830013002400bca9b002f28bc00bc0170037051400dc65d003719a400dc66b00371ed400dc229003729e400dc5630037028c00dc1f10037056400dc06f003713bc00dc07d003716cc3644017950a005e0028017951e005e57780179522005e39080178016005e04280178106005e000801780b6005e0018017951a005e2ba801783b6005e53c80178032005e0ac801780de005e04980178122005e03e84ee80172a14005ca9100172544005c00900172a6c005c00b002f000400bc721002f00b400bca79002f004400bca83002f279400b400b8eae002e45280988013002c004ca8500130014004ca8f00132bbc0724005800a00264c08a90800b0004002ca7f000b0014004c0090037021400dca9100371c8400dca91003701c400dc85f0037205400dc36b00370d74482401983e200660958228802f22940034015823e017a009c0f9002900460368014801b082c00a400b8a460052004c001001301ec53f400580f6020a001ca7f000700e435d40019522000600a80018042000600e8001801200060028001897a000654d800194f600060338001951e0006262800180fe000607080018986000600080038006002e546800b810e002e701800b9812002e046800b8106002e028800b9a6a002e17e800b8dca002e313800b84d6002e248800b83e6002e53c800b844e002e114800b8232002e01d800b825a002e092800b88ca002e6bb800b87aa002e670800b82d6002e181800b9e62002e6a6800b8162002e657800b856200ba004c01500130004004ca7b0013020c115400580020016041800584ce00160338a8e80070054001ca7b00070004001c08d0007020c001c8a10007000c002c3b9000b01e4002c071000b01d4002ca8f000b0024002c4bd000b130c002ca9b000b004c002c05d000b114c002c42b000b002c002c727000b1944002c019000b09bc002ca83000b0014006c03f001b29e4006c1330451002e53d800b9142002e046800b806e002e1a7800b82d6002e56e8a8280130004004c08309ad000e0ea8a7a80030054000c0010007007c001ccaf00072a44001c85f0007218c001c009000729ec001c00b000700cc001cb3f0007148c001c93f0007251c001ca830007353c001c95300073024001c0510007000c006cd350019002602880098046) (q (ReplayFast.packedGroup 3 0x62d8800181220006000800d94f200360b2807c8003002c000c35d00030464000ca8500030004006c0b114fd002e08c800b950a002e000800b94fe002e003800b810a002e041800b8956002e1be800b9522002e390800b8016003653c800d8cd21f42005c11900172a14005c0090017001c005c0830017000c005ca8d00170144005c085001701bc005c4ab00170224005c01900170cdc00740038232000e54280038002000e53f80038afe000e0038003810a000e00580038026000e33680039506000e065800380060036393800d802a00360128a9a80170464005ca8500170004005ca7f00172284005c57f0c05) (ReplayFast.packedGroup 1 0x53d8001953200060048001823200065428001800e00060418001800600065468001800a0006547800180a2000604280018016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x11000000200000000210020010000000000110001000000001020000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000200000000210020010000000000110001000000001020000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x11000000200000000210020010000000000110001000000001020000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 53, 60, 96, 112, 116, 160, 173, 184, 189, 225, 252, 256] 0x11000000200000000210020010000000000110001000000001020000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
