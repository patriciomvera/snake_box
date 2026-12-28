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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a2400c41a3920a068e48381a381be068e59a8116834309445414197852209420c8c19114fd065642b8195932e26f20c9c2d3150d060e546818390be060e4338183951e060e16f8316830309940c0c263030329ec0c0ca97030329fc0c0c8a5030325445064179952205e642f8179930226ca0b6ce4902db0004725415b99f2056e0938cfa802f052400bcc2d002f005c0ad4149823a05260a4816c802f052400bc017180504760b9811d823a2f920a4c11d029305245f4417397ba05ce5ef809f813e05ce53e81738ba629ea04fc09f02e729e40b9c5d914f505b6600816d9812304a08ec11d02db05345ea411d823a05b60908bc4823b028c08ec11d1769028e0b580a381462e8a0b5cb9b02d72e74035c06b02d716ac53e406b80d605ae2d38a78801f052c007c00f18f9052e637814b825231c2007c00f0297317c636400f8246003e0078c5a82473134091c123189d003e007814b8292052e00b814b9892052e625814b9866052e61a814b829605ae5f3816b980605ae0ad816b985605a660c81699592306a0adcc091829052e61a814b9866052e5ee814b958e2f7a00bc149002f005c5f641498292052e0a68bd6829305240a5c121178d052608e814982922eda007c0a3001d0476051811d823a2e92051c0a3029705945c840a38146052e010814b828e052e5bd814b96fa052e5b8814b96e6052e5b1814b969e052e5a4814b955e2d2a007c00f029704740a5c1490297005c0a5c14d029704840a5cc31029730240a5cc15029730bc0a5cc1b029730640a5cba502972edc0a5cbc702972f5c0a5cbed0297300c0a5cbe702972fa40a5cbdd02972f7c0a5cbd502972f140a5cbb502972e8c0a5cb9b02972e740a5c0dd029718a453e4017802e052e0a68bd8802f005c0a5c1211791005e0a48017802e2ee20a4c11d029305a45d4411d823a05260b28b92823b028c08ec15b1701028e01080a382962d92010cb5d004304745af400f801e00866048c16801f0084007c169001f005c007c14d001f0484007c165001f052c007cc05001f301c007cbf3001f2fd4007c0a3001f2e4c007cba9001f2ee4007cbc9001f2f64007cbeb001f2fb4007cbdf001f2f5c007cbc7001f2edc007cba5001f2e44007c00f02932d940a4cb7b02932dcc0a4c5fb14f5003e5ae800f801e2d7a051c15b0147052c051cb7f01472e04051cb7301472d94051c0a316bd00860a48021829a00860908021802e00860b4802182ca00860ad8021829600860a3802197de00865f8802197ba00865ec8021979200865dc8021974e00865d48021973600865c9802196fe00865c0802196e200865b38021804205ae5a48b4e82d305940b4c169172905965c48165823e2e2a0a4c14d029305245ed414d979a05360018bce829304840a4c149179504865de812182422efa0a4c017029305245dd401782da005e0b480179756005e5d680179736005e5ca80179712005e00b8b8a829305240a6c16d175d05260a6814982922e620a6c165029b05345c3416582d605960b28b6e82d705cc0b5c16b16b505ce7a881739e9e2d1a0b6c14902db05a45cb4149829a05260a48b84829b05940a6c14d16d905960b5816582ca2d620b5cf4f02d73d345a24169829205a60ad8b82829305340a4c14916d505360b2814d829a2d5a0b2cf4d02cb3d2c5a1415b8292056e0a58b68829305340a4c14916a905367a5814d9e922d020a5c1490297051c5a941499e9205267a38b3e828f3d1c0a3cf451679050e785814395263c1a005c00b1ba505060058dd0827f002c6e7413d8016373209dc00b1b9504de6e4800b9512371a004c00900172bf40054131801204c657d800a800f0024003caf900150016002800795ea001a097c005025f2bcc003412b800a04ae578800682530024094cacb0015000e0028003958a001a000c00100072b0c00141278002049e560800282470004091cabf000504860008121957a000a08fc001023f2ae4001411d8002047655a800282372a5408dca8b154d0466549811995122a9208bca8b022f2a545514115951204565498aa082272594005411192c6002a087c931001503fe00580ff9236002207ec8b7000d03ee458800681f322b400340f79116001a074c889000d0396443800681bf21ec00340db90ee001a06cc6530015034e327800a81a316ec00340cf8b6e001a066c5b3000d02de2d88006816b163400140ad8ac6000a051c55d000502762118008813310840044095883a0022049c419001102462098008811f0ff4004408d87f60022045c3f9001102261fb8008810f0fcc004408587e20022041c00901070f740054081801202061ec800a80ff0e9c002407d874a001203dc3a3000901e61d0800480ef0e6c0024075871a0012039c38b000901c61c4800480db0e1c0024063870a001202fc381000901761bf800480b70df4002405986f6001202bc377000901561b8800480a70014029c365000d0146002805186c6001a027c005009f0d7c003404b869e0002024c1190011010608b8008807f043c004403d81fa000201dc0fb000100e607c8000806f023c0024035811a0012019c089000900be0438004805b0204002402b80fe0012013c07d0001008e02e8000803f016c000401b80aa000200bc0530001005602880008027013c000400f807a0002006c0370001) (ReplayFast.packedGroup 6 0x8d40d7c951035f05ac0d7ca7f029707440c34147818e0452091cc091821003e00780178296005e00b812398be31aa010c0210247051c091c1ad02472ce4091cb37024706bc091cb4902472aa45a540178246005e00b81c1837e070660d81c1983207060e0837798660dde5648c3486eb2a441bacd0b06eb1c9c684429986ea0a66542829986ee0a6654382999b3e0a6614c8d9c86eb0dd41bcca9b06f3367c1bcc7dd1b390dde6cf8377855a36721bacd9f06eb0a9c6ce43739cde0dce0958e7086e32a641b8c37106e729f41b9ce9f06e70ef475043719d420dc61248e9e86df3b2c1b7c0071d990db676e836d95220db60b58eda86d73b8c1b5c0091dc90d7e1af836b950a0dae54c836b9e520dae1078f2686bf3ca41afc2d11e4d0d661ac8a9886b73c541adcf1706b70d6c15dc2bb15350d6e1ad835f86be2a5a1b4c5c7022d0d9e10b836793ca08120acc16302b3056454e43659baa0d963fb8dd686c71e245414361800a045a1afcf1506bf119478b435d9e723cea1adcf1506b7085c78b435988ba3c3a145c28b1509054e3038a7a829f054c0a7c14f1539059e53f8167825a059e22c816782be063a0aac15502cf059c08c435784560d5e22d835783da04521a7ca91069f2544190433f867e2a6a1a6cbf3069b17dc5fa434b99260d2e3468c948693153c53c4345813e0d1604d834594f60d1653c83458bde0d162b3860681bb03741154341852e0d06148834185320d0654d834195060cfe4f2833a867b2a6c19ec2bb067509964a88a7e846b098c11aca7f046b099411ac951152d05ae4a9816b846a2a5a0b2c16502d50c864dd8a9080cf29f4033c06706410cee53a8a9a867307a419cc25905e1062e021818a860b3754182c8071bad0be66f382f99bd20be617c8305860a2a7219bc1e9066f0964115431f863e0c6a19aca85066b07cc19ac0bd05190cce2f283338bea045a194c0690643026c142431f951e0c7e585884c863b26dc548431b90922a3a18bca7115350c561428315813629e2189ca7d0627025c189c0bf01e50bce3028a7a855b0ab4179431190c62412187c7c7061f1f3c187ca85061f07a4541430d8e4e0c3639182d4861729fc185c57f0617256c35d4309817a0c26061811486032a5c180c8a50603085c50842fd93020bf642f89b682bf057c17ec15102310bde4c282f589e22a62156c2ab055b1f2454242a7854e0ab615682f5950e0bce3e88a8281db01bc07640c981920bce065811485e304b411542ed82ae0bb60ae8a9c85d729e4175c55905d72c242a842bb85760bae4f98a8285cf26f4173cb1d13690b9653e82e580d203ba171ca9105c709ec171c9b505c726dc171c93f05bb25d408d42db90be0b6e43382db867e2a3a168c2d105b7133454d42d1945e0b4654c82d1898e2a12161ca9705872544161c21714250b061a08a8e857f284c54b42bb842e0aee2368a9681eb03d453e40778c1a29ea02ac05500ef01dc15dc02d02290ae65068a96849f093c54142b385122a12158c3bd05630edc158c9050563217c547429595360a564f282958f9e29d2149c2df067d0a1e54b8287929e2832142c0ed14f90a0e2938a9885030d5c4da427d862e2a3213dc99304f7262c08d4279920a09e64838279919209e64738116849b09345414275852e0b52112c683044909ce2918271852e0b4a137c99504df264408d4189831229fa125c24b150508f64a8823d847a29fa014c02914f109a61348e8084db09a4741426b84d23a12133c2671db109a673d8269825e39f2133ced304cf04c476a422d8db208b211bc2371d31098611b8e9a84bf08dc74e4255852e0b42129c729136509461298a828493235c124ca9904930ee45474247831629fa065c6150197032c5424245863a2a32120c31b151908f64a8823d92a6062a11cc2010473283411cc10f0473251c08d40599536016602c823980ba146a0d4ca8503532a0c0d4c741035108de7498237800a3a5211ac411046b256453f423194222a5a117c8e9022d08b6368811a807f29fc01fc187007f062401fc03f0453022c08c422791c2045a112c68b0235088e36982238dba046a110c8e104432304485421793da085e4f382179506085e23a8a9a842719dc109c6630235083e25f820f945e2a6a105c51d1535081e54882079326081e49f89ba809b29ec026c045009b0134103ca79040f17543014183951a060e53d8183914a060e097818393ce060e4f281839506060e12e8183849e060e02f81838166060e30281838c12060e5828183809a060e2e4818394f2060e0c181a2840b146c54d420194222a5a0ffcf431ea505b60b68e5483fb05b472941fb82da39420fcc16d1c9d056e0ad8d0683cf056c68241e382b6340a0f0c15b1a01077e0ad8cfe83bb056c67e400f801e32420a5c14b18f507660a58c7883ab052c63b41d3829631d20e6c14b18e5048e0918c588397048c62b41c9824631520e3c12318a507160918c50802f005c62341c1802e31120a4c149185106fe0a48c26823b04745ff41bd823a2ff20b9c17317c506ee0b98be0829b05345e941b9829a2f42090c121178506de0908bc08147028c5d9416b82d62e820dac16b173d05960b28b8e836705945c6402180422d8a0d8c02116c1051e0a38b50835f051c5a741ad9e8a2cea0d5ca9308f506a654982008033)) (q (ReplayFast.packedGroup 6 0x307a051c0a3183d10de0b28c2487c7028c61241238146048a1afc35f1e69050e77c814284c3098477843df87be3bc212fc25f07c510d612f8eb682db38c40b643dd9c620f72219ce2f07b910be6ff8e16885b37f470b43d39bfe3862005c00b1bc90eee1e98de483c70eec0f143cd87760f321dcc3b9079910ae6988d48885334bc6a444239a5e352a0adccdd02b5108666f815a86e7337c1b9439b87363312007c00f1985072e1cd8cc2829305240e541bf837e072a136c14904d905960b28c0c8147028c60643e79e6e3cea0d6cb4903590f965a581ac84cf2d2413342379696099a0f3c23703cd0f8e11b8eb887c308dc75941e783ce3ad2051c0a317f10476051811c82cb028c0b2435f9e460d7a0a1cf0302850986762826087bf3b0c130425f9cca097a0b6ce4702d90f76722816c83fb390c0fe43db9c8207f20fdce3f03f50f6671e81fa83f338ec0fc43d79c7207e21eac3d51bdd04860908ddc87ab04846ec400b9b8a002a1e9cdc3001505066e0814087a336fc0a0413f9b7604fa09ecdb7027904ee1e8813a826f36cc09d4121824204da1e8c1211b69078e6c681e2879b362c0f141e19b1207821e5cd8703c1077e6c281de8793360c0ef41dd9b0207721e1cd7f03b907361e181cc838b35ec0e64121824207121e1c1211af90eee6b283c88773358c1e443b59ac20f2a1d7cd5f07950eae6ae83cc874f356c1e643a59ab20f821d1cd5707c10e861d083e28377354c1f14121824206ea1d0cd550243048469b439f9a7604860908d1c86eb0484690415b99ea056a1b9ccf702b506e667981b886e333c40dc41b799de06da1b7cced036d06d667581b486db33a40da41b386da06ca0d8cce50365048609081b086db339c090c12119950dae6678121824232c21adccb50243048464b4359993604860908c828533048464341d998d207620eacc6703a9074e14c81d282e7318c0e94121824205ca14cc12118c9072e62181ca84db31040e541c9987e0722135cc3d0391071e13581c6829b30e40e3412182420532135cc3b0243048460e41238242308208ec11d024506f60de81228243302c090c12117ed05960908bfa804300840b241ff9e7e07fa134cf4103fd06b659b81ac84cf2ce40d6414386b6050e0a1835884c30dac130c36d04c3099c130cec906dd097e12f83a2846f08dc1d241e783ce0dc212fc26b04bd08de134826083cf079c11b426b84d63a42134c2691d1d079e0f38e8c84d70dcc1354269853209b20f3c1e704d10dce73683a6853339ac1d541e79cd20dca09bcdb1026d078e1dc839e83c30eec1d741df87860ed20eec3db07ad07361ee8298838b0f540e2cd7907b106ee6a883de82b7056c1d041b983ce0f420dbc1e307a506d60f083e48367077c1f341b186ea06c667181dc82e731840e6414d986e0712051c0a302e5048609081ba8147028c0a64121836206e2051c0a3024106c60db81b1976206c60da81b196ea06ca0d6c1b1035b06b45a6441f91462a321d4c45d15310e2e33d838a84f3088413c423984722a5a18ac5a90629094e1298a9085fb0bf4548427584ea2a1a0cac1951521029604f80a485cf0b9c548427384e62a1a1a8c005075100060008350851b0a34542441d8a2e2a6a093c1270e2d106e4de8a9088331fc454344178f3a2a1218cc319151910565378a9a831f063c53f418d831a29fa0c3c18714fd104e3c28a828823283c54b440b942a2a5a204c78d15051016094865a8807146454d44018a2a2a6a0d5c21703550ffe4258a8e85af0b5c54342d585aa2a1a1fec6c314fd0fee5068a96859f0b3c54342d385a62a1a1fcc64114f90fde2ac8a7881e303c453e43f58c0629ea1f9c60b14f503ce0798a7c86870d0c5474347868e2a3a077c0ef14f90fc63048a7a804b009453c43ef90462a321f6c1ef07db1d0454143eb8af229ea168c847151d083e168820f841e2a121f4c12b11010aee4cb82bb93322a7a10bc217057504c60988400801f003c654402180422dda1bac3751a190f9e1ba8d0e87cb0dd468843e39ace35aa1f0cd671ad90f7e6b38d6887bb363c6c943db9b1e36521eccd8f1b210a6614c8da287af0a646d243d5853236821b9c3731ce90dc61b88ea487a70dd468943d186ea34521e6cd671add0f2e6b38d708793359c6b943c39b1e365a1ddcd8f1b310ee66c78d9a876b0a646d343af853236a21d5c3731ced0e9e1b98e78874b0dc475343a386e23aa21b7c36f1da10db61b68ee086d70dac77443a186ea345a1cfc2991b550d7e1af8f2c802f005c646435986b23c4a1adc35b1e350e7600b8c8e8737003c65543998dc20e6636a811a872304941c8c1350231085e2328217842e2a5a1c7ca97071f2294508438d887a0e36220811887171ff41c5c97b12590e2629783898a522a7a144c30905110e1e22e8387889a28321c2ca7d070b0ebc1c2c0c301e505ae0b58a9084a72544129438394fe0e0e4a883838e521aea1c0c9e5057d0dfe4d98a90862b29f418ac06b062b169418a437d84f60d3a0cbc19715050dee12b837b85220b521bcca9b06f312f454243778a0a0dde54d837785420cf216dc85f05b72a3c16dc06905b7217c16dc2db06ef0b7c547432b8aa629e2150c2a106571f8c54143238e4e2a420e0c32303830cac54e414b8aea052e2bc814b94fe052e096814a835f) (q (ReplayFast.packedGroup 6 0xcbe6fc832f86de0cbe709832f9a4e0cbe1ee832f9a820cbe1d3832f87920cbe09f832f9bc20cbe6fa832f9c1e0cbe716832f87b60cbe730832f886a0cbe1ef832f9d7e0cbe1f0832f9cbe0cbe1ec832f9c4e0cbe70e832f9c360cbe252832f865e11b60ae846c89c7102c271ca5f05cd10ee21d8a9a893f127c54244e19836138630e8c1889b70fb426dc72f0455136615f84d9965e08c226ac98515211116092844486ef083c1bb44d3876e2a3a150c2a70541134654c84d1952e134654d84d193ca1346100845c899f23ac54f44cd94be243a265c469034112c61c6820a88ef37ec23bce1308ef0f7423bc49308ef3aec23bcdf708ef12c423bce0f08ef387423bce1b08ef38b423bc32f08ef0f6c23bc11908ef398423bc30308ed12c675d84b08333066414544c99bd213265748de685df3754177c2ef1bad131e14f82d289830a4416944bf9a3212fe1f68d1a88ef37c423bc43508ef382c23bc3df08ef38a423b44b7983612de30a8c1888fb0f0c23eccd108fb11f41d141ef9a3207be0f78d1a88fb11f469e44b59d5612d675684b3878e12ce1e08114895f124c257c4a3095f3aec257cdfb095f384c257c3dd095f12cc257c307095f3874257c4af1c3512ce75d84b3894612c62498436895f0cbc08c44ad9bbe12b666884ad827a12b61b684ad878612b669184ad9a7a0e8a255c36b09570594255c14d06b112a670e84a995da386a253c267094f14d40d643199baa0c663ff8dd684830c64120cae50481129670e84a59c36129619884a5864e2a72251ce590947219c72b44a1844e0c5a17fcde905ff0bfc6f343ad875a128618480f0893f07a40d0449d84ce127629b81ac89370c2407ac0f509372aec07943b386a600021d6c3ad07670ecc08a44979c3a125e1978e1a8917349c6a04485891612162ef848486f704bc08b4007800e0dea24ac061092b019454e44939d56124e4788eac892307a4145448f81920aca246c9e108150a861508a9a890f1a74243432d9c3a0cb61968e1a8917172c245c5df022d018e031824e89133254244c15519250c1e6fb83079c1e0c1e716830787b60c1e7308307886a0c1e1ef83079d7e0c1e1f083079cbe0c1e1ec83079c4e0c1e71483079c3a0c1e70d83079c160c1e19683079be20c1e08a83079bd20c1e1838de6890f1a5c08d448591220912241cef509070e34779438987121012240c89f062111fe30b847f8c26045a23ec36d1a4511ee0a1835e88f32a3c23cce3508f311e4170cdd505c30b846eb419b9992066e0cd8cc688f3377c23cc3db08f337dc23cce6108f3383c23cc43508f3389c23cc3df08ef0f6423bcebf08ef397c1f0447594fa11d618480f288df1f1c237c30f08df2a14237c2ab034111b6203818888d7027c1fa44678dca119e371811a88cb22941584463844e104a13ec85912090916113890a80b7091402dc05b04f9114e4a8845281d303a40d14461999211861cc8cc6816300ec058c0b1153901d62e380758bae089a015ca8300570964015c4c5005707a4015c22b00571164015c45b0057057c015c25100570684015c02b00eb01d408a445f808e117e2ba818888af2dc422bc04716e5112e70e844b9c36112e2258457905a2a7a22acef508ab09bc779445382d6114e4a78453831a114e0268a8c88a33254228c161192506360c3818d959e0632113c8e7044d113e1f880ab816602ae0558114870729fc1c1c6690705031660d80c5818a3062225ce1d089720d470d43039bd20c0e1818de68827242c209cb31120d0a4e1498a8e84f7199413dc67b04f50df6335837d8cba0df20acc15914f1036606c84128893057c125436393ca0d8a223c22b088f063c223c049045111160f5822a8887279454143698bae0da2220c38904f5043e15c810f821e08c221dc11b087709ec21d443d952e10f645582868877278419d440d80ea09421c1ca7f070715d41c14407881a101e2038118874b3bd41d2c99b1de5056654681599156056654681598fea05664a781598aee0e920a7c14f02b3056408c44379bf610de6fb8437886610da21cc93f0873278450b44379c260fae70783eb9c560fae71383eb87b60fae1ec83eb9cc20fae72f83eb886a0fae1f083eb9d7e0f7a1bcc7c506f31f3c1bc43e395360f8e3e38a84879f298420843a590ba0fba023c047074b0fac53c439387260e964538a968743381c712439f9c0e387a1c5cddb1bd904860908df2839b376c6f94137839a04da0e2c1c5026d0dd669c83a4837734e40dd41b38366347a0d8c1b11a3d0dae6598ccc86b732cc6694359990a32620e3cc85193d05ce0e38172829b05340b9413b879e0486090813b827607360e6829987420a661cf81d386ea06ce0d981d386d6074e1ad81d386b2074e14c81d3838e074a1bdc9490715071e09181c681470dec54340218042028a0dec02103790476010811c84db008413643d5804210da1e7c02107a9048601081208277008409d41cd804207321d0c02107410e7e010839e86eb00841ba41b3804206ca1b5c02106d50d6e010835a86b300841ac429980420a620e9c02103a5071e01081c682cb00840b241238042048a1cbc02107c50abe157839682930abc23f410b879e042a00ec4470039029e26980a6823b04740a4426d823a09b221bc11d18450f8e08e8436837b06f41f1416582ca) (ReplayFast.packedGroup 6 0x1cfc032cc8100cb3aac032c35d00cb0464032c41700cb005c032c35f00cb0c0c032c63f00cb1c14032c7a100cb1e9c032c31300cb072c032c14300cb30d4032cce100cb36bc032c2cf00cb34d4032c11500cb09b4032c15b00cb075c032c42900cb0bec032c1d900cb0ee4032c13100cb322c032c3bb00cb121c032c16300cb329c032c42d00cb3254032c4a500cb32fc032cca100cb3364032ccbb00cb0dc4032ccd500cb34ac032c36f00cb3024032cebb00cb3514032cd2700cb06f4032c3af00cb3504032c26b00cb0f2c032c3a700cb0754032c3d100cb0f24032cc8900cb378c032c13f00cb3274032cde100cb32dc032c4ad086d0186548806193020186547806189aa01860078061865e018625780619dfa018615080619e3a018654b80619e6201864bd806192ea01861348061853e018654d806187ce018621d8061874a01861af80618286018603080659346019619f80658676019650080659d1201964c08065951e01964a78065951a0196170806592a2019653f806588a2019622b80659a9e01967018065995e01964d680659cb201964bd806581fe0196230806589aa019614880658dfa01966408065825201965428065853e019654d806583de019654c806588b6019622c8065877a019617b80659c6a0196775806598ba019631f80658e0a01963d080658f4e019661a806599c201966d780659a6a019603f80658136019604b8065981201960328a7880ff34d403fca8f00ff253c03fca8d00ff254403fca7f00ff114403fc45700ff353c03fce0300ff32bc03fc1ef00ff116c03fc45900ff0ef403fce3500ff3bac03fc07f023b0a1408ec4ab023b01a408ecc090239018653d8061953201862748a96801f3bf4007c2a1001f3c74007ca97001f0cbc007ca91001f2a64007cf31001f25ec007cb1d001f09a4007c523001f0af4007c2b7001f2a6c007c3e7001f36bc007c3a5001f0d7c007c143001f0b8c007c4f5001f2544007c94f001f2a34007ce03001f29ec007c4ef001f2294007c4d1001f2a0c007cd4f001f0a6c007c29d001f0a44007ca85001f35d4007c4d5001f2a64007c981001f2a3c007ca7f001f1164007ccaf001f1144007c00f00c307bc030c2e100c3115c030c97b00c325d4030c11b00c304a4030c46100c3124c030c4a300c33aec030c3bd00c338d4030ceeb00c33174030c63f00c31c14030c6fd00c31e9c030cc3500c33384030cc8100c334d4030c26d00c3056c030c01700c30764030c42900c33294030cc8b00c30ee4030ccbf00c33284030c3bb00c33364030ccbb00c30dc4030ccd500c334ac030c36f00c33514030cd2700c30ebc030cd4100c30f2c030c3a700c30f44030c3c900c3378c030c13f00c310bc030cde100c337ec030ce1300c30f74030c06107d702841f5c09b07d7025c1f5cc0907d729e4032c49d0855018653f806198ba0186142806180260186032806180c20fae17c83eb80860fae6fa83eb894a0faa27aca9709eb2a6427aca7b09eb22941c342e395360b8e07f82e393260b8e4f082e385c613d647f841489e7279410044f1831e13c655b819089df3a24277c8a91d0d13b64f2838e89d71134275ca9709d322941c344af953212be10784af876e0bd2255cbf3095702ac5fa449189222a3a144cdd505130ba46eb40af85122a12054c0a9015f02bc08a449180d20a4a236c2910921004e1428013802603ca1cec2a1073b142419f407f80fe0e76262839d81e60e763d68a8483a7099c0e9c53103590476670811d801e047662e811d837a047608e81d383b2074e1ce81d3994a074e65f81d38842074e21481d385c2074e53c81d381fe074e09481d3893a074e33281d388c2074e09181d39902074e66c81d38392074e64581d386e2074e0ea81d39942074e69581d39912074e65d81d39a8a074e64e81d399aa074e1d781d3996e074e1b781d383c6074e66881d39a4e074e1dd81d386da074e6a081d39a46074e1d381d39a7a074e0f081d38746074e1e881d383be074e6f181d3827e074e21781d39bc2074e23b81d39bbe074e09e81d39902074e23081d399c2074e1e181d383ba074e6bb81d39aea074e0dd81d3818a074e3d681d3986a074a21ac36b036110ae00b842b994a10ae65f842b99b210ae1b8842b9a5610ae6a2842b801e10ae0ad842b885210ae1d7842b83c610ae1dd842b872e10ae08e842b83b210ae645842b994210ae65d842b99aa10ae1b7842b9a4e10ae6a0842b874e10ae0f0842b87a210ae6f1842b885e10ae135842b83aa10ae644842b993a10ae65b842b99a210ae1b6842b9a4610ae69e842b874610ae0ef842b827e10ae6f0842b895e10ae6ef842b827a10ae1e1842b83ba10ae6ba842b837610ae062842b895606c21cbcc09072d0b06160842b95ca0d0a197ca99065f1134197ca7b065f2a5c197ca91065f2a64197c32f08570e1c215c9ad12090cbe197842b95321132197c8a5152d018622880619902018600b8061994a01866578061997e01861cd806188c2018666c806186e60186170806188ae0186037806180ca0186030832f99c20cbe17c832f8f5a0cbe3d3832f86e20cbe61a832f9a6a0cbe695832f88560cbe136832f9a8a0cbe1dc832f83b20cbe1d7832f87760cbe645832f87960cbe216832f99420cbe1e8832f99760cbe6f1832f99aa)))) (q (q (ReplayFast.packedGroup 6 0x12be42f84af899a0bf2256c709095b1e9c256c6d5095b2a14256c291095b130c145445382ea114e0cb84538f4e2a1203cc44d00f32a5c03cc21900f3087403cc45d00f32a4403cc45300f30fec03cc28700f3254403cc0791519114e54b8453914a29ea109c94f04272a34109c21308a719d4229c00908a729e4229c15f08a7011411e4443952e110e29184439536110e548844387f6110e100844388a6110a254c4e3120d128e1328a8c89171264245c8cd093910e654384398872122e4f4848b89162a6a24ec85f1209126e54b849b9522126e4a8849b87f612664528a7a891710ec5414487952e121645282b8849b2a0c126c251049b2b7c126447b89b22a5a026c2b9009b2a5c026c04d047901e653f807982c611ea017c079005f01b4017426594fe09960af842a809b2a5c026c2b9009b0134132447b809a061a237c23108df085c2374479864611e60e8841885572a5c155c9e504610a9e15582a7854e11e654184798fc62a6a237ca8308df113c127415588de05521f3ca7b07cf22941fa43bd8af20ef62c183bd94f20ef60228a8c874b2a6c1d2c3e7074b0e9423d42c1951e0b0604982c1813a0b02047c08f150d092612483bd877a29f223bca7b08ef0ccc1f8446f8012121a22bc359049d11260128a8e851b0a34224c099056510567018415899238021f1c4bb07c713141f1429b8b460a6a15dca9b05770aec20aca9f082b23ac20a443b8a46131a20ec94f06fd07be20e81ef880607be23881ee802f005c66042e1802e32fa03fc07f05c1051633e814594f205121dec3bd153110de2e58484875b0eb453e402b898600aa1becb1306f90a6e14d8a7c886b1f3c237427184e22a1a1b1c363152d09861308a7a82c70ea40b1442b89e229fa07ac0f514f906360c68a7e8843127453c43ed950a0fb614b83ed897a0a2a1f2c95107f500461f28011802208da1b0ce0b06c338341b0c3611c0508be472822e86cb01841b2c365151d0fae10b840a87c32a6c1f0c2a704090f7e2768a9682d334640b4c1691a350f5e24d8a7c8717112454143619c020d86264838a81ef085c07bc33301ef03dc1b0ca8306c3045c1b0c25906c307a41b0c2a906c10ca672f82fa81b32a0c06cc9e501b3036419443d5817e051a1cfc1fd073f0bec1cfce5f073b0f641cec1fb073b06fc711436393c60d8e44a823086530d8c54142e3865229f2012ca79004b04cc012c069004b0114012c2df004b026c012406380da018a130c5cd07e900be0178114811f098c047c1d1059d022e047808b8116082a12fc8a514f504e621981399c5604e61ed81399cc204e6713813987b204e672f813984be04e6711813987ae04e672e81398272098613082e39d763afa064cc1b01933064064c4b70193032454241dd878607760ee82e39aee0b8e0dd82e3872e10d2065cc1b0197032c60c41d583aa0b8a1cdcc9d196d0e5e66483978db6331a189c3cb06270784189cd7706270e9c189c4bf09150bee73082fb84be0bee17d831286ef174408b42ef82d60bbe023818680c30bbc030c06114f10dce12f837382720c4e75f831281d30fd4074c0e905e50d862f3824e816f0fd405bc0b705e50d662f383598bf20d661b080aa8683218c54841f990ce2a42074c0b701d303a44834041808207e20b1c16b02c7126415c415b82c6056e0ad8476860f056c183c163086d079e0ad81e782c611e209dc1630277056c183413982c6079a08ec139023b047409d429982720a6608e829881ff03fc210433f81fe0dca010c11d004106f608e81bc82cb04740b24123823a048a0ecc11d072d071e09c81c682e704740b9407f80fe076219dc11d07a9048609c8121823a048212fc16304bd09860ad8260863304e41ac431382b60f7a17dc16307c104de08e8137827204da0d9c11d036704e40d942e382723222170c1391915005e00b8ca685472a5c151c895054727ac100429d889a2a6214dc06b0537169414dc4d3050909b610b826d93ca082a114ca9b0453279420a41f9812a08a20face1d03eb20cc70d41ef897204620e5c3d7039707e40e5c1bf073d05a60fa816987da2a1207fc01701ff072c07fccaf01ff32b407fc0ff02d3324c0b4cad1192901fe08e807f84da01fe61a807f986601fe0b4807e837f38cc0dfc4a91c69058e743816382c606fe54681bf87263a220b1ce8702c7228c744415b9dda056e26a8eea802f005c09cc163027329e409cc15b027329fc09ccc81027304e463f41639902058e33e8c7e82b731fc0adc66d1901047653d811d96e604765b8811d88ae04762c08a7e81ff32941cd407f87aa06fa032cc9500cb1a5c649406185c2018618c8a8c801f3c74007ca97001f0cbc007ca91001f2a64007c3bd001f2604007ce35001f2a3c007cf31001f1354007ceeb001f25ec007c975001f3174007c269001f0a84007cefd001f003c030c45d00c312bc030c2f700c31164030c45b00c329ec030c06100cb2a0c032cd4d00cb0d34032c4eb00cb10f4032c16b00cb268c032c9ad00cb2544032c93f00cb2a34032ce0300cb3bd4032c34100cb0cfc032c37700cb0e74032ce5900cb29fc032ccaf00cb1184032c11b00cb0b84032c8a500cb2a14032cd7500cb1bf4032c2a300cb1434032c2a500cb143c032c4b900cb12ec032c45700cb04a4032ce8900cb12fc032c22d00cb) (q (ReplayFast.packedGroup 6 0x68c53d4225913e0a1a06cca8301b325d406cc7a101b31bbc06cc6fd01b32a6406cc3b701b31c8c06cc97b01b3089406cca8501b30f5c06cc0d9045329ec0d1c3a903472a5c0d1c38f03470a8c0d1c43d034722940d1c77303471d8c0d1c77703472a340d1c2b9034708e40d1c405034700940d1c9ad034714cc0d1c1a307e1036654b80d99506036654c80d9875203661c080d985ea03661ec80d9927e03664d180d9823603661fe80d99536036614a80d98452036606c840f8556103e07e840f94f6103e44e833287fb148c20c43d987520f6654b83d9857e0f664f283d995360f66291841887032a5c1c0c20f070312f41c0c29507032a6c1c0c9a307010f5e54c844c844b2a64112ca7f044b08941ebc3fd07af25441ebca9708990ef675d83bd89260d2a1d0cdf1073f382c1a5c21906950dd6543837584c60dd60e882d683970e840e5436580fe0d9662f836582d20d96030836584320d96650836599760d9666a836586de0d9669383659a820d961d38365837a0d96135836583aa0d9664e8365996e0d96668836586da0d9669183659a7a0d961d1836583be0d9609f83659bc20d9654283659aee0d96062836587860d960108365827a0d960a683659bbe0d9618c83659bee0d961b583659c1e0d960d883659c5a0d960dd836582da0d960e28365839a0d96705834b9c520e7a19fca85067f07cc05eca85017b02f415942e1869a0b862558a8283f701fc0fdc0ff03f7005c0fdc16903f701840fdc21903f733640fdc37103f734ac0fdcd4503f7108c0fdc3cd03f70eec0fdccaf03f7328c0fdccbb03f733540fdc36f03f7349c0fdcd4103f70ed40fdc3cb03f70f440fdcde303f710bc0fdc1c703f732dc0fdccd103f70db40fdcd2303f734f40fdc3ab03f70f240fdc13f03f737840fdcdfb03f7384c0fdca7f03f70a240fdc3c303f704f40fdcddf03f737dc0fdce0f03f738b40fdc16d03f70b840fdcdf103f706fc0fdce0b03f50a260b48288828f2a0c0a3c7a1028f0af424f41238246051e0108147835a051e60d81479832051e0648147806a051e0a38a7c85c301fc170c01705c303fc170c21905c30184170c16905c310a4170ccd905c30dc4170cd2b05c33514170c3cd05c30eec170c42d05c332bc170cca305c332ec170ccd505c30dbc170cd2705c33504170c3b505c30f2c170c3d105c3378c170cdf905c3384c170c3dd05c329fc170c1c705c332dc170ccd105c30db4170cd2305c334f4170c3ab05c30f24170c13f05c33784170cdf505c3383c170ce2d05c30f6c170c2fb05c3397c170c3d905c338a4170ce0b05c337c4170cddf05c304f4170c3c305130e8c144c37505133534144c1b105131144144c31906d509061208a8c81ff005c07fc33f01ff03fc144c397150903fe00b80ff867e03fe07f82898336338200bc07f002f005c144cca105130a24170ca8305c30b841a5c45119590a2603f8289802e0a26650828985c20a261a58cae80c30d94030ca8d00c30184144c289151d0cfe66c833e869329e41a4c57706931ff41a4424b86b2092a1bcc6b506f3011c0c6407f98be01fa194c1bd065309ac194c1c9065330cc194c0c500410c1653d8305822e0c16199830591260bca144c30505130a2453c40b985fe02e617c80b981720452192ceab064b08bc75642a78c462a12138cce104e3066c668421f9bf6087e709821f9c2a087e700821f899237d210ec4b1153507ee71381fb9c4607ee0fe81fb83f60ca210cce59043307e472b421582d6085620783fa81db03b453e4213964e084e1bc8213950a084e153802a840329ec100c3bd0403229407441838646060e39182ce80f337c403cc3d900f33844713404d89822a1a01eca85007b35d401ec39708f9000622e8001889a000610e8001843200063d88001952e000624c800194f60006000803d807a01363d38a84807b2a1c01ec013007b110c01ec49b14fd004e54380138146004e16a80139506004e14b801387be2a6a000c7bb000329f4000c7b100032a1c000c001002729ec009c44d00272a5c009c49900270864009c21500270874009c45b00271164009c45d00270ad4009c2c700272a44009c2010027085c009c2b90027058c009c28700272544009ca8d002729fc009c04d00271e9c009c75500272a14009c02f00270f7c009c183002711bc009c309002500be542802f953600be1f6802f897a00be020820a802713141594001889a000654b80018002004e4528a7a80031134000c45d00030004009ca7f00272a44009ca970027254415c40018f6200065438001889a000654b80018432000622e800184020006000801393ca004e54d80138a46004e13880138f4e2a12000c45d00030864000c44d00032a5c000c7b100032a1c000ca9100030804000c4390003085c000c07900030744000c1d700030c8c000c7bb000329f4000c21500030874000c45b0003087c000c45900032a0c000c43b00032a6c000c3fb00030a1c000c21300032a34000c453000308f4000c15f00030024000c239000312bc000ca8f000303d4000c3b700030094000c01300030a6c000c4ad0003003c000c2d30003093c000c4d7000300f4000c02f00030bb4000c7a700030d4c000c32500032a14000c28b00030f5c000c041000301cc00044af952212be4c084af895a12be18a84af8492) (ReplayFast.packedGroup 6 0x1734224c90508931204224c85f08931124546440f881e0c62257c16502990666261819886ff14841bfc37f095f253c54b4225844a2a5a1cfcdf1073f0e7c0a140b986b602e61b680b987ae02e669e80b9874602e60ef80b983ba02e609f80b8864b12d4192c003064908660a68219838a086618c8219843206ea256c1d5093f09ac24fc1c9093f30d424fc4b70041126e0a6831888fb35340084287850e2a42229ce3508a72a3c229c08308a7125c229c48308a511ee0ef843488d32fcc234c35917e9119e01e81cd86d6073609e81cd836207361d981cd837607366fb81cd838a073203ec07d1c351176452846281730b0c05cc13d017337d405cc3b30173383c05ccdf1017338b422e40239bf6008e70980239bee008e70780239c5a008e1ee802380f2008e1a580239c36008e7058023804602e605c8df088bb382c1de419b87ae066e1b6819b836a066e670819b83360daa229c07902850e6e10b81a086f704f41bdc26b06f700f41bdc1d50735073670a8061839a0186708806180c20dee716837a888700f409e437b82da0d2a0d1cc19034710a40d1c1a306f510e60d181168183030454e4435827e0b0a216ccc9085b119c6634429983610a61ea8c1881bb32bc06eca7f01bb334406ec36d01bb0f5c06ecd3d01bb0eac06ec28901bb0f2406ec3c301bb04fc06ec13d01bb0b0c06ec3b301b9108e1b683d6826f0f2409bc3c3026f04fc09bc13d026f0b0c09b440f80420532206cbf3081b17e45fa440587860d8609e83b2826f0ecc03c4011852a004665d801185f600461b8801185ba00466a28011875e00460de801184d600460ea8011993a004665b801199ae00461b7801185ca00466a08011874e00460f0801187a2004615f801199a200461b6801187ae004669e8011874600460ef8011827e004616180119bf60046709801181fe00460f1801187760046217801194f200460108011829a004618c801183ba004609e8011876600466fb80119c1e0046716801182da00461a580119c1600466f88011839a004617c8011802204da10cc36b036105a654b816992a2121a01ec16900790186030836083ab317c0ea4139843204e20eec16903b9056e10c815a860f086418341e78432079a09dc219027504760b4811d98be0476030811c853305a414ccc5f053105ce62f8172829b317c0a6400b80c2002a090c1690243317c09041cd80c2073209bc169026f317c09b43bb80c20eea0d9cc5f036705a40d941b182d206c207fc0ff080b05a421443d982d20f6607f842287af05a469143b380c2377a1c0c2191cb9005e00b8cd880ff01fc65142fb802e336a172c1691a4d0b760b48d2a858701846f042bf80c2378a153c2191cbd0a7610c8e60852b01fc65042879dfa0e92114ce0f045337c4114ce2d073d068e60d81a3818a0a9a0b8c16b02f103766fd80dd87a601e206cc499093902ee29180bb8a4e02ee1ef8a9a812b0edc17240878cf6021e332811a80f3086403ccdfb00f337dc03cce1500f338ac03cc3db00f305b403cc2fb00f30c1c03cce5f00f3105403c404180822a42038c15f0311018e156841880832a64020c041089901764bd82dc8083010402eca9900bb29fc02eca9700bb254402ec38700bb29ec02ec8a5152d010606c80418e46010654c8041876e010612c8041930201063d080418f620106542804183d201060d18041810e01061d48041889a010622c804188b60106020805d80ba018e0af806380c601c60cb841880bb2a6402ec0d900bb260402ec1a300bb021c02ec3a900bb113402ec05d00c70c0453d405d953201761db805d8f4201763d8805d87520176226805d88b2017622d805d80820176542805d83d2017612c805d80ba018e0cb80638e46106202eca9900bb0edc02ec7a100bb1ec402ec3a900bb113402ec45900bb116c02ec04100bb2a1402ec1e900bb1c8c02ec05d00c70c24031c2b300c70a4420c405d82ae01760ae805d953201761db805d8f4201763d8805d87520176226805d88b2017622d805d80820176542805d83d2017612c805d8e46017602e80638522106202eca8500bb0a2c02ec2b300bb093c02ec06300bb025402ec09d00bb02ec02ec07300bb01c453d4041950a01060f4804184b20106156804185160106159804181760106184804180c601060c4804182be01060ae804182ae0106020805d813a017602e80dd849e037603980dd94f601c621e8071951a01c616080718766125202ec21700bb01c402ec05d01bb0afc06ec47b01bb05ac06eca8d01bb090406ec2c101bb05c406e4189881a0682043c1a3010f0364043ca99010f1e84043ca85010f1ec4043c259010f1c8c043c4bd010f130c043ca9b010f08a4043c213010f04d4043c391010f057c043c435010f085c043c087031311a40c4ca9703130ea40c4c2c303130afc0c4c189050f26b410042298f4208a65428229953208a6261822984b208a614e8229875208a622c822982be08a620c8229952e08a60f48229832e08a624c8229842e08c20d1ca990347068c114c29d04531e84114ca85045312f4114ca9b0453083c114ca9704530a54114c9e50453268c114c4110453229453d41a39532068e39181a3876e068e17a81a38752068e22681a3834608a61fe8229953608a61ef8a7a834711340d1c6fd03471bbc0d1c9750347))) (q (ReplayFast.packedGroup 6 0x353c066c755019b34d4066ccaf019b29fc066ca83019b1144066c295019b32ec066c2fb019b0e5c066ccd5019b06e4066c2dd019b3514066c3af019b0f2c066c3d1019b0afc066c0ff019b0ee4066c3bb019b29ec066ca99019b2a44066c527019b2a5c066c523019b2a6c066c269019b124c066c25f019b3aec066cefd019b3c74066c263019b116c066cf31019b11a4066c0ed019b0e94066c2f1019b0084066c1d5019b0534066cc9d019b0c64066ccb7019b0d6c066c36b019b06dc066c1b5019b0b94066c3d7019b3504066cd3d019b0e9c066c3a3019b0f24066c3c3019b04fc066c13d019b0b0c066c3b3019b37ec066cdf7019b0f4c066ce15019b0184066c1c5019b06ec066c1b1019b06cc066cce1019b04b4066c42b019b055c066c15d019b0cc4066c413019b118c066c075019905665488159952e05664318159929e12a2033c20900cf36bc033c75500cf34d4033c0ff00cf2a1c033ca9900cf149c033ca9100cf2a5c033c52300cf2a6c033ca7b00cf0f7c033cd4f00cf35d4033c3b900cf0eec033ccaf00cf29fc033ca8300cf1144033c29500cf32ec033c2fb00cf2a14033c39700cf3354033c1b900cf0b74033cd4500cf0ebc033c3cb00cf0f44033c2bf00cf027c033c1a500cf0924033c63900cf019c0accce102b30dbc0acc2e502b335040acc3a702b30f240acc13f02b30b0c0accdfb02b30f4c0accc3502b3037c0acc26902b3124c0accebb02b33bf40accf1d02b3116c0accf3102b311a40acc0ed02b30e940acc33b02b309ac0accc0902b307540acc02102b332740acc14d02b332dc0acc31908cd019e53f8067950e019e1318067825a019e033822a81db13840d1406781da019e0338159846e05660ac8a8e834b08240d2ca87034b2a640d2ca91034b149c0d2c523034b2a5c0d2ca9b034b29ec0d2c25f034b139c0d2c4e5034909166ba8245852a091665d824585f609165428245872e091666a82458372091616e82459a8a09161d78245879609161e88245857e0916178824583aa091664e8245996e09166688245836e091617282459a8209161d382458792091609f8245858609166fd82459c26091607f8245877209161dd8245885e091624982459d76091601e8245827a09161d982459bee091603082459c1e09160e282459c5a09160dd824582da09161de824583620916705824586d609166f882458632091617f82458982053211bca7f046f2a1c11bc263046f074411bc375046f08cc21541a5834a08de4858237920a08de546823791c208de16d823794f208de2e382378bae08de1b48237912609120fcc1f906850826104823795322bfa066c0cd046d06964508310833b06740d2c1a5086f0be405c4331951e0cc671a8331894a01e2193cc95064f0554649414f9c3a053e70d814f892e053e198814f864e053a06ecd7701bb10bc06eccaf01bb29fc06ec36501bb037421bc497091104ee71a813b87ba04ee241813b828604ee547813b896a04ea200c26b03a90ff61968078873f04d41cfc259073f0e441cfc15f073f11c40d042f1837a127a104ca990413082454842ab8c720aae110843684132a5c104ca7b04132294104c20905572a34155c94f070d082654b820994f60826452820994fe082658d82098f42082654282098752082622c820988b6082626b8209860208261188209858a082610482ab83d20aae0f882ab83e60aae54182ab81760aae1ef82ab88320aae3bb82ab89620aae17982ab951e0aae582802484132a5c104ca7b04130824155cb1b05570b14155c8a505570ea4155c23105570c04155c4d705571d54155c45b05571164155c637055732bc155ca7f0557027c155c22b05570bc4155c13305573384155ca7905570aac1cfcb05073f175c1cfc2f3073f1e0c22b42c5855a0b1615e841884132a5c104ca7b04131194104c8a504131d54104ca7f04130b14104cacd04130964104ca8304132c6c104c7a104131064104c21304130ab4104c7cf04132a6c104c3a904131394104c4590413116c104c209073f0e1c1cfc301073f0e3c1cfc0bd073f251c1cfc777073f0bcc1cfcb05073f29e41cfc025073f0b6c1cfca8f073f241c1cfc2fd073f12c41cfc4b3073f04a41cfc26f08010aae3d082ab9aee0aae69a82ab81fe0aae61a82ab950a0aae06282ab86760aae13582ab83aa0aae03f82ab99760aae17d82ab86e20aae16e82ab9a8a0aae1e682ab9e620aae58d82ab9d760aae54b82ab84d20aae78e82ab95060aae6a682ab85560e7e15c839f875e0e7e112839f821e0e7e118839f95360e7e1ae839f928e0e7e1e5839f9c060e7e10b839f8a460e7e1fe839f86be0e7e230839f80160e7e6d6839f9dfa0e7e156839f8ee60e7e66a839f87a20e7e64a839f86de0e7e15f839f993a0e7e172839f885e0e7e65b839f9a820e7e668839f874e0e7e1b6839f87920e7e1eb839f827e0e7e69e839f85860e7e1d1839f9bf60e7e1e1839f9c260e7e09e839f87660e7e6fb839f9c1e0e7e716839f82da0e7e1cf84c783e2131e0f984c78906131e25884c7896a131e0a184c7951e131e71a813b88a604ee09d8118873f08ac1cfc0af073f02f41cfc125073f0bfc1cfc4b5073f120c1cf44c18852008225fc323097f058c0c344b1953612c620984b185fa12c625984b1871a1002224c6390893) (q (ReplayFast.packedGroup 6 0x826257831883e317a41f841db91de241a0dfcc350489069e54881a7868210720b6ca9702db24fc2464027950e009e58d8026820b0494082c1f10455035e1ee80d782da035e0df8e2a80a32a3c028ce3507f9009e54c802795fe009e0288027828a009e5438027952e009e54c80278f42009e54280278f62009e01380d783b6035e54880d7840e035e1be80d794fe035e20c80d7858a035e3e780d7861e035e10980d79506035e15980d784b2035e19b80d788b2035e22d80d78612035e04d80d78312035e53c80d782be035e004808680a3014420c4071950601c61458071815e01c6049807080a308dc028ca9100a32a1c028ca9700a32a64028c7a100a31ec4028c02700a329ec028c1db00a30ab4028c7cf00a30c3c028c46500a3014406bc0d7020b0354082c2b309ad035e15680d79506035e12c80d78412035e54280d78456035e1d480d788b2035e22d80d789ae035e09980d7887a035e08280d78566035e14580d794f2035e54680d78312035e06b81a782be069e16081a7834e092e2d2870880a3009c028ca8700a329ec028ca9700a30ab4028c23700a30c3c028ca9900a31e84028c20900a31edc028c06700a3229402842199506086612c8219950a0866142821981e6086622c821988b6086626b821980d60866184821985160866384821984320622028c7cf00a32a0c028c25900a30c3c028c2ad00a32a64028ca8500a3092c028c0a100a30414028c05104a711bc1d4424b9506092e12c824b870a092e1d4824b88b611ba11bca91046f2a5c11bc027046f29ec11bc1db046f29fc11bc34f046f254411bc419046f298411bc8a5082108660d3815e83b7076c10cca9915fd076e54381db804e076e0ed8219950608663e7841883b7076c10cca870433009c10cca7b04331e8410cca8504332a6410cc067043307a410cc2c50433082410cca8704331e8410cca970433106410cc7cf043322940fe4209817a135a0fec25903fb2a140fec1e903fb0ea40fec45b03fb11bc0fec051020907966bb81e581fe079600b81e586e2079616e81e59a8a07961e681e58776079654281e5818a079619d81e584d607960ea81e580fe079664e81e5997a079666a81e586de079617281e59a8207961da81e5879607961e881e5857e079621781e59c6a079665b81e599a207961b681e587ae079669e81e5875607961e481e5827e079616181e59bf6079670981e587ba079654781e5874607961b281e58786079625581e5827a079619681e59c56079a0edc02703b729ec0edc6fd03b72a5c0edca9903b70c2c0edca8d03b72a440edca7f03b72a1c0edca9703b713540edc98103b70e0c0edc95103b72a3c0edca7903b70edc0edc49103b70a040edc41903b722941e741cd929e073643182e6820b0ab4082c115020b0f8c05740279536009e01381058a422a62013c027020b2a5c082ca9b020b2a1c082c067020b2a64082cb03020b2a44082c7a1020b2a14082c3a9020b29ec082c383020b2294082c301020b1064082c2c5020b08c4082c3f1020b1ddc082ca83020b0964082c1e9020b0acc082c24f020b030c082c44f08b503de15980f7818611ba013ca9b004f2a64013ca91004f29e4013ca97004f2a1c013c067004f009c07bc7a101ef2a1407bc10501ef2a3407bc3a901ef139407bc4e701ef0b6c07bc25301ef29fc07bc02501ef2a3c07bca7b01ef229407bc90501ef08c407bc8bd01ef231407bc0f707e1042e45e810b918a045a082ca91020b218c1bf40279522009e54c802794f2009e04d8027950e009e26a80279302009e5478027876e009e1d480278f6e009e0208027844a009e1718027812a009e0138105951a041601c8105804a04160ed810583ca041608581048397120c0e5c12908a906c6199824a834b188c0774157950a055e6ba8157885a055e1e181cc80cf019c0abcaff1531019e54880679532019e54b806780ce055e4a8815794f6055e45283868243008410c411d94be104a06fc3db01bf07f406fc1bf1c4d033614e80cd823a033609080cd9c1a033671480cd873a03360e580cd854e03361c083728033006c00c40678752019e53d80678412019e54380679532019e54880678a4e019e54b80678a46019e54d806784d2019e3aa8067813e019e53f806784be019e77e80679e3a019e13180679b5e019e69a806781fe019e657806787be019e54180679a9e019e2288067888a019e14a80679976019e17d806780ce033606280cd867203360f480cd8676033667080cd88b2033622d80cd845603361b880cd9e62033609980cd85ba03361d280cd94f203366a280cd855603362e380cd8bae03361d780cd986a033621e80cd88d203360f180cd84d6033654680cd9c0603361dd80cd83aa033664e80cd996e033666b80cd86de033617280cd862603366a080cd87a203361d380cd857e033621780cd88ba033660480cd951e033671a80cd804203360a680cd863203361ad80cd86da03361eb80cd9a7a03361d180cd83ba03360ef80cd827a033609f80cd87660336161815a80cf0824033ca8700cf2a64033c52700cf2a5c033c52300cf2a6c033ca7b00cf0f7c033c25f00cf2a14033cd7500cf0694033c0df00cf18e4033cc3500cf019c066c159019b2a34066c209019b2a1c066cc09019b040c066c2c7019b0404066cdaf019b) (ReplayFast.packedGroup 6 0x6e291801b9e3a006e53d801b9536006e1d4801b87be006e548801b914a006e1f2801b94fe006e798801b850e006e020801b834e006e701801b951a006e69a801b9506006e12e801b88a2006e657801b9a9e006e0b6801b99c2006e61a801b803600c6547803182f200c6059803182d600c653c8031813600c60998031808a00c619b8031845600c622d8031847a00c60c68031847600c6165803197e600c66d780319812091200dc2690037009c00dc52300373c7400dca7b00372a6c00dc3a900370f7c00dca910037229400dc3e5003729fc00dcf3100370a1c00dc0410037069c00dca8d00372a0c00dc25d003705b400dc3b70037009400dc04f003702cc00dc09b003704cc00dc2e30037011400dc06900370b7c00dc095003700c400dc4e50037040400dc2c70037040c00dc01b052502ce54180b3804e02ce29180b3953602ce54880b385fa02ce0bc80b38b4a02ce13d80b3928e02ce38480b3963202ce1cc80b3950a02ce26b846c809f29e4027c027009f0104027ca7b009f2a44027c523009f2a6c027c8a5009f0ea4027c3e5009f29fc027c3df009f2a0c027c25d009f05b4027c067009f0edc027c459009f013c059cdaf01670b34059c2bd01670b2c059c7a10167092c059c30101672a14059c147016707a4059c15f01670864059c4c30167028407b404f94f6013e013804f9522013e291804f9536013e452804f8752013e1f2804f94fe013e020804f834e013e546804f88b2013e1db804f94f2013e61a804f9c06013e69a804f87be013e541804f84ba013e657804f82da013e180804f87f6013e10a804f928e013e230804f809e02ce05980f1950a03c614880f183d203c60cb80f182be03c626180f1851603c61cc80f18e1203c603580f18b4a0b02059cb19016703c4384404f9a9e013e670804f995e013e53f804f9506013e228804f852a013e65d804f85f6013e1b8804f85ba013e69a804f9a8a013e1d7804f804e013e548804f928e013e230804f99aa013e1b7804f8626013e1e8804f857e013e172804f9a82013e1d3804f88b2013e12e804f94f6013e452804f8a46013e54d804f80ce013e0a2804f84f6013e043804f8496013e17e804f8012013e15b804f82be013e1c5804f847a013e0d0804f808e013e0f4804f9812013e0a9804f82a2013e059804f809e0506050835681e31e84078cd4f01e33384078ca8301e31144078c29501e332ec078c2fb01e30dc4078c2dd01e33514078c3af01e33354078c36f01e30c4c078c3d101e30afc078c2e501e33504078c3a701e32a34078c45901e30edc078ca7901e330d4078ce0301e3009c078c25d01e3148c078ca9b01e301ac078c5a501e30504078c29b01e303c40bac09702eb02840bacc0902eb05440bac3ad02eb09fc0bac29102eb06240bac24f02eb0b5c0bac175032301cc129415199c2054614a81519976054617d815186e2054616e81519a8a05461ec8151875e05460f181518776054621781518926054675d81519aea05461e48151827e054616181519bf60546709815181ae054612f815197e605465fa8151895605460598151865a054621481519c5605460f3815186760dea0a0ca79028316940a0ce35028333840a0c45102830a540a0ccbb02830bec0a0c37102830b740a0cd4502830f640a0c3af0283078c0a0c3bb028310bc0a0c027028309740a0ca7b0283019c0a0c2c702830fd40a0cc09028314f40a0c45f0283099c0a0c1510411036e04180da808329ec020ca9100832294020c3a900830f94020c28100832a34020ce03008301040a0c63f065d010653f8041804e0106548804193020106547804188b201061db804189aa010653d80418a46010654d804187be0106541804184ba01062288041995e0106020814181360506099814185c60506022814189220506034814185be050604a8141806205060808141858e0506081801b86a6006e00d814185da0642020c02700832a44020c98100832a3c020c041028336bc0a0c2690283148c0a0cf1d02833cc40a0c28702832a6c0a0c16d028301740a0c129028325ec0a0c461028338d40a0ca7b02830f7c0a0c4210281010626a8041859601020a0cce102830a540a0ccbb02830bec0a0c37102830b740a0cd35028335140a0c3d90283353c0a0c3af0283078c0a0ccd502830dbc0a0c3130283002c0a0c2e5028335040a0c3a7028330d40a0c1d9028309ac0a0c1d5028332740a0ccb7028333440a0c36d02830f5c0a0cd3d02830e8c0a0c1df0283050414ec2bf053b10bc14ecc0904110a06013828194f60a0645282818a460a0654d828182b20ea20b2cc0902c9097e670825f950a097e122825f8f4236ba129c05f048108de11b8a9084970514125ca910497021c125c27b04970024125c1cd094508de16d8237864608de0228237831a08de0b58237883608de5488237935208de4d584a881b7049413240ad94f202b60ed80ad920a02b648380ad91d602b654f80ad8ace02b61f980ad815a036e2f180db8656036e06d8226842708040c6420999c2082614a82099976082666a820986de082617282099a8208261d3820983b20826135820983aa082664e8209996e0826668820986da08261eb82099a7a08261d1820983be082609f8209858608260ad82098766082609e8209807a08260ee8209818a))))) (q (q (q (ReplayFast.packedGroup 6 0xc66a7803188a200c61d780319e6200c614a803183c600c61438031997600c61dd803199aa00c61b7803185ca00c618980319a8200c61e88031874e00c615f803180d200c6547803190be00c601880ad9aee02b61e480ad827e02b660480ad858602b60ac80ad9bf602b654680ad9c0602b61e980ad9c2602d2018c0270063148c018ca910063006c018c721006329fc018ca7b00632a6c018c3a900630f7c018ca8300631be4018c8a5006300c4056c133015b1394056c4e7015b08dc056c225151900c63d68031986a00c653d8031804e00c62918031953600c64528031952200c60348031951e00c642f803183b600c67198031803600c639180319b5e00c61d4803187be00c66a780319a6a00c667080318dd200c66648031802e00c61b8803185ba00c66a28031875e00c63908031995e00c653f8031950600c62288031852a00c665d803199aa00c61b78031862600c61e88031857e00c617280319a8200c61d3803187b200c60f18031877600c613480319e3a00c67988031850e00c60b680318e4a00c638c80318dea00c637b80318df200c624980319d7600c6033803194f200c601880ad857202b670180ad928e02b64d480ad885e02b605980ad84d602b60ea80ad993a02b665b80ad99a202b61b680ad87ae02b669e80ad874602b60ef80ad815a036e09f80db827a036e16180db8766036e03c80db83ea036e22580db8236036e2b380db8a520fda034c02700d32a44034c01b00d31c8c034cdaf00d329ec034c52300d32a6c034c3a900d30f7c034cd4f00d334d4034cce100d31ba4034ccc900d3005c034c37100d30b74034cd4500d30ebc034c72100d332bc034ca7f00d32a0c034c45100d30a54034ccbb00d33354034c36f00d30c4c034c3d100d30afc034c2e500d33504034c3a700d30f64034c1e300d30eec034c26900d33c74034cf3100d30a1c034c8a500d301a406dcd7701b70f2406dc13f01b7302406dc2c301b7056406dcdfb01b72a3406dce0301b70f4c06dce1301b702d406dc9b1057102d624980b59d7602d648380b5920a02d631f80b5986a02d61b280b597e602d65fa80b58bce02d611380b5825602d646281e480d30edc034ca7b00d3009c034c52300d32a6c034c3a900d30f7c034ca8300d32a44034c01b00d31c84034ca7f00d31be4034c8a500d301a405ac133016b139405ac237016b056454640698f5a01a661a8069804e01a65488069803601a639180699b5e01a653d80698a4601a654d8069875201a61ef80699a9e01a669a806999c201a63748069999201a600b806986e201a616e80699a8a01a61d780698e4201a6657806994fe01a6541806988a201a614a8069997601a666a806986de01a6189806987a201a615f806985ca01a66a08069874e01a61ec806983c601a61dd806984d201a678e80699e6201a61438069914a01a60b6806984c601a639280698e3201a637a80698dee01a637c8069864601a624980699d7601a6033806994f201a60188069951a01a6701806988b201a6217806980d202d615c80b5928e02d64d480b5936202d60ed80b5816602d613580b583aa02d664e80b5996e02d666880b586da02d61eb80b59a7a02d61d180b583be02d609f80b5858602d66fd80b59c2602d606b80b5815a02d609e80b5876602d66fb80b59c1e02d671680b5877a02d670580b59be202d618180b585fe02d608c80b5801202d608d80b5884202d605a80db82ca036e0a680db8632036e0ab80db8f2a036e3c880db8f32036e0f480db867a036e18b80db832e036e47580db82c20e2205aca9b016b306c05ac4e1016b10a405ac78f016b1e5c05ac12b094102b653c80ad94f602b667080ad80ce02b601e80ad83ba02b606280ad863202b60a680ad82ca02b60e980ac816729e4059ca9b01670cec059c1d90167306c059c267016706b4059c78f01671e5c059c0b5016714ac059c4cf062d01a606d8a7e809f3064027c4e10871010622183b2806329e4018c8a50063148c018ca9b00632a44018c34100630d24018c94f00630734018c19500630bac018c1db0881006e000801b99c2006e53d801b804e006e548801b8a46006e54d801b914a006e1d4801b87ca006e657801b94fe006e1ef801b9506006e228801b852a006e65d801b85f6006e1b8801b85ba006e1ec801b84ba006e6a7801b82da006e78e801b84d2006e033801b9a6a006e6a2801b875e006e0f1801b8082006e0d3801b951a006e701801b9e62006e143801b803600c63db80318f5a00c631780318c7e00c658780319b5e00c654280319aee00c660d8031921600c6482803184fa00c61dd8031852200c61e58031867600c6432803190be00c61e88031951e00c671a8031857e00c6012803188b200c621780318062013e4a3804f88c2013e66a804f86de013e172804f9a82013e1d3804f8792013e09f804f8586013e027806982b601a61d98069827a01a61e18069874601a669e806987ae01a61b6806999a201a665b8069993a01a60ea8069839201a60b2806980d2025604d809582660cda034c8ef00d31084034c26700d306b4034c11b00d314ac034c53500d314c4034c22700d32a7c034c3e900d31b34034c5430e11013e541804f950a013e0f4804f824a013e222804f8056013e07082b28063102c018ca5f0641006e134801b804e) (ReplayFast.packedGroup 6 0x636238811882eb04540bac4b500a104ee0f5813b83da04ea0b0c2fb02e9005e00b816080ff01fc65d4179852a32ea0b9c173063105d60dc82dc82c30dc416e4157836e0b920a9c36f05c905360e481d4828f29f40a3c3d501e505060f78a9a827f0e7c541413d87ca2a5a095c1f114f5046e0e68a90806b10ec5434019806a0062033c32306f1006e53d801b8236006e548801b8e46006e08d801b8036019e541806780ce04ae3e7812b82561062033ca9100cf046c033c72300cf0ea4033ca9900cf2a6c033c52100cf006c033ca8300cf2a5c033c8a500cf0e3c033c12b00cf019c09ec419027b1ddc1f840f1951a03c670180f185fe08a203ec3330c1d006e00d807d84b601f61d4807d84b201f653f807d82d22a4200dc01b00fb2bfc54c4023860e008e03e802280372a6400dca9700370ea400dc01b01e32a44078c48701e305a4078c16b01e329fc078c12d01e303c409ec323027b26c410940f1875203c6078813d953604f6548813d82d204f653f813d823604f654b813d914a04f6118813d960604f6095813d80ce04f620c813d858a04f6593813d8ef604f619f81fc81e32a5c078c06701e30504078c09b01e329e4078c14701e315d41f34005995e001614a80059976001617d800586e2001616e80059a8a001664e8005996e001666b800586de001617280059a8200161da800599a200161b6800587ae001669e8005875600160f0800587a2001615f800594fe00160108005829a0016144800583be001609f8005858600166fd80059c26001607f800583c600161dd8005885e00161e1800583f6001609e800585fe00161d98005822a00166fb800580c2001600280f0828f006c0a3ca7f028f04b40a3c141028f026c0a3ca79028f025c0a3c11b028f2a5c0a3c3a9028f019c0a3c3df028f22940a3c487028f0f9c0a3c16b028f15e40a3c187028f0c8c0a3c479028f0b140a3c7c703f905060a081478752051e0b48a908283046c0a0c01b028329fc0a0c12d028308ac0a0c30f02832a5c0a0c12b0283019c0a0c8a5028310640a0c4bf0283011c1f3412b953204ae1d4812b803604ae033812b8a4e04ae548812b94f604ae54b812b82d204ae452812b94fe04ae15c812b825a04ae0d7812b808e0fd208dca7b02372a1c08dc11b0257149c54c411b8752046e095811b950e046e1d4811b8036046e53f811b825a046e131811a80ef29ec03bc07702830fd40a0c89b066504ae0b48a9082372a5c08dc01b023729fc08dc1d10237019c08dc49902370fd408dc2ef057101a603482e0822f384c08bc21f1c0503b607f80ed877203b61dd80ed852a03b665d80ed85f603b60de80ed84d603b60ea80ed993a03b665b80ed99ae03b60dc80ed85ba03b66a280ed875e03b61e580ed87a203b615f80ed99a203b60db80ed85ca03b66a080ed874e03b61e480ed827e03b616180ed9bf603b61e980ed94f203b624980ed918a03b645e80ed81da045e0108117829a045e18c811786d6045e0da811787ae045e69e81178746045e1e18117827a045e1d981179bee045e0308117838a045e0dd81178366045e06f8117835a045e13381178e32045e08b811b8a56046e298811b93c60aea078c1c501e3045c078c0df053103861e882be81bf129c53c40279522009e431841c8037009c00dc01b01bf2a5c06fc527153101e624b807881bb35dc06eca8501bb0ca406ec1d501bb01fc06eccbb01bb0bec06ec37101bb0b7406ec3d901bb0ee406ec3bb01bb380c06ecc9d01bb32dc06eccd701bb0dbc06ec2e501bb351c06ec3af01bb0f2c06ec3d101bb0afc06ec42f01bb350406ec3a701bb0f2406ec13f01bb0b0c06ecdfb01bb384c06ec0d701bb031406ec02101bb2a3406ec49301bb3aec06ec14d01bb0d9406ec31901bb332406ec19d198d036e6bb80db995e036e54280db818a036e19d80db84d6036e0ea80db80fe036e65d80db85f6036e1b880db85ba036e6a280db8042036e0a680db838e036e65b80db99ae036e1b780db85ca036e6a080db876a036e1e580db87a2036e15f80db874e036e1e480db827e036e16180db9bf6036e70980db81fe036e1e680db8776036e54780db9c6a0372066ca83019b057c066c4cb0231006e013801b8506006e00d8a98816b338405ac03d016b077405ac0c5081d02ce6fd80b39c2602ce06b80b3890602ce0a180b39bee02ce22980b39c1e02ce08c80b39c5a02ce18183a0815b3aac056cead015b23cc056c8ed153d01a6095806597e601965fa8065881a01962f381168063088c018400b802e002e1b8800b85ba002e6a2800b875e002e1e5800b87a2002e15f800b8676002e135800b83aa002e03f800b9976002e66a800b86de002e172800b9a82002e1d3800b8792002e09f800b8586002e6fd800b9c26002e010800b829a002e0e3800b996e002e668800b86da002e1eb800b9a7a002e1d1800b8786002e09e800b8766002e6fb800b9c1e002e716800b81be002e07f800b8772002e0058065885e019606b80658842019603280cc8063165c384401b8002006e670801b803600c63748031999200c600b803186e200c616e803187b200c60138031952200c63908031995e00c653f80318e4600c66d7803194f600c645280318a4600c654d80319e3a00c613480319a6a00c66a28031875200c61ef80319506)) (q (ReplayFast.packedGroup 6 0x380c050ca8d014305b4050cdaf0143353c050cd3501430e5c050cce10143005c050cd4501430ebc050c451014305e4050ccd50143054c050cd4101430e9c050c1e101430384050cc090143116c050cb1901431eb4050c011014330d4050c151151d020e03180839b5e020e6a780839a6a020e0048083825a020e1cb808399c2020e00b80839a8a020e1d780839506020e228808382f2020e66a808382a6020e6a08083874e020e0f0808381c2020e54380838036020e54c808384b2020e0a280838266020e53c80838436020e548808394f6020e2268083914a020e158808385ee020e60480839e3a020e106808388b6020e1d4808383fe020e16a8083861a020e0b78083804e020e0d080838312020e54680839c06020e10b80838816020e49f8083928e020e11680838e12020e3d6808380d6020e2d280839e62020e17a8083986a020e0778083951e020e1848083884a020e09f80839536020e0a8828680cf0a6c033c18300cf2c64384400980122a42020c4d505e9002654c800994f60026452800995060026031800982c600261c3800992a2002603380098562002600d800985ee002622c8009875200262268009844a0026546800981ee00260878009928e00261168009885a002665780098f5a0026798800985ea002661a800980820022033c067010726c407440419532010622680418752010653d804186c601064528041821e01061c38041928e01061168041844a0106546804192a201060b1804188b201060318041950e0106541804184b2010602080838542020e14f808380e2020e0088083951e020e212808382be020e1328083848e020e15a8083808e020e235808387ea020e05b80838536020e2eb808386d2020e3848083844e020e516808384f60c5a020ca9900831134020c3a9008308c4020c3010083116c020c45900832a0c020c25900830104041c42501072a3c041c11d05f90106541804182be01061c58041848e01060238041808a01061fa804185e601060508a788013018c004ca8300132a6c004c00900830c8c0db401185fa00464c58086801329ec004c8a500132a64004c2b10013006c004c2f70013009c004ce030013018c004cdaf001334d4004ca8300131144004c17900133354004c16100133514004c0ff0013353c004c3af0013078c004c3bb00133384004c15300133504004c3a700130784004c0e1001310bc004ca8d00133bf4004c44d00133c74004c45b00131164004c3a900132a1c004c259001307fc004ca9b00130d74004c035001306dc004c29f00130d7c004c10300130404004c1cf00133024004cebb0013031c004c40100133274004ccb700133344004c423001334f4004c3a30013077c004c43500130104004c0090023020c008c42500230244008c1c70023120c008ca8f0023082c008c93f0023050c008c0d9002311cc008c8c50023021c008c42900230c94008c4690021021e2d28087810e1c22020c06300832a1c020ca9900832a0c020c25900832a6c020c03500833aec020c1b70083073c020c1010083040c020c29f008329ec020c8a500830ac4020c01b00830bdc020c0270083380c020ca8d00833bf4020c45b00831164020c44d00830ea4020cdaf0083057c020c0cd0083251c020c23d0083072c020c0470083010c020c143008304a4020c85f00832a0c020c15f00830964020cd4f008334d4020ca8f00830104058c09f0163025c058c21101630354058c3f3016312d4058c1a101630934058c0ab01630cc4058c47101630704058c36101630464058c351016300f4058c3bf01630a3c058c19f016101066fd80419c26010612c80419a6a01061158041866e0106020813a82532a6c094c2590253006c094c90702530c74094c135025304a40b8c44502e309bc0b8c097033904d654d8135831a0872038ca7900e30094038c071026b05c454740f7950e03de12c80f7803603de0e880f784ca03de21382f4819b2a0c066c1c7019b102c066c1eb073501c612c8071813601c60228071845601c6119824680c72a0c031ca7b00c72294031ca9900c701c4031c7a100c72a14031c4c300c703dc031c12500c704d4031c0cd00c72c6c03140cd950603360af80cd83d2033612c80cd819a074e0d081d386020ea207bca8301ef0cdc07bc02b01ef027c07bc16301ef018c07bc06707e902862eb835880e32a44038ca7b00e32294038ca9900e30ac4038c0a100e31e84038ca8300e31c8c038ca8500e3018c038c1e900e3006c038ca9900e304d4038c25900e3116c038c07105e9028653d80a19506028612c80a1914a028654c80a18f42028654280a1866e02860f480a1813e028605080f7875203de22680f782c603de1fa80f780ce03de03180f6815f02bc10641cd913e05620e4c2f5039308340e4c4b9027d071e20581c7842e071e10e8320838b0fac0d0417581e205d20ddc49900ed06e669a81b9824a06e609a81b982de06e605981b9992606e605a836080ef29ec03bc07703732c1423b41b7950e06de00d81b784ae06de14f82d4818f0cec063c1bd018f306c063cc19018f031c255407780ee0c120dac047048d06ce2f781b38ace0bca0d3c485152d018e148806281bb006c06ec1ff01bb34d406eca9b01bb0374143419d8966100a03bc5c700ed06561c9841e832312cc0c8c003045d) (q (ReplayFast.packedGroup 6 0xce26e803389be00ce0e48033953600ce0ac80339c0600ce6d780339a6a00ce1cb803399c200ce00b80339a8a00ce07f80339a9e00ce1d7803383c600ce1dd803388a200ce16a803382fe00ce657803382f200ce66a803382a600ce6a08033874e00ce0f0803381c200ce217803388b600ce106803382de00ce0c48033885200ce1288033816e00ce798803383fe00ce78e8033850e00ce0e78033981200ce0638033820200ce0818033951e00ce71a803380da00ce2628033898600ce1708033822a00ce0548033872200ce09180338066017e252805f8606017e0a6805f835a017e219805f9bf2017e64e805f82e6017e709805f996e02e2007ca87001f006c007c193001f003c0334007914a001e5468007929e001e43180078aee001e003805f920e017e1f7805f845a017e03a805f8ff6017e1f9805f844e017e067805f81a2105a002c009000b2a64002cf31000b1134002cf1d000b137c002c4dd000b116c002c459000b0ea4002c063000b36bc002ca87000b2a0c002c451000b0964002cd4f000b29ec002c8a5000b006c002c1ff000b34d4002ca91000b0e5c002c099000b3384002c071000b3024002c00500bf056402fc13d00bf2a3402fce0300bf32bc02fc08300bf00ac02fc05f00e701cc042c287010b29e4042c025010b0b6c042ca8f010b2414042c48b010b22f4042c8c5010b30d4042c06504bd020e65780839812020e00d808383fe020e69a808384ee020e14f8083856a020e14380838856020e11980838486020e115808397e6020e07381be80e729ec039c8a500e70ea4039ca9900e71134039c06300e72a1c039ca8300e70024039ca9100e70e5c039c00500e70564039ca8d00e705b4039c45900e71374039c09900e70964039c01b00e700ac039c30d00e7017c039c06d00e72604041406d953201b6798806d803601b60ff806d889a01b678e806d850e01b6031806d952201b6541806d9b5e01b66a7806d9a6a01b61cb806d99c201b600b806d9a8a01b61d7806d88a201b61d4806d94f601b6452806d827a01b6657806d82f201b666a806d82a601b66a0806d874e01b60f0806d81c201b60ac806d9c0601b6546806d88b601b6604806d951e01b63d6806d986a054202fc45b00bf116402fca8300bf096402fc4bb00bf12e402fc50b00bf141c02fc15f00bf0e2c02fc1a100bf02c402fc1eb00bf0d5c02fc11900bf101c02fc0730261001654c800588b6001654180059812001606380059d76001653d8005914a00160318005801200161d48005889a001622c800589ba001654380059522001604c800599c2001677e80059e62001678e80059b5e0016228800584b2001600d800583fe001669a8005953600161ae8005836e001625e80058976001614f8005897200161af8005864600166ba800585c200160af8005816200162228005845600161ab8005823200160f68005825e00162398005896a00161c580058156001602f800580da00160398005828200160428005871a001608d80058906001617e8005951a00167018005828600165478005804a00161208005808e00160c28005808a00161f980058b8e001622480058bae00160d18005986a001620080048163025c058c211016102de45280b7951a02de4a780b790c602de24080b78aee02de20580b7920e02de1f780b7842e02de07280b781f202de3fd80b7836202de1b483f280e3353c038cd3500e32a64038ca7b00e32a0c038c06300e32a1c038c00900e32a44038c39700e32294038c3a900e31134038c45900e31374038c09900e33384038c01700e33514038c3af00e33cc4038cf1d00e3116c038cdaf00e31144038c25900e3006c038c1ff00e3064c038c04d00e300d4038c18300e3003c038cd7500e32a6c038c28700e3009c038c20700e30f2c038c13d00e32a34038ce0300e30384038ccaf00e301c405bc179016f335405bcb19016f1eb405bc153016f004405bcc35016f350405bca8f016f0e9c05bcc0902a102665488099950e026612c809980360266047809982d202660e8809985aa02660db8099953602660ac8099951a0266215809984ca02661198099813202de11580b781c6070a004c06300132a1c004ca8300130964004ca990013006c004c009016f2a1405bc04d016f028c05bc1e9016f0a4405bc2b3016f02f405bc0d5016f030c05bc22b016f05bc05bc45b0163062408a408396320042004ca9900131134004c3a9001329ec004ca9100130024041c951034d002654c800988b60026541800980c600265438009803600260048083825a020e548808394f6020e2268083914a020e6048083818e020e75d80839e3a020e1d480839b5e020e69a8083872e020e6708083802e020e6a2808381fe020e6a78083875e020e0f180838776020e228808383fe020e657808382f2020e66a808382a6020e6a08083874e020e0f0808381c2020e04180b1853e02c614880b1953602c66ba80b1892602c60ac80b1879202c654680b19c0602c621a80b1885e02c679880b1850e02c63d680b1986a02c620080b1848a02c664e80b197e602c65fa80b1895602c620680b1996e02c62f380b1807a02c61b080b180a202c608580d8814329ec050c8a501432a64050c44d01430ea4050c06301432a0c050c12d014304cc050ca7901432a44050c1590143) (ReplayFast.packedGroup 6 0x136002804d9522013653d804d914a01361c3804d928e0136193804d92a20136657804d82f20136226804d87520136087804d885a013666a804d82c201366a2804d81fe01361a6804d951e0136003804d88b601360b1804d87be0136112804d953601360e5804d80120136604804d837a0136256804d993a013665b804d99a201360ab804d9a8201361da804d83c601363d0804d9b5e01361dd804d9d760136546804d804a0136701804d803601360ff804d86ba013678e804d871e0136131804d9dfa0136026805f813e017e04b805f81ce017e1fa805f87e2017e61a805f8296017e3c1805f99c2017e6a6805f8846017e1d3805f9a7a017e0f0805f8746017e070805f9e62017e0ef805f816a017e217805f86be017e21a805f86c2017e0088142809b34d4026ca99009b1164026c005009b2a44026ca7b009b2294026c387009b251c026c327009b2544026ccaf009b05e4026c44d009b0ea4026c10f009b10b4026ccd5009b0584026cd45009b03fc026c34d009b2a3c026c007009b116c026c163009b0f7c026c225009b2a6c026c1cb009b08b4026c009009b3024026c1bd009b12b4026cc9d009b32dc026ccd1009b055c026cd41009b0ed4026c1e3009b1e84026cdaf009b0eec026ca8d009b0094026c1b3009b0a8c026cf1d009b0e3c026c263009b3bf4026c01b009b08ac026c4db009b00cc026cd4d009b013402fc2d500bf004c02fc18f00bf061c02fc2a100bf055402fc04700bf080402fc40900bf0fd402fc86500bf216402fc9b100bf269c02fc5e900bf0da402fc12700bf2a7c02fc61f00bf105c02fc0fd00bf03ec485404d84c60136115804d80360136547804d876e0136657804d981201360de804d895a013664e804d996e013675d804d82020136546804d9c0601360ff804d86ba013654d804d9a6a01360e7804d83a2013615a804d99c201361b3804d84da0136211804d8f5a0136025804d9a7a0136798804d85ea013661a804d875601361af804d884a01360f0804d82860136070804d885e01361d1804d83be013605a804d886a01361b0804d802201360fb804d806e013608c804d81de0136045804d83161252008ce03002337ec008ce130023035c008cdf7002100ce3c18033847e00ce0da82f2801334d4004ccaf001305e4004ccd500130584004cd450013380c004c01b001307fc004c35d00132a6c004cf1d0013098c004cefd001303fc004c7a1001336bc004c03500130b3c004c08f001309cc004cd4d0013073c004c1d700133384004cd7500130ebc004c15300130ee4004c3cb00133504004c7ad00130eec004c0e100130e9c004cf31001330d4004c42f00130f24004c35f001310d4004c1430013008c004c40100133274004ccb7001300f4004c36100133aec0044023981206f2004cdf70013380c004cdfb0013384c004c0d700132a34004ce3500132a3c004c0090047025c008c4b502e90026115800981ea002601b8009896a008a003c7a1150d001653d8005914a001654c80058036001654180059a9e001612c800588a200160318005950e00166d78005801200160028007950a001e02680078146001e0f48007812a001e25e8007898a001e26180078522001e08180078202001e191800783a2001e53c80079536001e1d48007889a001e22c800788b6001e01580079812001e548800799c2001e78e8007827a001e0b6800782b2001e0af800785c2001e7988007828a001e6578007832e001e0c4800781ba001e10b8007822a001e61a80078816001e0018007866a001e2d18007928e001e13c80078732001e4d68708800b353c002cd35000b0014003c12d000f0e5c003cce1000f005c003cd45000f0ebc003ca7b000f2a0c003c259000f018c003c133000f29e4003c145000f2a64003c44d000f086c003c125000f0024003cf31000f3c74003c4df000f1374003c45b000f1164003c3a9000f083c003cdaf000f2a1c003c451000f2294003c01b000f07fc003ca91000f003c003cc09000f3aec003c011000f0a84003c277000f0a7c003cd75000f2a6c003c287000f0f2c003c16d000f04f4003c159000f0384003c007006732bc019ce03006705e4019ccd50067054c019cd4100670e9c019c3c9006710d4019cdfb0067384c019c03300bf217c02fc98100bf122c02fc0d900bf22f402fc8c500bf076c02fc0a100bf30d402fc06500bf1c9407640339aea00ce1cb803382f200ce66a803382a600ce6a08033874e00ce1e48033886a00ce00b80339a8a00ce07f8033875e00ce0f18033877600ce1e5803381c200ce2178033818e00ce54780339c6a00ce0ad803386c200ce01e8033996e00ce64e8033880200ce0a68033986a00ce25b803381d600ce010803382ca00ce255803381be00ce03d803383f209e2008ca9100230014008c12d002304cc008ca7900230834008c00900232a64008c4df00231374008c44d00230ea4008c06300232a1c008ca8300230964008ca7b00232294008c01b00230b54008c30d00230724008c16f00232a6c008c1a1002305b4008c2170023102c008c947002308b4008c03300232604008403394f600ce4528033875200ce54c8033889a00ce541803384b200ce0318033800a00ce099803394f200ce0968033828a00ce10d8033950e00ce5488033801e00ce00d80338012)))) (q (q (ReplayFast.packedGroup 6 0x91c005c049001700dc005c155001706a4005c4090017080c005c5e500170074005c10b00170c6c005c2d10017044c005c2e9001708e4005c0290017034c005c00d00310026548800994f6002600280098752002654c8009889a002621e80099c0600263d080099b5e00261ef800995360026543800984c6002613980099aea002669a800981fe002601a80099a9a00261dc80098776002622c8009914a00261c38009928e0026193800992a20026657800982f200260878009885a002666a800982c200266a28009875e00261e5800981c20026217800980360026047800999c200260a980099a8200261d380098792002621a80099bf60026709800981ae002677e80098396002678e800983fe00261ae8009856200260038009862a00264c0800983060026798800986be00260a18009845a00263848009828a00263d6800985fa00260c98009854a00261508009859e00260eb8009839e002622d800990be0026043800983ea00260898009931e00260888009931a002671580098012002e1ff800b863e002e2a3800b9002002e2a6800b917a01f2004cc3500132a6c004ca7b00130014004c34d00132294004cd350013008c004c40100133274004ccb7001300f4004c361001337dc004c0090017027c005c3f5001704ac005c56f0017380c005ce0f00172a6c005ca8d00170024005c09700170d14005c4b500172a7c005c11f00170be4005cdf10017382c005cebb06950026115800981ea002626d8009806e002620b8009896a00260a380099d7603c2003ca99000f2a3c003ca7b000f0014003c0070013098c004c3b700133bf4004ca9100130d34004c8a50013006c004c1ff001334d4004c0ff00130ea4004c44d00131164004c45b0013058c004c38700130e3c004c3df0013043c004c22500133c74004c9510013251c004ca9b00130d74004ca8d0013380c004ccaf001310b4004c3270013072c004c025001305e4004ccd500130584004cd45001308b4004c7a1001336bc004c00900170514005c133001704b4005c1250017086c005cce10017003c005c15300173504005cc0900173aec005c3b5001706f4005c4ad0017078c005cc9d00170eec005ccb700173344005c423001734f4005c3ab00170784005c0e1001710bc005c04d00171e0c005c76b00171ddc005cd4d00170e8c005c1df001710d4005c0130017083c005c4bd00171eb4005c41700173cc4005cd75001700f4005cc3500170d7c005c3610017050c005c011001702cc005c053001702fc005ceab001710a4005c0ef00171434005c00b006301ac018c30d0063017438440139522004e11280139c06004e54c8013951e004e00380138f42004e6d780139a6a004e1938013995e004e0bc8013821e004e216801399aa004e0b080139a8a004e096801399c2004e0a980139a82004e1da8013869a004e6048013837a004e2568013993a004e65b801399a2004e21180139a7a004e1d5801383c2004e0708013871e004e5468013804a004e02680138f06004e6a680138746004e0ef8013886a004e6fd80139c26004e3be80138eee004e07f801383c6004e1dd8013885e004e75d80138366004e08080138206004e092801387be004e54d80138396004e00d801383fe004e1ae80139e3a004e180801384c6004e1db80139c6a004e77e80138082004e798801385ea004e1af8013884a004e0a180138722004e18180139bea004e70780138062004e009805f807a017e1b0805f8166017e6f8805f864a017e705805f8bae017e09c805f87ea017e0a7845e806334d4018c12d00633384018c42d00633344018c423006334f4018c3a300633aec018cc0900630494018c145006308b4018ca8f00630094018ca9b0063006c018c32300630ad4018c709006300c402fc7ad00bf087402fc59d00bf30d402fc12700bf02b40dc404d85e6013658283f080130014004ca7b00132a44004ca9900132a3c004c00700131e84004cdaf00132294004c3870013251c004c44d00130ea4004c10f001308b4004cd3500131164004c32700132544004ccaf001305e4004c42d00133354004c16100133514004c22500132a34004c02500130f7c004ca9b0013072c004ce030013006c004c1ff00130d74004c2a300133c74004c38f0013058c004c45b0013098c004c3b700133bf4004c34d001303fc004c009009b040c026c101009b3024026cebb009b06f4026c4ad009b3274026ccb7009b3344026c157009b3504026c3b5009b078c026c3bb009b013402fc20f00bf12f402fc4b900bf3cc402fcd7500bf0d7c02fc3cb00bf050c02fc0e100bf10bc02fc05f00c7027c031c09700c70fd4031c3f100c7052c031c78300c73384031cd4d00c700f4031c3a700c70d84031c3c900c710d4008405f9aea017e6d7805f951e017e546805f804a017e131805f8036017e69a805f8456017e26d805f8066017e6a6805f874e017e1e4805f886a017e02f806386c2018e01e806399c2018e0e8806380de018e0a5806385aa018e1fa80638542018e3d6806386d2018e0d2841680bf380c02fcdfb00bf384c02fca8d00bf38d402fca8f00bf37dc02fc01100bf383c02fc1f700bf046402fc0b300bf0c0c02fc32500bf37c402fc5d700bf382c02fc3f500bf04e402fc04700bf053c123404d9a6a013654c804d88b2) (q (ReplayFast.packedGroup 6 0x1840234005803a0012008c0110009005e0028017809a005a014c029000901ce026849a80e30134200406f81960012036c279000901ae110800480cf2324002406391820012030c8cd0009017e2e8800480bb2c3c002405b8b9a001202cc7bb0009000600080a480a70004083404f80020fe201ac019150d00c60188035950a00d2026c0011865001653e800195320006002800080870a44021404b82a6012e138815680932a1c024c2970093148c16a4035952200d60268035951a00d60278035950600d6024803594fe00d601b8035803200d6543803583a200d61d48035809600d6029803584ea00d601a8a9a80a70134029ca8d00a7013c029ca8300a70064029ca8700a72a64029c3a900a702ec53d404f9532013e22c804f8032013e543804f8092013e53f804f83a2013e096804f83d2013e148804f8016013e009801a809b012c026ca97009b1c14026c6fb004d012e54c844c809329ec024c04900970ea40b4404995321132023c8a50939004e3d380138f5a004a021c01905a500fe482803f81f2241a00ac0930029002e0058a7e807b06541ca4023804600de00c803784c62a1a01ac3df14f500ce02d805480631e8c018c79f002500565478015813a00561608015802a00c61a3803186a600c61aa8a9c805f2a3c017ce3500f100ae69a80008053306c014c47f183100965418025852200aa011ca870047074416a401d8b8a0dda00dc1991509005e0de80178802005e03f801799aa005e0a980179a82005e1d380178792005e21a8017993a005e65b801799a2005e21180179a7a005e1d180178786005e1b080179bee005e00b801b9a8a006e1d7801b8796006e070801b81fe006e1e6801b8776006e6fd801b87a6006e007801b81ae006e078801b80c2006e064812080331edc00cc7b10027001453e4011891e2a12007cdfb022d0036472800d91c20036102800d85522a6a005c25904c900261438268800f33540b04005953200160028007952e1132002c005000f29fc003ca91000f2544003ca7b000f2a64003c8a5070d001600d800594f600160038005950a00161d48005800a002654c8009889a00261ef80099536002625e8009871e00264528009821e002618080099e3a00261c3800982c6002622d800988b2002654880099dfa002621e800992a200264a38009839600265468009995e00262308009864e002615880098012002e131800b852e002e19f800b86ce002e136800b8966002e025800b8826002e485800b8016003616c800d82060036080800d85ea0036048800d807e0036023800d80860036235800d820a0036223800d82320036106800d887e003606082b280172a34005ca8f00170094005c01b00172a14005ca9b001712f4005c29700170d9c005c45b00170cfc005cebb001712d4005c26d0017251c005c4610017380c005c4590017072c005c951001707fc005c35d00171134005cf1d00170d34005c8a5001734d4005c1d100173384005c00b001b36bc006c04d001b3024006c783001b3cc4006cd4d001b0d7c006c143001b036c006cc35001b2304006c8c900ed002e0e7800b8036002e131800b9536002e542800b852e002e4a8800b88b6002e22c800b914a002e164800b8016003604f800d84360036108800d87ce003601781b48017006c005ca8500172a6c005c4bd00170bd4005c0910017012c005ca8d00170414005c1190017022c005c0890017002c006c23d001b0904006c059015d002e012800b808e002e021800b84c2002e142800b88ea002e1e2849480132a64004c2b1001335dc004cd35001303fc004c17900133354004c16100133514004c3cd0013380c004ca8500132a6c004c4bd0013006c004c1ff00130d74004c0c500130cec004ca87001336b4004c72300130eec004c7b700131064004cf3100130bd4004cc3500130ab4004c3e100131dec004c35f00131004004c33f00133534004c14300133274004c4b300130ebc004ccb700133aec004c41300130f2c004ccd100132a3c004c0e10013055c004c431001310bc004cd4100133384004c3a70013108c004c3c9001334f4004c43500130e8c004c4050021001e5488007800e002642f80099dfa002653d8009800a00261a68009914a002654c8009803600260ff80099a6a00261d48009889a002622c800988b600260b18009870e002608780098546002678e8009887a00261ef8009871e00264a88009928e002654680099c06002654d800986ba00266578009885a0026193800983960026004800b8f42002e543800b9b5e002e131800b8916002e06c800b8206002e080800b986a002e45e800b918a002e604800b9d76002e100800b9e62002e0dd800b809e002e192800b88ee002e1af800b94f2002e04f800b8286002e099800b8456002e0d7800b830e002e019800b99c2002e0e7847c801329ec004c3a900130014004ca9900131134004c3df00132a6c004ca91001310f4004ca8d00132294004c3870013251c004c95100130a8c004c10f0013058c004c4590013001c004c85f0013006c004c2b100132604004c22d00131e84004c31500132a1c004c08f0013098c004c0350013064c004c2730013060c004c2a100130bf4004c70900131eb4004c14500130024005ca7900170094005c09b00170114005c22b0017136c005c0f30017) (ReplayFast.packedGroup 5 0x29fc01b40158032005603d8030802301f42794005808e0142000c03100030064000ca9100032a64000c07d000329ec000c18100030004002c3df000b2a6c002c013000b2a14002c049000b2a64002c45b000b00c4002c2b5000b0004002c07d000b29ec002c38f000b0f7c002ca9b000b2a64002ca85000b12f4002c367000b2294002c011000b017c002c005002b064400ac063121500460188011856a0046452801180220056031801580ce11da008ca850023013c008c90b002312cc008c3c7002307cc008400180620006548800180b200060c0800194f6000645280019532000603e800195060006009800180ba0006542800180ee00061918001800200560e68015804e0056035801580822a6a000c031000329fc000ca8300032a44000c18100032a64000ca85000301dc000c1d700030c8c000c291000307a4000ca7b00030074000ca8f00032294000c023000301f4000c001002b04cc00ac17b002b05f400ac16f002b29e400ac1a1002b062400ac251002b016c00ac217002b00ec00ac40b002b014c00ac947002b24fc00ac10d002b052400ac2af002b005400fc391003f023400fc241003f00f422d4015806200565428015852200560f480158102005603c8015851a00560d580158762005602a8084800300c4000ca91000329ec000c01d00032a3c000ca7f00032a64000ca8d00031164000c1cf0003075c000ca8300032a14000c291000307a4000c18100032294000c33700030094000c05700030acc000c28b0003007c000c039000300b4000c05300030424000c0a70003000400ac2df002b011400ac087002b05dc00ac15d002b057c00ac2ed002b0054019c3530065021e03e8087847a0712042c031010b2a14042c4bd010b0a5c042c523010b29fc042c1e9010b0cdc042c3ed010b0044042c145010b0e64042c04f010b1c24042c249008312f40204083803236ba018c019150d008e53f80238062008e0118083810602160098a84810729fc041c1d1010701f4041c29701070214041ca9b01072a0c041408584ba01da041ca7b01070f7c1d4407f83c2038203eca99089901ee139807b95a601ee12a8a86800b0a8c002400d95320036006844c80d70924188400d94f600361d4800d80320036009800d950a0036035800d95360036543800d952e003654c800d897a0036291800d80c60036452800d86020036006890a80f3109403cc4c305e901ae54b806b94f601ae452806a809f0174027403584ae00d203bc01900ef0a4416a4075889a2a5a032c3d300cb10bc032c4151bf101860328a7a809b254454840479d5a011e75580478782011e2498a9a803b))) (q (ReplayFast.packedGroup 4 0xc002c8a514f5000e1d480038022000e0188003806e000e01c8003807a000e5488003929e000e7018003951a000e4a38003927e000e2308003995e000e53d80038002000e00e80038a46000e05d8003920a000e01f8003920e000e54d80039e62000e54180039a9e000e033800380da000e47380038012000e22880038522000e030800380060016014800582f200160118005800e001666a8005993a00161ec8005996e0016025800599a200166a38005875e0016013800580b2001669a800588b200160f480059a8200161d38005803e0016032800598120016010800580e600160cd80059a7a00161d18005800a002e670800b83a2002e096800b8026002e00d800a800b020c002c019000b003c002c0d7000b34d4002c493000b3aec002c1dd000b02e4002c361000b0c0c002c2ff000b00bc002c00500830e44020c3570083045402b403d806200f65488234807700d453d403980660ea201bc037007329ec01cc035075100de4a88a90806b2294019c07d057100b601a8166804f020c013c1e3077500960de807080470cec038401f810601fa00cc08308f50056041813680233c7403e40018032000600f800180020046008801580262a12008c03100232a64008ca7f00230054008c04300232a6c008c0111505007e4528a7a8033) (q (ReplayFast.packedGroup 3 0x2ec001ca8300071144001c1790007001c001ccd500070034001c00300133024004c00b00133274004ccb70013012c004cd4700130f64004cd4f00130ebc004c0270013148c004ca9b0013124c004c29100133cc4004c009001f05ac007c863001f217c007ce35001f2a3c007cebb001f00ac007cd41001f0e9c007c01f001f0194007c1e9001f116c007c00f002b074400ac013002b006c016400f8106003e006800f8016003e64e800f996e003e668800f99c2003e211800f8026003e69e800f9aee003e1d1800f802e003e00a800f865a01a2005c02300170094005c06f00d1001653d80058752001602680348007) (ReplayFast.packedGroup 2 0x29ec000ca99000301d4000c8a500030004001c3a9000701d4001ca9100072544019400194fe0006000800380262a12000c07500030044000c03100030014000ca9100030ea4000c03b000324fc000c94700031184000ccaf00030004001ca7b0007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x11000000200000000210020010000000000210001000000001020000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000200000000210020010000000000210001000000001020000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x11000000200000000210020010000000000210001000000001020000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 53, 60, 96, 112, 117, 160, 173, 184, 189, 225, 252, 256] 0x11000000200000000210020010000000000210001000000001020000001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 58 ≠ false
    have hv : Q7.OrbitH7.ext p d 58 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
