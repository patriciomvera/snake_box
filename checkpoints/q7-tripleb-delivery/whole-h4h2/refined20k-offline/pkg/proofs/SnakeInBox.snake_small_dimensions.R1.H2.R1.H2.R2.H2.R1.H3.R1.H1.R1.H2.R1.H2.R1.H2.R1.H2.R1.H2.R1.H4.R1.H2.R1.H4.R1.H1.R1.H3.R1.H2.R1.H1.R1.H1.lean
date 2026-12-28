import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xee17c2c857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e434839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f47a8ed)) (.fork (leaf 0x17e2844f897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a228448889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235469855)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc1a833)) (.fork (leaf 0x10d1a7) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19623c45883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c658c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e821) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1a432863) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622b45288d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239c54869)) (.fork (leaf 0x14622c41803) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19231c62889)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x6d05a)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2ec598ab)) (.fork (leaf 0xce19431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742d855) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1a433847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae15c29847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3785f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a432849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x85)) (.fork (leaf 0x1be27c4d897) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1722dc4c839)) (.fork (leaf 0x10aa13) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0x108a0f) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x1d22c454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec59893)) (.fork (leaf 0xb614c2581b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227448821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742a84d) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678af)) (.fork (leaf 0x12223c46889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43a85d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc5a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13625c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2984b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744688b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822f45689d)) (.fork (leaf 0xea19431845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2c45682d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e22c456891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18628c41803) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xd619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2dc598a7)) (.fork (leaf 0xba16c2a81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x15a29416825)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x112a23)) (.fork (leaf 0x17a2744a88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822c457831)) (.fork (leaf 0xee17c2b817) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043f861) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a432829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5702e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc568ab) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x16a2cc52835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e2444788b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1da2f45682d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13623445883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e899) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc217c2d857) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4768e9)) (.fork (leaf 0x14224446889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae17c2c857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4b81f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642a849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219431825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b45282d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822c456891)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14624c41803) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b232463889)) (.fork (leaf 0x105169) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x79072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2644b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb215c2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722dc59897)) (.fork (leaf 0xba16c2a84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d416825)) (.fork (leaf 0x10e1a5) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae15c29817) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x87)) (.fork (leaf 0x13e26c4781f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842f851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3544a855)) (.fork (leaf 0x10c16f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe15c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722d459835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x10f18d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b43284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee15c1b817)) (.fork (leaf 0x16629c51883) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2b45288d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d638c6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12620c09803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16224447889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x15e2ac4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae17c2b853) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219c32829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f460881)) (.fork (leaf 0x1be2844f81f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722dc54839)) (.fork (leaf 0xbe15c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a895)) (.fork (leaf 0x10416f) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x20230440841)) (.fork (leaf 0x1d22a452889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744888d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1b432825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b23544c859)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622b44682d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431843) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x16e2cc53837)) (.fork (leaf 0xba16c2681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac678af)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde19c31847) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc33857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1be35c678c7)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a473869)) (.fork (leaf 0x20220430841) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10d1c7)) (.fork (leaf 0x1d21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6704e)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c32863) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437831) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17a2e45a835)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13623c45883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b45582d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a224446889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1bc33847) (leaf 0x129822))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021e43a869) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ce31c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce19c23827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1be2844f897) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a22c448889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba35469855)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642b819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be3446784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f891) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219431845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a232463889)) (.fork (leaf 0x102169) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x72064)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17a2ec5983b)) (.fork (leaf 0xce19431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744a815) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc31833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1722dc598a7)) (.fork (leaf 0xc21742d84d) (leaf 0x120890))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x14227c1081f)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1a433827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a432829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1021842f85d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1aa3144a855)) (.fork (leaf 0x10a16f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722d4598a5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10e18d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1942682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629451883) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762744d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2b45282d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11620c05803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c6786f)) (.fork (leaf 0x14224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678cb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae1642b817) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021f42e83d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32849) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f478881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822e45b899)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16625c49883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462855)) (.fork (leaf 0x10116f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622a452889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2981b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2344580d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2d45689d)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646a859)) (.fork (leaf 0xea1cc32835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1da2c45688d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13224444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61ac32863) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16e2cc53897)) (.fork (leaf 0xfa1742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19e27c4780f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2022043e879) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21e434865) (leaf 0x12b826))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x5b036)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f22e45a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744c895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437851) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc35867) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1942a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2b44682d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762d459893)) (.fork (leaf 0x1b21842c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19623445883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c64859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x102151) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc217c2d84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4768d1)) (.fork (leaf 0x16224446889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x106a0b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622bc568a9)) (.fork (leaf 0xee1642b847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x104a07) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19e324638c3)) (.fork (leaf 0xe21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16625449883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x105603262))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1722d41c835)) (.fork (leaf 0x1722a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762dc59893)) (.fork (leaf 0xbe1742d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e899) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822f45a89d)) (.fork (leaf 0xea1b432863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2f4588ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822c456831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63b47586b)) (.fork (leaf 0x18624c41803) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4781f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5989b)) (.fork (leaf 0xd619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfa1742d855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xda19416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1a433827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2844e81d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822c457891)) (.fork (leaf 0xee17c2b847) (leaf 0xb6565234))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23a473869)) (.fork (leaf 0x2022043f871) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf21a432849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5602c)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1021842e859) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c43786d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c27847)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2d459835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x10e1ed)) (.fork (leaf 0x13e2444788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba16c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1d432835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2b44682d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c5586b)) (.fork (leaf 0x11e23445883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742681d) (leaf 0xce595242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a224447889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x19631c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xee15c29847) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f22e45b899)) (.fork (leaf 0x1be17c2b84f) (leaf 0x123896))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba35462855)) (.fork (leaf 0x10616f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba15426845)) (.fork (leaf 0x1722c454889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe16c2581b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23746a89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1101b1)) (.fork (leaf 0xc21642b855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1762cc5583b)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1ba1742d84d) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10d18f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde19c31827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1de39c678c7)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c457831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1d239c64869)) (.fork (leaf 0x12622c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1111c7)) (.fork (leaf 0x1d21a432829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x6a054)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xe619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b45582b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a29451825) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1762d459833)) (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d632c5586b)) (.fork (leaf 0x15623c45883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1121cb)) (.fork (leaf 0xfa1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f89d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda1a432863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x134838))) (.fork (.fork (leaf 0xae15429843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xbe16c2b84f) (leaf 0x122894))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x16228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x110a1f)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021e43a859) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1f63cc758e3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11520aec9e702b908564bd80fa84272c6c43e8be910e908463fc8bdb0ff5083e2298b20840f2c6c56f8a7110e6213442581c901f608064898a0483ff1bc45e786ee83fb115c59041c383862c7a0fdcb1b10922b7c43941f9963a07ac5cb839483d70e6458e41e990922c92090c1211645079e25284ab02ba2c920f2c341067603e20f1c56b0ada1fe20f0cb1b15c221ca0efc10510821d743ab41dd8eee03ea0edc2ad03e20a720eccb190eea1fe20ebc1050eba1e8c3ab41d5886a10c407e41cf92aa2fbc4ac41c993de27c407d41c7893e16ea0e0c9b3038107161ee83df01f1070e074899d038326dc07f41bf9632200c5eb87fc837b25b44b880fa83730f6c1ec80f8836f255c58e40e9963e2664074899c836b0f241e280f883672c841a28156835b0f3c1e680f883530e7c1d280fc834f3f8c7f94145828a38820d2c1451c3d068e0a28e1c8343051470d419f828a386208dc11b1a69067608d8d328337046c6984197823634ba0cac11b1a5904b60968d26832704b46924191825a348a0c7c12d1a4106360968d1e825f04bc684418b825e341a0c4c12f1a09061e0978d02830b04bc6804183801633e20c0c139194d05fe09c8ca482fb04e4651417b827232820bcc075190904ce0998c7482e304cc6394135826a319a09dc13518c9049e62b813b024e31220b7c13b188905a6588876282cb2c543364041961e01020b1c46f164105861898b2282bf2b14350886082bb2b740adc917140905664bc8b210906114a0abc46508a9055658c8803178a20020a9c3d501f105463b78800829f2c742b4814d86460e420a5c7430e8a2cc201bc03701f105267198e35028f24641928b1c828b38540008e16828727cc4fa80fa80570db4015837482832c5c3f28bbf0fc504fe63e8c7f01231a8c0488b1e826f1ad458d412f99fa041467f412d9a363474094c77d1635049669b8d39023f05bc58b879f1631046e69481091a5503b66758ce916c2330203bc0ed19a9002e0058ce519aa0464005812b0272339403b8c97194e32e4005813900ea339403b8ce7199a333c6608cb5194a04fc64a411999562d7c656407799aa32345a98c8e8017050403b8139195204ac64d8137191604cc63d811f02360494094812d0232002c7f88fef1815002e0058c1882330464613412d825a30c2094c129187d04960928c4e8237046c62f411f825e31b203bc139025601d40998135197a32fc6568ca7192e32646478c8718ea319c0a18127023e311c6248c43186e01dc61a414398ae1c3c6294141827204ac03a8cd119a6330409e8cb9194e326409fcc8518fa2d2c63f413d998232ac5ac8cac827704ec6198101186904ee08f8c36827332740838c9e825701d409b8c8880eb04e409d812b024e047c62c8c5b18a6311c6248c43186e01d461a413b826a31a209cc13318ed04de09b8135025e31aa09bc13318f104d6630800318c504ce637810318e104be08d812b18b9046e092811b189904960948125187904a60968129185d04b6096812f1fde3fb4604412f8016305a096c119184904ae08d81271895046e092811b187504960948125185904a6094812b1fda3fac603412b80163052094c1191845049e08d811f1871046e092811b1855049609281271fd63fa460241278016304a092c1191841047e08d8c29023e04947f38fe5180104960058c0e823f046460e411b8236047c7f48fe71805047e0058c108237307c08ccb131835002e5878c0c801300245de800a822b00245dd800a822700245dc800a821f00245db800a821b00245d6800a800f00245c6800a800b00145a080068213001459f8006820f001459e80068007001459d80068003000459c8002820b000459b80028207000459a800282030004599800281ff2c545888b2c81fb2c4c5878b2a81f72c4458a8b2881f32c3c5898b2681ef2bb400540f394fe002a078c933000d03be498800681d724b400340e99256001a073c927000d0396492800681c7248c00340dd9242001a069c8ff0005033647c8002819723dc00140c991ea000a063c8f3000503064788002817f1e4c00340bd8f22001a05cc78d000d02de3c58006816b1e2400340b38f0a001a058c755000502be3a98002815b1b1c00340ab8d8a001a054c6c3000d029e3608006814b1af400340a38d76001a050c6b9000d027e3458002813b1a2400140998d0e000a04ac683000d024e3408006811319fc00340838cfa001a03fc67b000d01f633b800680f719d400340798c7e000a03bc639000501d631b800280e7001c31a800480e3001c319800480df001c318800480db001c317800480d7001c316800480d3001c315800480cf000c314800080cb000c313800080c7000c312800080c3000c311800080bf000c310800080bb000c30f800080b7184c00440598c160022028c5fd0011013e2cd8008809716640044049892a0022022c335000900fe17f8000807b0bf4000403b85ce002201cc147000900de0838000806b02cc002403381620012018c07d000100ae0378004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfe608a860c87ef117459043f588b62c821f8c45916410fb608386c887d7267c58f43e993362c7a1f3c00106010f964ce8b1e87c7000c34241cf839e2c721f0c95b16390f764a98b1c87b7255458e43cf89a22c8a1e6c10502150f2e1f88b1e878b0fd458f43c387ee2c7a1dfc3fb163d0eee1fc8b1e8773040c040402d820200b20ddc1bb16310ce600283388767136459143af899e2c8a1d5c4d516450ea62698b22874f135c591439b821e167a1ccc1050ead0e5e3f28b16872b1f7c58b439387362c721c8c39116390e3e5598b24871b2abc592437f95722c920c4cab5164905f65588b24826b16c4592411980121852062c189018a33cc674874119d503161bf817d19aa04640be8cd506fe031409a8cc7195e05ec09b813f02e204ec198816f18822d1462141199982331408c8134818b32ac0628cac81ab2c9456f884905a1034606a80d101f10e2e6b6880f1add07561de81d507f90e2625480f882a32c644038150870f2c640df82df101603fa1c2c9c113922cc2198c33118a905f60be8cdc846f08dc7db4381846e3ed21bfc17d19bd04fe09f8c80826f04dc648437b94b22922190c0d903de0c821bccf9114ce3e4a1bbce87074e3a22190c10307920c821b9cdbf111237021b7ced913723b6a1b5cdfb03b237e21b0c9c316610d564398b1a869f15d45398b1c86972c7c0ea8341963e0ef423283fa866f0ef422c433588b22e74229433396460c442ed84d084af2c6c35981e0845f1e8c3d480fa83b323ac58d4183840a080c07c417f84ae2c920bccb190ef20aaa09ecb1914ca076209cc397163904be3dc87bb01f504b659184a50a821342095c1010c85046e3da87ad01f501de58d8771110621da03ac22f1635002e1998335023604b40998d19025e05fc0bc800b00ea04ac09c8cf919d233ec655813d00ee32b467586dd18fd01de6428c9900ee32b467586fd191d01de6538c95194a32ec666807719c105e60bc8cb5030603b4664417f830603b40bf8ccd19c6002c67d4335824a350a199cd551a89062e0928d408267062c199817d19c604cc0bf8cce866733dc0be8cdd19aa33d46758b6319d105f60998ccb199204f409ac127196104ce0938179196d049e0be8333066a04cc09a8331024d0cd609f8c82866704dc6494331866231443358c5286632c741988c530cd23142198cb1918a6015c628432f9c0e001c704432d9c820014721432b9c9e39441a48b2086533c4c12e8f14859f2c8c7c385551f1108de59182371f660b3c7d84237846e2c92193cfd3022a3f520c0cfdb00123f720bfc1791976060409b812b192d05e60bf8327027e05e2193c137192909fe6df827f1b8104de6468137191d0c967408e951d2e3a1c7448e7b174639c20fdcb1b0ef223740fd432181160202158cde9056237aa18cc0ff062b041c07e431386360d3c18043058ede1ffa17dc00106860bea181c96716610bfe58e895112b6197417980ff12be2cc2179c95d05e50bf65788a5114850bee183830085f329245f98a4285ef287c50742f59ece14547b442f392c603fa178c2c905cd0bbe36686490c850bb64bb86970d1d0bae36586cd01f502a658d86a70e5a02a443c42e9963a2c6453681d905d6244c17442eb85762542174c1d901f50b9e49d824085cb2c643fe82df012a03fa171cb1f05c22fdc4cf42e1932e2c7a16fcb19055602cc3fe42dd876e0eb407e42db963223943b982aa85b33b6476d827313962c7a168cb25155e2fdc55b415387a2054a167c5cd16450b362da8b2485971f8458b42c988da2c82050c72f01420b0e39d80fe85832c8406b848708ad01161ba802b164613642688045007203f215fcb2101ae115a15ec53b0a8a2cba15dc937127203ea15cc50b0a1a03f215bc4bd097603e2050c72f01421caa15ac999163d0ace4e389cd01fd0aae3fc8b18855320a44128b30846f3ec47d98237158e2c7a153c9bd137603fa151c5db07e50a865098a1916610a5634e826f163d0a464f589e901f50a3e1ca8b1c851b35cc6c4425b8e7a1cfc12d428b8e061c4437b42838eee0a0a057cbc30e69026604c80af01f5096624f825885132c6c47286ad109a089a10ecad304390a1e28d8b2e850b2c6c56f877110e621ec35680bf05072b7c0e4828194122fbc506427b893a2c8a13bcf9b021e3e72139ced9086e3b6a138cf671ed2287c51080fe840f081c58d426f9642115c5d3845284db1e7452342078ef2081a135ceab1d810436790810d1e45097e7de825e84d32c841e9845284cf21f458d426592260324505426391861b3c57d87a7045622ea130cb1d0ae60e5211ac2351f8d097e11a8fc484bb27842478b1c83bf1e5c3ba81de84b72b5c5688b3084b317242dc42578b722e042d7425384a61cc212ac29b16fe0a5a129cbc10e65094658d89e715be1dc443a80bf1421093e4f38adf0ee22812126c88310f902de58b87e1016e1f7a125ca0717fa282a124c7a715f62922123c47f163909164f086670441089e1138b1a84871b2c347424188aa2c8211fc5cf0b6908f65238bff148908ee404880d166108e67b3850f1ed108de7d885dd1f6508d67e081131f8508c63bc8a04845f2394113422b90a2213c07d422983922aba113cadf0ef221ca10ac97d0429088e57a8b0884431cac5e7872c843b2b6c5984219909a212c07d42179752)) (q (ReplayFast.packedGroup 6 0x2c640bc87790a8d15966ca8d9c8ac7028c07f45618b9616ea2aec22f0aa115666df88911b810ace76c82b31db5155e05680a707c90026534800885af0b1c16b8506869b0d4c1a680f88aa707b40f780f88a0f142428345518eb20e622a6c18917fe0e3a2a4c77914ca05e42a3c07b0829073e58e825d0cba073a1edcb1d04ba199c1ed44e99636220c274454581fe070448589ae8a873b44773453d9c460584712452585a605b414b404b80962cba03fc39500fe0e5a291ca4f14a22cc2290ca6502f114667af8f708a2f133c194823508de04fc12f81928a0f141c597450f910a03fa286c88507d9142e16a8b2e8a0b1e5c3cd80fa8a07000407d44ff817e02d421344fd8e6a2f3439744fb964a07c42e7813489f31a8446586f089ef1e7458b44f396361de43598ae506a9139e46184e689df177c59144ed8126020c37944eb92d2259459844d789ae2c6a274c771084d139e3cc88ba861f2c7c1878431077d138e0b9817502a51386326844a89bf2c6452f880d08590b961fd83db01c60b92210c7a50f4203ea055c0ab015a108226ec69d0e721bd2126cb1b0ee2093226dc8bf09b31e9c45d44d78d4e2214133c26717b210921c4c4a70711135618f83e684b3096459244d391be2c6a0facb250b9607d409a435986120f9a1abc35706b203e2069c0cb01a62812268cee71dd209cc233cecd1d5e3ae2230cf451eb911767a28f5683373cd4784819a88b73b7c77944599d6a3b3a22bceb51d9111567468ea288a7398473b432f9cc239f2195c32f06550ede6e28dd886330c646d743ad9b3236ba1b5cd991b6906560ca8d8886c3352c6b24125824a357a196cd4b1abd067e0c384671dc1061e0c384611d95061e0c3845d1d6d061e0b7845b1d4905be0a4836b1d1d05260a4832d1cf105260a4816f030e067c71541498292398a0b7c36102de11646f84361866e115c6ed4337864e11546e343278632114c6d8431986320d846cd4319832a0cdc6c54195831a06546ba418d824a06346b04125830a04946a642cf876e25844b583ad0631090e4be86950206210c35782428507018c02f828284ef2bf43b2419d8c0e1632093c127033904ee0938cd902760c9c6784185824e06141678cda846f09dc11b446988d208da23bc27708ed133e2348476899b3d947bb44cb9ec63dda264cf651ee9131e7b18f74898b3cf47a944bd9e7a3d4225dceff034512e676b8eec896f3b5477644b59dae3baa259ced51dd512c67558ec289573ab4761449b9d063a6224cce851d31125e7418e9a892b3a1474d4493832e39b20a2cde5028912466f38144891f36ec6e8448d9b7a374a244cd911b4912166c98da68017002c6c0419d99b20612093c19d024e32ca0ceccaf198d06067e5818083273f240c0418b9f963f3a09fcfc91f9d03160628d68801703140058d6a826704fc6a740c5890a062c0ce8193018a04cc68b4485827e354a23dc13f1aa106067e68180846b3efc11a42379f5e08da23bcfad046d0e067d5838088df3ea41c042779f0a09da234cf8304ed0cc67c0833086533dfc19841a59ef606920d1cf110345068678781a0821b3c3408683291e3504360868f2888cf3b1c230ceb308bb3a8422dce8b06d739d4196c1491cbd065e7188196832338bc0c8418f9c5a063a195ce29030d05260cf832b065a389c0a48e36865b0cb4722432b8656394a0a2cdf7028905ee6fa817a82e337cc0b8432f9bde05ba0cfc459033e0cbc6f6836b1bf90cbe1978e0a88b3375c22bcdc308ab36b4229cd9706c3361c19bcd71032b35740c6c1251a910616677813a824b0c9c0928195031a343c6768184824b049469d432799ae0b3e6578cc2826f310c09b41a7988204da0c0c1a703020c9c7ec418183023f820d3c1a7059e0c9c7eb42cf83023f7a13bc2771f320b3c7c7427784ee3e8a198c3311f2e0b3c7c6433184ee3e820d2c1a51f2a0b3c7c541a584ee3e7a0d1c1a306523c7a0d1c10d1e5906860d083291e3906860868f2a8337066c1948f18833704347934197832e066c0a48e3e83370cb472641978656396a0c8c191032e052471e4197865a392a0c8c32b1cb1063e0c78191029238ea0c8c32d1c91063e1958e56830f061c0c781491c71063e1968e46830f0cac72a4145828a061c1b58e04830f0cbc709417b834a05ec1b58e0282f70cbc7084171834605c41b58e0082e30cbc707416f834205bc1b58dfe82df0cbc706413f827e066c0628d13032104fe0928d3e827704ec0cb818f030e344209dc1251a7904de0bd8137027e05c409d816f06610c162558b2286073c140b18f0285ff220458e8885110e220c17f890d01fe19744aa82f306050a5614a81fe85df08bc15d80fb0cc60bba16cced91db60b641b042f7921a0bda043cb19100e0c12040c103010e0202189cb2108ca0cda180c00106250bb608182ec84470404177413180020c1c2508300821704140b3813102150026004822288a30974134444f8206090a0f3c49d03cd11365278a59148d112e3798bc90df1112614c8b770539045623581150a8a1832223c5b7164911162dc8b2483bf27c40ef40bb820e02ea216c7fd163110ae2db8b24885316bc592442790f62c6a212c8791635108e43a8b1a8843001c477441590022c62207c7e7162d0fce1f98b1e881700044814409821e2a0a1fdc9511639) (ReplayFast.packedGroup 6 0x1a1e06785d68d0b1a7439c86f68b4b276c2d2468381ae16c2340c22f044519fe6df82791b810eee58f83bb169a0efa33ec29916b60a7a33dcb2102a6083c23f82ef1639091e123820e8cf32c942e5842a891b12346db8da8888b18ec2e48444898b2c940be8be906fd042e08b810a897b33542f580ec82972c841e885fe813b19740a54089963a01ec04480950e5a255404e82ba8347068c262418f834612f20b8c171031d181e0628d7c898b181c26241978c0e3d3a0c8c1910a7a065c7374677832239aa33ac1911cd1068677e81a08c97036432546738c9e1f9a2bfca650afe2c621a7c8d3162d07e60fc834e8bab019c4f982bb02c2102a132cb2503e61752064c0c9122609945ec8a0e839f11fc0e746138a82155458b87a705f1075e03381d685eb198417a44bb92c20b744b584ba88e3147c30943f988e20fe218fc4a107a20c7c17d458d8b1a0d8623d83608bbf177c58d467181ae0fc2336c54f0a962cba335c0db0481139e46e884909cd19a632680fe8ccb3bec0d0465f8cce0aaa32cc9ed13ce04d232bc16b0cab014c0164653855e0a945974651964a25bc56288370b89192e06d80f88c8f193c1b6464593ce2c92321c5a301fd15362a68b248c83243c2a480fe8c7f1d9c2a8463d83ae03ea31dc4ad095e03e231cc0d90771075e031805f1066075a181c303097918de72e8e6487630ec43158b2e80af015c3348b188c133b8c086c6091dee04320e9cd6d03a635ba31ac64f06e118ce37a8bbf0ded166640585988c631e9c46188bb108e211407d462f817a03fa316c2a901fd18ae74383b51d1118a603e80fe87633a241d88e868c4f3a1c5d18e8888b7116c0cd442b964a04d45d5842a8b1311ec6ad8d630b1108ce3538b1a82b7298c0ad422d82362902019c22d006608ca312cb1b1b520dcc6d98dc8864b0c942f245cf878e173c2dd453f819e17ca0f0cb1b0d6221340f045398a7e14e2311cdcf1b5236ca09ccb1d02722e5414746218cca1e6c324812a8b1f163c2ac80fe85eb1e6c11142879ece3da417a82868c27147407e8a1f0c25187e77d8f5f034218763038f4c8c371a7407f4619941e2f5c504434f851e07ac1a781471409185e4248adf15751856001843d01f90fae59183eb02c2045c1e74613800603fa308cb2306220112307c9150815183608b83ce8c1739c47498e5d08a5175656f838c8b2f2c6446d859685871ce41614517862215041b643cb8e5e2f2c399405780ae19ac58e4229964a2b7c114412d8ebe2c8c2e5812c811f2c7c04783cb0bb62e941f944bb821203fa1bcc3790a2d11a61bc846886070c0c25d419b8baa0c0c0cd41a586f20692086c303021911ee0d3847a865714f4195418f8a7a063a0c8c53d0321124e29e84928267069c09940c5834e03120a4c1a70a7a04dc0a44319834e04dc18c4327834e04dc1934187826e14f40d3818682df04dc0d3853d02de3a8a092c137034e049219bc137034e0cdc6ec4195834e04dc0ca418d834e04dc0c64185834e04dc0c240ed834e04dc076448980161222242c00b0909133e1bc84ce846f0de411b447786f211da198c37906610ca61bc8328898b175426244bd8baa12f20d0c3030341068e1818f01034518262ea8f388c0f175479d452b8da61b540a1423d8a56155411e460582ce05ac07c4603963e0c4423283bd07e505d60b9817501f118063248b168bff11fc10745fd91c21ec445d45fb92ea25dc07d45f9963a199c53883fa887f36fc13e8dc0887310e421f8b2e8bef2bec22445f586860d1c07c43cb963e023c2ed83ca8be70ab422445f196362b7c3bc8426866b0cd459045ef99d61d0467445eb99561b44656413b963e3ac4139813a87df04dc0d3818d051a06541c58d5a87430e841d18b2e812305841f780910569179e32b86470255179658e83771d29178e1bb8e908bbf108c5f283548bbb033c15684488baf2c841a285d388da085e10b81fc8017069c6a285d30015175679789ed1e61069e68581211a1904de58b81370c9e069a2e9c133018907762b4853681532c6c35380a906aa198c0ee45cd95be279c55d45a38b462832290c5211631075e07d82910eee075a2e2cb2515c215322e1c73d0e7e2cc22dfc7390d4e1cd22decb1d13ce298c56f890d141e03bc1f045b981fe197405045b7963a2c64536866702360b92023c7390d4e1cc2017c02f008e00b22dac56b0a6d166e58d89e715be298c3b8859b1419113e356844e80132b6c00443db88fe2c7453683da8b6728f451b838c8b6305b42d7c2d304a916b62aa8b2281e729640798a0e8b4f2c74536866707f511d623a89d3163d024e32e85a48107024c04186ee8b4b1acc110421184222c620a5c9df0296276415483e28b47039c50245a18bc216f42dd41559632201c3b681548b3b167458d459f95be3eea2cecadf09d114e629c8b2e8b3702fc2134599900e03fa2cbc809085916567b88f7304723d547ad4593920a102a2c8cf5b1ed907466b681d11add163e6df888d1b8116366bb8d790b170e2c6ad832c87f3153c2ea83f88b1335e46a2832c82773ae4093cecd1dc503b609380ed0275161e1a383430aa5161674885819cca39ea2bccd6d104635ba0afc7611196057a221ced908863b6a2bbc523059515d658c876f141a02f420a456f9e923d6a2a4c549163115b609f81928a8f))) (q (q (ReplayFast.packedGroup 6 0x86458d44f396362394279408f963e0c44047468988c61a2216ece8705ba3a2235bc1711b92377225dce8709763a2235ac9f312261ac201ac3f3006a0efa15acb1f0d420ad20b8c48f02e10cae247832a82f7123c0bd4491891e12420a2c48f02890526247814882df123c0b746b195be19ea15acb1f158a0ad2357c9e714c6292a352c3890a8214da351cb21078e11941734699963623943bc86a70bbd08b6536822c8d27054c07c835709a91a1656f87770b450c9674083248cdf1b3c46088ba8acb373431183730ac919a63bb8b1a8c5f172c2f683d303e216ea303cd6d105635ba16fcb190cce238416f45cd9d0e25ac744439780fe18bc1cb45a9891e3d541b58dc91bba05c47328e7b1d223a9c75c8ecd1dc604340cb8f5f099a0eb41db832b08a6115422b845b1e963d6c7b98329046e08d42b6825f070206942cfcf6f1e821172182cf671ed2288418241c383862c7a002c00501fd00e601c83b28387186c0e1459183b210542d185988b1319840bc457f9e9216422aac777073114ce41b85cc8a531a441c644d98aaa2c8a269c685177e1372255c7470e9a09c2247cdeb069e37a2062c607018a10946b140c5818a35ea212cd6d1ade356c5bd8d58876b3a7c3488e9c860b3d9c2388f68856315fc5318b1c84cb279c132428f83b20954269427b8dae1b6407d427794962f74520424788ca0c440154165830618ec1e6414f96420ef423f8b21067a1a2a07acb190cce05e2065c8df0d9e1cc205cc1d9084900fe57d88df0d9e1362018c6cf117500967bc85330a6a0c142cf884b106e21345f488491b2a375415881f31b06122412385a9007e3e943488e9f0062009415d8a2f01962c847778b1d1ce63974346837719822c8c7a0849d09523d5433d80d30c962c644318cab04aa0a6434182c51b52370416a82af19aa12f42478b171a8a17bc23d8589028a0fbc1b08d8d09260eb43038d9d09360edc6c78db3065636846e584531b6e377422a862302e23784732817b1cf619d47488e7f1d4e179475d8ea909563afc76984b906062ea47778b2103fa09bc2318b1f1d5e0a1c22c84c71dd2199430e8f5f1ee211dc11a856d04be11bc1988f6d1eb63d2408680b79dc63b941b78ec508ad01ee1b1839c804b3de413d8be9048e00c45908f79017209dc182867b01723de41238b21175214cc05b85350da207f41ea852d16460e240a78b211ef2091c5d48533016e14d442481f30d1a1b440fe80310d220ef458f846307aa2c8c1c48305081605940b0807b04aa02e416a8bcf08ea0a641a785a917d214a453180c9140a093c094828f00a600940db8371059e0ed428f811d01ea194a147cb171ef214cc2968535060a00b40dd864f052a1bbc07f89911056131451e8a270595053e58e8053029e00b213bc3d517523de4299852d028e244c1c88b1d00a60e24591414f86c60a3a07ac5d1075d01ee4248f79106e14d405b81f316421a343688255048e2ea429981fd08ea0f5414c8b17069e076401880610d222fa4425852d060a1c3c02b869308160594591849d071219ec016864f06c601ec14a828f04a2197407f40b9848e2c845d488491ef214d405b86d1162e09540ec8be90a660c1458c87790b62015c3498667029e19ea05bcf790a6602e40a38031122614b412380b70a6a00fc48480f509522c8a07acb1d109209dc12a81d9162e19a41c8866f01ea014c0b485b08cdf054c590466997522c8231aca650b321e7440245b19632299410842778c962c8205cc0b9164105a643586348173091c3488f79060a00c420580b710922fa405c8f79093a2c8a05cc16502d21dc41278a09144628c405e80b9028105a67bc83050cf62c6434181f3007e05a47bc85350d1a0b0c59184a90c96095414c81d9069e16fc2258669162d05a61de8b1e82cb24141de8b1e816f21245f48f79060a1a6435180b70b622c6433d849d164502de7bc80b7093a2c8a05bcf790a6a21240f986a305320d3c41b825503b20c14123869100621a64205805716421a3458b806117d2212c299867b164612a405b864f005a054a05bc07b140a283c127886b01d60b0c398844b04ba09bc58f407b80ae3de45118a3114c60b2c1ca80b700f604840b2816904ee19ba351cf79048e2c8401f864b09522c8a34fc4e101fd1a661238b2117521a4e0a3805700623de4299852d12260e4233dc77914ca2812018c031162d18d63b888690c6900c67bc82470432040433d803107122c8a348c3d7164119ee7bc8219020221344258533164612a433d468180c21a02347c2bb0c41091e7bc8b21048e036406d838916451a262358b2e8c6b0b0c39a42479ef22c84299868f1ef214cc425884d1642091c424853503e60a6458b834f0d1a1a24294820f0482097423f8475163a2c8c24e85bd1226298c12783fb0cba03fc34880610bf61a742ea863503fd1a462328b1e8d1f2c5c10c8101109a212c1778b1d08fe083a123c2bb048d1a3615680cf05311a265908f790d12036406d838916451a2e23283f68d131a245908f790a66083c23f848108f221344258b1d05763de4299820f04ba090429a884903e60a6410c8be90a520c144898a6307c20ed4329835f164612742e8824f141e0b3c28d811d075d1a260808061164221344258f790a662c5c1778b1d08fe083c06c8389164505e658c88e502f1) (ReplayFast.packedGroup 6 0xf6c06f84dc89ab28d451d8adf05a10f6e58b80ff0d0e13b2071c1050a5a149c158824b0a5a14bc2b484d50c96083c12e83db01c6169a125c90d0eea092c50f80f08eab1ccc34f8975013a0bd458b87550e660bd434f89751272086458d47558c42086458d469f813a0bd43338733162e1e74158869f03e61d5458d88e505b616fc216868f0b32113c15d80fb02861d123a8cabd0a991a7e399869f15f62ffc29685270ea214b429384e501e11d4607887508eaf03fc3a2c9070b251a7e39989e70a4e14b404e80f10d3e17f43a28751962e14c417a8b210d1a134c04e866705622c6c3a888e50ef20bdc31a474589ca03c234fcb17013a0bd4399869f0e8a1ccc17a89371272086458d47458c422c6c35ac6b504311a7e296852709ca03c204cca29126e24e404c839485eb0ac458b8733013a1e7458e85730a6214b4297852703ba279c03a8b2105622c5c399809d0f3a2c742b985310a5a14bc29381dd13ce0bd434684d3072e2c6a03ac1f300ea2c6c353839689db193439d844a872f2b7c47287790b460e1a17ac09d0e662c5c57d84e71635098e47089e705ea098c095c9090b2502763998b190ae62c7459085270a5a14bc29885b513ce2c5c158869f03e61d143aa897712ea07c41178b1b15be0b4451d8af1144e037c56f8b1709a603c417b8397025617ec1418759142e287407f82c30c9a1974276809d07951d163a28adf16351d560f987330ae62c7459085270a5a14bc29885b513ce0ac40f88b1b15be09942a685b3144e03c40d382f702420e5c06f84dc8457213c115469f8a4e14b458c80f10ae62c7429785310b6a1ccc4f38b1705621a7c3998b170e9a2c6a34fc75105ee1a7c5108a0d0ee22c6a3a8c7330ea11d4e510877114191a7e161869e8ea32b7c58d474d909200fa115c22b0e9704041774397828201fc1cb80ff016702cc50640df8bae11b406f836c8d3f1a34382869e8c2f2bec30b8b1a8e8f2bec273474583e61a0c57d81f105a11d0e42587378ee60e62078c0f116450e1e0a88b1901fe196c1c3446f9ee611ba024c05b0a4e14bc2af82c500910f76486896107b91a3e02e868e8a4b035c2924735962e201c3b0840e8e672c940f8852d0cf22c8a396c2c5054a0a7a382c53f09a51bee161844a81c31bec3828647055a038414c4729962e202c32682ca8b6f097458e8b190236199c472824505b61a9c15d85b688fb11f423181fc8b0b39cc58e8e5d06ee1612392c47504811c8e12e84830b711c8623a81fc8e3b036c2a9456d846e0e042b6471b888603f421eced9087a3b6a2f1ce73163a399c73d85e28b73011c2dc471980da16e230aced91db6110c30a82b2889f1a5c22740e781ce06da38bc6d1019e228c38241cf92d6073a38ac07100de0b0c39a8bc3008d09e66df82791b811c4e5e687348daf1a2436b46f585861bd2388cae502b51c3e08380fe8e1b0144025868908f207f2385c475033d1c261de81b28e0f054c107470588961b241d5c3ab0de917fe34885fe8c0320dc56f854c8257198c300812a8e07036c06c852d0d251c060a386228dfb0bbc000864a81cb03941fb46f79db210ec76d46e7942e287459846238dce03ea0dbcb1d036e2f0c1f045eb906a113a2bfcee30afd16a64b080fe8b3f09cc757446f866211dc237856d846a097c2b6453d83720c02247cf551eb6167a239c46f04bd01265908049076b1a241ba40499642013c02442bf809e0afa024c689165e01241fb42bf96421a24597804903f905be0b78b20834f13bc1e7419f9642120c15f419b8c460ed42d44137876a17ac239848f033614f409b81a7033e3bca1f7c4730bd60fba1bcc62306f111561da845489630ed4258426b876a09aa18cc5eb08e60c62193c5eb08e60c9a0c3c3b508e617ac2478186824b17ac09243378bd611cc19b41958bd611cc0ca418d8bd60632076c5eb01d90a36239828c891311cc244400b88e6002c6c88da6846b188c11a425f8c46097a379c3b51d4d1bc62398d8e8ddf11cc6c646eb876a3aa204bcb210d122cbc23c83f6810b025c04286388dd3159c15c8689005502be05787308dcf0a443bb8a048dc72c744ed866307f51b8648b8a0e8dbf09045ae83f68dbb121c06b820e8a1f220c28743ab88ea0db20b7c48304d1012e1d5804b00a30f3c02883aa829311cc1da85eb0292115436d816e800f001c597448b9b9636541d6427584ea2cba216cb190cce29b421640d593ce035208cc48b02311b6e73886271ce5188e58d8fb915ce3eea242c4731b1e121213ecdb90c4509e613e827901f91b0e2f68ae70cf512f60f8867888e7360c0f98d8488532c942e483c702690ece59080cf08da09020c2cb250d8610a2078c3b316d60eaa061c5eb097a030c660818481872c8423680c281cb0df41ba40dd81ba03941f4814f163a29c44868b2108ca0ef4078814f163a199c0db847306920fda36cc61d1ebd1b5e364836c8dab0edc19546c98c9e2c5a2bfc331021a15fa30cc31106e903c607180ef0c31039607280f10c3111ce12e847f163a29c448683f58c3203bc1ee408f88e6023a0e2c16702d60712061cb21090e030c1fa46c78bd633542f7818c81d717ac0c240dd81ba03ac30c46c58cea39fa361cbb305991b0658d877914ca168a0c2c5ef03091afe35989ae8d7b076445482548d770d3c451867c8d73)) (q (ReplayFast.packedGroup 6 0xc9474085830dd612541c180e5073e0ddc2588e730b0a09e437983b71d7e0cac22984551d763b4c25c814f07a63abc7d28459016e3ba40d0810d0346065c7af84cd016636a409b81871d8a0dbc22d40b39eaa3d2c2478f5b08dd027e04f8b1d01362c842978527162e11d432387330a5a0ac4343844b16362b7c07882f70ea60b0a04fc09b1642149c297847506ea2c5c32389d1139e2f24399852d0a620ac42b980e506fa2c6434887210f3a01d406780db08961cf45918153013a045c09481a7013e037450682c3144203c204fcb170f3a2b4456b809e807f1ccc4f3873315f62c5c01f856b1632139c58d403f962e230c39980df0ae62c74059897712ea08ac01f8b1a81671ccc0598adf163502ce58b87331186026c59082b10a5e149c06f85730d0e11d4323844b163a1e9c1b6852d0c2e03c40d382f7024219cc16180bd016503865078b230a3603c206fcb1711861e9c3998afb01362c84297852708ea191c1588b1901be2c6458b88c30f4e1ccc57d809b1642149c297847506ea191c4e88bc90a5a0ac4072837d0d221c842fe88e10e2e0544161826314520b2c1ca880d0242096c0d380dc81bf2c7416f85fd10a2213c11582bb12ea098c34386fa813f2c5c11d857681372c8458b809b11861ccc29685270a5e14c4158809f01be1a444bb8975045e03840f781ed163604b40ac85ff04aa083c58e81d904ba16dc2da859b15be16e42de89e70175038639980df12ea25dc3488b170136230c1a7852d0a5e14c4158829f0532076406c80db027a1a442968531056215cc1808b190c9604142fd8b230cc2038209ecb1d05de017c08286930c960f9c0a380e3163504b6296852f0562036c325869307ce0c040a38b1d01c6017c17740e395be188a070c09d0252084206fc73313ce1ccc04f80df01c2038c58e8b17163607b40f781f116321e7429682b100ea23942278667085a1a4c26a82db0446036c07d85d709a61d142cc40e3962e2c643ce852d0a4e14bc29882b103ba01d2070cb1701be2c643ce809f0136230c4688bbf069e1ccc296853105620a7c14c868d03b2036406d84d301c2199c21684df042216640948b23013a1a4c325815300020c0409e890d05de1a5c17686330516096c1fa40e1962e2c643ce852d0a4e14bc29882b1163a07741cb8b1a81bf027c58b809b11862344399852d0a4e14bc29882b10b6a15cc3418b1d1636113c56f80df03e207b4132854d0b662bd45138abd034e03c409082f70282155407080db0df90386147859b0b722f0c4ec85bf0c59037e293852d0a5e14c42da8733162e026c1a788c316362b7c04f844f0ae62c74158829f05321c140ec81ab01b6166c05880bb164603c404e82f70c96054c07f800107ce179c38040bb94760aec1688777025a0e62058c52d0a6208bc5918001013a192a04fcb170136230c1a787330a5a14c415881f3053e0a6434681d901b2036c269809f12ee25d454c8aa7045e037c07085690d26038c58e409f8e66279c05d8b170e66026c46181f30a621aec1a7829f0532036c34684d300c22c643ce81d911a214bc158809f146a2c5c399809b118607cc29886bb069e0a6406d868d09a6018458c879d0a5a149c29782b103ba0e5c58d409f963a199c21684df126e08442cc80b105de1a5c04f8633044209144ef85c3138a2af41f283bd0d1502ee58b87330136230c0f985310d760d3c14f829901b61a34269806116321e740ec852d056202ec58b87330136230c0f985310d760d3c14c80db0d1a134c0308b190f3a14b4293852f056207741cb8b1a81772c74333842d04221f1c2cc8129149a2a4c59180bb0d81038e08282ee81c32c64360838681bf15cc58e8b1b10960bba05dc703013b045c1e640618a5a149c29785310562279c2da8573163a2c6c5f4884b109a0aec17780611226164c58e8219122628140db824f0c5205a204dc73313ce027458b80e30e66037c590809b03e614c406b8b1b0e8e095405d862103b21a0c3ce82b101c21ccc06f8b21013a14c406b8b1716361d1c12a82c700b614bc29685270ab6067c59180f10a121a2205dc52f01ae056458d81f11476099204dc73313ce027458b80e301be1ccc590809b0176188406b879d0a620ac458d87470a4a09540ec80e1162e027429885270a5a1ccc06f8b210a5e035c58d874704aa19f41578b2301e211f416b40e1840e1ac43bc85f1121a1054051859881771ccc29780d7090628d451d820f02de14a456f8b1a81371ccc4f387330a5e027458b85270a62038429880df0e66038c59080d70d7a14bc0ac809d162e092c310879d16362fa442486b50432149433e868d02aa026c51387290ead026e15782a50ace156c399852f01ae05642968527164603c4317850906fe1b5c37481a70896026c3a08439041a086c05d424b926e24e410c8b1a81c72c5c04e879d0e6614b4293852f0a620ac458e857303ba279c03a8b1d16421ccc04e80df162e149c297853101c2035c39985310a5a14bc29381dd13ce15cc58b879d05622c6c3a38adf0ef2164412a40e18d3a1ce40708afb09ce2c6a06fc7330d3e25dc34882f51642027458b879d0a4e14bc3aa80e30eaa1ccc34f8977013a0bd43338b21162e1e7429685270a5e0ac451a8a2905761ca406f863f09a603fc12582b10ad60b6c58d40e38c4217ec0a1863f01c6) (q (ReplayFast.packedGroup 6 0x2c92068c0d116410b3e1678b1c87db1114592437586ea2c821a4c349164902e605c8b2487d71c2459043db8c022c921dbc05f0d1d0ed624f862e872f0174340439580ca17520b4c16916410e0e34a85ea82771b7c5904089811204ea020cae500810e063738f6886fb172c09a437987a6034219bc7770e210cae19b832a833f067c7b34375878e055a1b8c63b026900ee58e891700750db675d82f508b101062ba8040869f1aa41f640a185861c4c050428d851a0daa1a4caf115820dfa192cee30cca043430e8f491ebe3d6c7b88f6d05b30ca40d2856c83432b9448a89e90cf5049e09381a0800f1bdc00382d8862b3a4c379416987a605a2180ce6504bd0bd60a78eae83c7078c59042ed89ae13a407f42e9979601da16fcae715be0b6e59283d303090b5e7b38f6904e2147c28e8314859f24340738a0e8597140c325419b8346066a030c47f067a01820b4c16916410b1e74389651d110afe31d8428853718ec17d42959cba2c74739837700910a3e7438e890b9a16a2145c9130bf10a1607f865d07950996510847084c71bcc313860a84bf39ec103424b964a127c077422b9db23b6c21d8441165d03be25e8b2481cf03bc07342239bc205ea10ecb210906035c0a98334842f161c04a41d5811a0752109cd770ddd08362e085ba840f3a4437941e3867a174a0d7cb2515be086416841ab865a0a320d3c3491641067e04f8f6881a3120c0688334833b051c5024171851a0eb20b7c47f01ea2c720b4c48301ae0cd206ac0d51649056635387148283069409ec38104bd04de0a380e2825b114c25d845482270ef41fb41079d221bcc75c40e58bc61bca070c5470161037e6cf8da90c4a36cc24540dd9bba05c205eccc119aa17bc18c40bb86360f9a05cc5e10b820b3205bc5850de502ce31d8560816315d432140a9898e187428c8378813f147428f80fc8137035c2d74099964a18ec33c4095842e2c82044cebb1d9a02dc2cf8ee280ff14f407c4075958a14ca030c3d308da033c22f405b8092115a027cb230b961832024c45308a9011e02b852080832b9458c86410cf500ee15d86e280570a5c01d8298801300ac367802b0da214c40048b250a5a09540f88299055e10ac2e081d900122c9401586d1162e14bc36586cd164209a41e9825d08fe012458e8b190cce1e74174403f82860b42004c0090a4e14b427280f08013279c01586d10a5a149c2978531056200fc2af85710ae62c7400481f303e22c6c56f82d115f628ec51e82551642076416286cd050a010434885fb0482155409080510d1101064f38adf16422c742a681a7164603c4090811d0aaa0bac4898a0f036e146c16783b4801300fc2b98b1d0ae2157c4f3802b0da22c5c29685270a5e14c415886cb0d9e2c8414b8449058a0abc58d8adf001208bc4898a0f164603c428d82bf0769002601f802b0da21b3c58d8449055e14c414b82c516421b342b8855f13ce14b4293852f001225d42fd86b90aaa048438640098562149c29689e7007e15cc58e802b0da21b3c58d8adf009e14bc590804308920abc1a78531052e06bc16281d90be6149436686cb0ae2157c58b80470c9a191c32786d708ca0dc4016811300820cd412e800900b62b7c4f382191226038202dc59b017603fc35380a90172244c2ab888b036e2b0427540478562149c29689e70ae62c7458d8adf009e14bc01586d11642010c0ff869d16362b7c2b98b1d00562c842b8855f13ce1b4429685270a5e0ac402d869d0ae62c740158b210d9a15c42af86d10a5a149c29782b104320264489824f036e1c3407f8095008d016e2cd80ff0e1a048403f8555081e289c044845105a1013e17b80f0808f0484207403f805614b4293852f0a620ac458b89e716321e7401f86d10d9e01d4590868d052e011c07a8b1a808f076459082b1162e2c643ce89e7163a11fc2ff814b0e42083c13783d516360e5c0bc87790d3a1a9c14a80570426193c01680ad0aae03e427783ea807f2c64368834f17a20a6c14c8b1b03b207cc3bc854715be054411385f10b46158a015c73313ce2c5c015856b16321e742b48b1d01362c8429789d1139e1ccc29685310562199c0238b190f3a199c2cb81f303e22c6c47282db085a137c347821d0bf60b442a68af5007d011e58d88e503c604a4591809d063e192c021c72517521c8201fcabd047500ae04d8b2113a2273c23a8733162e14b4293852f0562027c464802b0ae62c7458d8adf007e07cc0f881ef03da0b4451380430d2225dc4ba812d0e49010e1688af506ea153407884ef157a0bdc0228b3109d6041c50b8043081100fe01f8b21005615cc58e809f069e2c6c3998b170a620a6406c80db008e1a444bb897505de0414096404781362c8404f834f0a6200fc14c80db00560a7c0d581d90e662c6c56f86830ae62c743728475162e14bc02083f704ba1cbc39880470cc61ab403082850e4616f405880ba80870aa441080fe808306ac296853102a60274591402b8136397401f8dd51a8a04cc06286f1162e027c4658d951b421bb466080eb0b1a1bbc6ce827d1bc205ec33a8485091a051424986e519d60d3c7aa85270a5e11d41ba804f1dde2c84015836d0c8e1ccc29882b1163235641c5879d065a0a341b580410a5e1c2a020ccd500ea0c9c14f82991b96016c06d8ddd008205c40218e65033a) (ReplayFast.packedGroup 6 0xcae5918b1f06220f1c02242cd899a0caa131ca4f06f505de58f83bd006d03d60b6817701ea2c6203ec07d07f5097e12f8263040d06d60f985c51635055e59283d305990036009800d036a055a18ac207062a1b6c22944a394ca128a12bcb1b11ca1dcc12b444f909a113a300cae50d7d0a8e58f808b054517f61a285368bf309741fb45f3867e05b427f41eb95c208641c64047808e07aa2f8c88d16350b06590835105810bce1798b308bd739cc58e83770935053658e847f0299050e4f9814313ea1d2a2f3cad30ea1122e58c8d590716122a2f2c557044507464db81d08acb0a4c59141ab83560eb224ccb25026a27b42528564892b125424c86db1cfd178e48983fa81eb29c407a432d81d60cb212cc3c704b10a2e1458b1c8917358c109427b84f6122c07d44c39ece130c59145d5963a008401185d48a672c9457d85328bbf28245fd8a068b7b0cfc2de45dd9b6e37321d0c2a50741176646d88ed1661175e48684dc8b67181c2d945d588fe160a2e9c06900d61c622e6c273163d170e1498b2287c339cc33b8e7f092a1794135840f1da212e418184c71dce199430e8f5f1ee20ca411b813f027a06947b68f5b1e92043477185c31d9901f603e83e0869f1a741a745c39cca097c75c429385262c8406c80db0c76170a2c1cb1d067a160a2e1cb25162e10ec58d45c18cbe2c622dfc5c9038d16f62a081dc8a47148c12444ff8a8215cc29b43ab89fe0eaa2ddc31106810c3e58f83bd061d16e62a080090a6d0d3e39c89b7069d16de23f872316390a4e58b829308762c6a149c2930cf1152623f83f6884f0ac4531813886ab051c19186b0811f023c58f41b98c7603e40dc80bb860e02ea0e3c5ed038d028e21380a306a906fe58c865b101606fa169c1d905a615222dac6ab136e26ba136c54114ca09b22d9c5790e1e05922d7c1f10bb916a63ce85a793ce2994524426d89b209b458b43f596360fd43bc85de8b3f0d140e6459796420d141d9446f964a060c23745718abe15c4597459196420d44222458d963229940a8458b93ce15965318a408ab30a5c2ac455d963e0ef41cf455983b2169458d446f964a11bc1664527964a1294077451789560e02284c3450a2d13fe36486f889d3178428443ef805e03e20d5c0eb03550df61f78b16815b0df459240a5815a029421142e185c2058c1fb40d19642054c06844318ab22c6a1e1c0630ab9065602f852681bf065406f437986f22c8201dc05d00750e7e1e18b1e83ef159458b41ad83ee06b2088c39f1639003e007811087bb13a458e423f847e2c92185c3dd163901be038806e82630cec098403d89fe2c5a00ec01d0032059200fc023003e059201bcb1f061610c41dd4029807a00a401b458983e613bc5478134845308a45924115855e04522c2c653053d08a610c82288a6714cc5924583835215fe58e81eb16920e4a2bbcb1f06220a8a2bacb190ee61cdc3df84148adb2c841a885668abb1da42ae456992721b8a01dcb1d14c600ea1e1c08d086a0f0a09dc13b16410c762a0861882630c7409845678dba2c820d5cd5916322c5c6a2838b03551596465873481bf037c06e45639dca0432022c0350089156e07c81e50c0a19522abcd9d163636e42b245558da2083a2a8c31107f9037e075847b1ac6084c06f453d964a172c24f81348197170c0654007800e3b62195cdab06550e061c08f6683a3276c35489ae835b00340d6808b077105966b68d6f162e0e2c58c81d102c9145e23285168a6721241c6452f83de17ca294cadf0d4e21fa01cc039079d149e0e485548a3324544d741158bb20452018c8df109200c21cfc39f0a31149613584b28a4315e430380fe8a170b142854519862e0e4a0c4cb25107a2b140c4451392260e52018c8c3006107360b6853682cb073407e41239d9a15fa088c111024605921cdc513073502060fb8080817f02d405f84228a1317a4597440d882210341c845038bd2046227fc3610426162c20444eb8ed61542274c04d074a04e20c4c18917fa05f224bce71163a126c24b8e871d12173473f89610cea163c6e4817a89cb283c5ec8a0a89bf192c19a426784ce2c6a26ec8df0b71066e2078ed11dce066a132c43f04c9135674a842a817b330466a80bd0bde133636a837303850c660e1831906e61b5225ec589163112c64ba82188947279c113444196322c6c3bc854703170d540c58426844f2c6c56f8b190ef2089c2f885470317028c0c540079db61104003449380d20aca101c2050406060c2fa83e689230414325425f963a39cc1bb825e827706d409d418b941a168c27f80fe8007163c00182788303062c0c0448b8d5a1caa0cdc6650335121633b8e7e80ff0adc03f423f83e208fa0fdcb1911c22c6c0fd87790a8e2b7c35380b088fb1de42d1419395ba1b8209fc13f032508fe1e0823e88e317d41ba446f976a04d222fc0ed0659115674a840e8277119409d4451834e0252225c66711ca169213fced31dcd070e6ca8da9065501be0378069038509d66df8dc104fe09d2222cb2108fe09a20b2c0170026059221dc8c30e9910e63438b208217128c0f6810a832312440c84145828a0642216c491092508d60a28492831708d40c5413f846a04fa215c6eb096110a63758ebe881f1bac75e40c5818a1bc20bdcde302f510266bc86ee87eb2b9c58d42bf857e))))) (q (q (q (ReplayFast.packedGroup 6 0x147c30a4189890619c20bec17d164206241de847f067a11941fb418995f605f458f8b21031211fc2b2833484930c5c2ea417d95f62c744f38a63162e2c8c590817d162e1e9c57d8b1d13ce298c1248a5104c620f456283a915ae2b4412d89e715f62c74590818914c609dc06782f084b71a84367866f04b6235431989cf0a4505f658f8465052605f20c4c3d307ae0622133ce671cf6097a126c2f10b1505f62288276804737042f88dbe8043008c01082dc80d701a4035828e827701c4039828e8037006400d82dc81cf39741b24005800a0592057c37d021902a63328fa7015101d61738db280bb07c402e85ed164202bc58d807505b62c8a057c0af10622c6a057c6cf163e01742f6823f07862bec26d8b1680cb0c5475c40359ece130c0cf84c10069017609d8b1f078605f459083c301ce0174032883b0da62c6c0b4815b163a1ab45e1865d14c602bc39f873d04ce093428785d707822be457982ff054228cc27243c18c622c5a0becb25107a2bec4f38ac5078205f44ba812f0cdd039e0738b2282b70cf42b2844481cf2c6c4188b210786056c53183d305260cd423f86630cba0a4420489371226139407382ed03e20b7a204c63d162d056e58e833d0aca111205ac91714c6283c05a815a85cf07ac6a2413b85ce1b4c41d83c3081e0b9c1e18b1b02062c8409d8b1d0cba170c1ba86a306860d1c0c1842113ce10245914421857e2c8a207cb2515f6136c58b42e796360b9c3678b2515f620c41e184db162d0b9e59083c7163611941e1813b163a197433185c305ce0a441ba8b2308130d0c1a38183163a298c41882df059e0bb2173c5c305cd04ee19e856506e9005e00b80150bea04ea1fdc3110b9200d21b2ce6506c90d5e5318356833725b40cd43e1865e0c521eec07501a90f0e46f8b1a86770cec592407595f600ac03a436584820d921e0c97703110ece58f83110b920efa1d6c5db0aa10ea6168802b15750e9e315804887330c141f04271895609c43a78380872f365414643959cce39cc0728e7b1d720a6476984b9031e3b9c774836f1d8a3b321c2cb1d122601f201ec03d1b2a155a02ac05700a90cae58e8913070a2c8459184a5068a1504195802b072a0d14252816d0b710cae5918b1f0b92119419543938a1609521c2cb1d163229c43338b1b0ef223941088b1684632b7c118437d9d8a0222147c28f06ee2c721bdc4d506c20a021b5c0eb0916351a1b2c45505620d8636d8e7a86bf0d442b981cc853f0a7c38e825486af0aec13b433b95f60352109c3d507a218141e98b25077a2c7c04d8afb01aa2c6a075c0eb04261024212832c85df1b540b28170851b0a3406e82ee824b33542f7812485573514102405580aa0aaa18dc3850b310bee196817085df36a40b842cd874e2e441d440ed81da084c204842508bd030e24480c285633a5c20742999d2e10a2140ce97085509f674a842884cb19dc24a42418cee3a02117c675092905ee6e5817a81bb372c06e40c5818a3682116c0c51b45002e062800a841b0df41b5420586fa0eb20f5c37d1b3d03ae075836083cb03ac23d40ed81da0d820c9c9ed032507760f58b24838f128c58c41b9867e13fa0dac1e5037106b63258b20833727a41bd419583e206d2006c00d164105162f38b2481770cec05d4133878216fa088c067078503d6425819480bf25dc227403b80be00ea007c167001d030e24685e50289016649c8663072d00f658d8da906e61772018c885069d00ae01e8b1d15362aa45908691018600ac0188b2280571a4401583348063041432584ad076a19a45318a05028e0bea015c0c3162e1e8c5908031018600f458e8b1715362aa45568aa312ee25d4348811100b20814240847902660e645918121094a0ed42e585a105022c6c07a802b053214e43298515074d0166348897512ee2a8c5568aa915362c5c01e8b1d018600c40888b21090211e4082835704822c8c0f884a50b422c6c07a8a6300560a640b7853900b215c40e641338eee2c6a088cb2105f22c8c0888b21020a0bc41d9822d0bea14bc58c4111876a06b453181a70e4a19a427583990b4628143e887d50f860b0c4a28941020307fc1f1861a806325dc4ba8b1708422a8c0188b1a818700f458e897712ea2c5c2fd810105dd01fe2f0820c809f0c9c166403d96420184590833d08fe1a442aa8cc11a8a04cc062800b0d222c8419e80c3007a368c246837712de11fc58b8a9b15522a8c7778ec512ee25d40b483f719aa0fec0a784750bde134c1be856501b2036c7578d9f1baa07740f8827d1b2a088c0c88b230b96071c31d80b30372045c58d8da9020a17ec177822f00fe3de408885ad009e0e9c72e835f033639cc0b3857f013a051c20381291db209942ef419b9632299425e41119ef239cc52485a705622c6472e811107ba059c00782790e36066a0eec4f9164619240dc81050bf501fe5908b1d08fe1a4419e83f707f6036c06c81dd163a05cc0ba807f06360d7c298839283bb2c84348897512ee2aa458b8b1d07f611fc19e8aad01b2036c15b83f703ba0d9458e869107f62c8419e80d901b60adc2dc8b2283bb077429b822f056215cc58c8b1b11ca089a1fdcb2108fe0cd20d6c22f0b15064e24e819303cd004e00981ac832702d40c9426584ca066a1bdc9370c1d066e33a849504d612cc73f8e950335) (ReplayFast.packedGroup 6 0x3654062836b0aae2c8c58f8b1700f2375411180c31d8a3d541c58eaf1e8236746ac879d13ce299423e83551a8a0cb4146826504d6015466a85ef11ca08440bc8387009e16340df8e7300ae1a7473380e5056612140fc83911d720a841ca852d00123b3433281610c121b647a484cb1eb616540508331046e04fc18a83d3038e02942c482e081432c8c7b683a505ad015658c89e706aa1ac4532879d0ef22b7c590847f06a22c7c160856d01ae11d4271825503b20b4c02a85b1016202944a6869d05c60e440b0800880f32c643cc8b1b15be1de442488dd014629944f380e0808f1acc56f8b1911ca011c05f80fb05d6028403c84bc8047008c59180d306e9008e1448b2300460ed459040479096095a011c37502aa0dd4590833d198207946ca80c506d6155c6ce8da91b66008c0d5817b1632029c58d844b1ce63974362800b032217ac1bb84d511ca3564092828915c23de44b78b1707161e7417a8dd5051a02dc11382950daa10fc33f81a9064611fc0234155829e2c7a011c2891646008c1da8b2080470dd459080d7090e008c58f833d04dd008e66081e51b2a03141b585571b3a36a46d982ef02f6002c0c88b191636029c5708b1712de0bd46ea80dd04ca1e741448f7906ea3974732824106f623941b6802302aa1b54194436d8d662c64472896f0f3a2b8453284f3097a05e40df82190e4e070428c4329816e0a5411342899636029c58c81a114ca13cc1448219023612f217dcafb0d9e139a113ce65048209ec5918eef16423d0411342f595f6139c295853285df356417d8b18835733040d54149998233540a442279d760bd40cb41259982049206ac0c10091029e0538b2306ea034e5928b2107a611fc07784ad095e192c19a40c19b2a110c21e850f05dd029e6ca8cc106d6367406a8dd51b5236cc05380dd0355029e0538cc103ca3654062836b01aa375406185150aae088c2f58e7306ea12141948b17016e2c6458d88e516462c841da82391dde3b140a78f41163e3abc0738eb906fa0c0c58c879d1ef23d045918ecd077e19941e18a650a8e05441ac82b3027e18241fd40a786ea2c5c4f38b1916361de45328adf0b4608c4472879d070e12f411386a7014a086421180cd01a6030405382771516053c1f440899dde3d045918295029e2c7c757808886530ddc26a41a39e822c8c7aa86650db2068c2658359027e0c5419485951e9210ac2e6860883f73d547778f4116460a540a7836d08562c7a06ac37503f62c6c57d8b2316420ed40a780d5163d07ee58c87b113ce29940fd403f80be00fa28bce5d016e399427545159636084458b450f804619fc30a44ff803e1852275cf551d8a3d042758b2285f72c5c6a2838b05f5034618f80d089d70a8475c8ecd0855136e1338eb889a33b14150837d0811115e368804288570c0c33286d9099610241ac8f671ed204fc28f8a21062a18542154197847211641df8665076a065c1b784b6832f3b1414c84570606158c0cb44c3828e130a0a4c5ef0291123e13382070daa01ac09d858e87af3d2c1eb859506520b6411b848f027e0ed418a418996420ef40c444cf822e17d2266c84d0432132648981c9098729c411844c181b2036c15f43c988560c521bacb17163a084458d4371964a2c7c1888b2106ea11941e3834705460dc2096c6090ac6110c096845685472c7c1e482a284232c643bc8a710cce239410844b99dde102225bc4b50c120c0c0cb436b83ca0daa1d4cac5106e2b7c1d444ab963a08544d5856887f73d241fd44a39ee23d2418b8f5b027e3db4198831487f70f5c2ca83fa892b399414c82a1081111761888b2287470d6422e41cb9d7209fa003c71b000e152c1d181ca823315f416a8118891b3514075439b9ef20ca20e5c1cb07350dc62e48370891723644748b3089133b6c2a1447b851e041a23bc55f039911ce31b827a88bf18dc1bd440f896a09fc0c7840e88bb0fec0c043ff896a09fc20443c181da3512054c4b30a860c0c05441979e92065c1e0859506b20ffa229c315027d114626583c3089f08e47aa442b8c120ca47a4859488533d241e044259cba08ba210c37d1d9a0c0c1b0840f898e19941ac86d903023dc41fd44098606199426386d906b23dc41ffc13f07f70ca418a43dd88ba3dba0cbc19709910f5e0cb8f608787187426443c18c3a3d821dfced31dd10df676884b686c33b44774400b801612321accfa5099d0c5e7d28476862b3e9423943099f4e133a173cfa708e50b362dd8b1e83130624590425984b22c92138c3fb163d005e00b8b20849312742de420d84922c720f5c2cd164503d60f5820c80c7018c07a41eb81d607aa12dc49d0ad604f203ec07d059e03fa0d2c5170e9209c2099cb1f06120d641ff83be80bb0174590410d830604ca02ecb2300ba043458f83bd052606ca086c10d05ce2c6a09ec5410b3d043602e8527164502267aa8ec50112115c0868f491eb616541948237027e04f40d28f6d091e3d9c7b4825b08b50bfe287852885cf2bec1ee40058af2181c00242a19d8a0a820becb2108d60fda02ec05d02fa2c940ad8b208543134413d8ed085333b1425b84b31da209cc757836484fb299423e427b84fa0d8414c426387a62c8202ecb2305262c840be8b2516362c5c0eb83d3163a298c02e8169066a097446f805904f624dc2f1425b9442)) (q (ReplayFast.packedGroup 6 0x245c19b84ab0c01009e5908b23163e142402080e50712009c1a28b1f08ca0252072cb1f068a2c8c2a084650071035e024819681a7045c0f683cc80c71e8c0314017963e03840b581671642005c07c8041963e0c44020404f865a07946ca80c501d6155c11180c31dde36745918b1f1d62176c1888465029e09cc2ae82a303120c3c738842502ca33541358397009e12cc07382670a863ae43328ecd01a2068c11c80a481a312b4257864b08e102fe4ed819303ce245c2d280930eee198c10a8601054e070416685db163d026e085809b02d6034205dc41d064217d205bcb1f059a101400c40b38436087c0f540b18a8612e2052cf41096e2c8a044cadf13b6245c4b785b480f31b3c46f8158809b199c0ac8634801f2c84011800f16462c74085804d08fe054c09884de80df00cc1c9404d963a15ec0298353029900662328112801f2c6c7778b2300462c740078b2516422c5c00c8adf13ce01e41688089009a0ddc7398cc103ca36540628d4501d610ec6ea80c30936155c111833d0bde053c0768eaf19aa09ac050848501ce01ba044cf79004a15cc09e407996422c7423f833d163e11941de83f6809b003c592801915be008c58e8b2116462c5c4f3808905a2212c777836f00be25bc1bb8e73198207946ca80c51a8a03ac21d8dd50186126c2ab8223067a17bc7aa8f41041a053c02680ed1d5e3de466a826b0142039c25a8303016e3ae420780791ece3da414a8a1f144216cc161804f1ab629940d088e5014a0bac33084fc8113022459040a19b2a35140758d9d162e03d40c6817281132c7c2328b1d067a11fc1de83f680332c74590833d198207946ca80c51a8a03ac2ab8d9d162e003c59283770bde39cc0118b231dde10ec6ea80c30446126c00c8ec501da053c66a86c7163e3abc07a826b02e61214073837d009a3de428b404d963a11fc19e8573027a12a4253864b012a083c1ea81530ab6014c1b181388033003c5928b17164210ec058836f00321b4458e83771ce633040f28d95018a35140758dd50186126c2ab82231646008c0078eef067a367458b85ef1eaa3d0423f80ed029e052c04a855519aa1b1c757846308d60f54208841301ea09ac30280d30afe04640b982c506c602dc07382870caa3ae406b8f7907fd006658e80a1074a008c026801d003202c41b7800f164a0ddc7398cc103ca36540628d4501d62c5c590843b1baa030c24d85570446279c19e8adf1b3a17bc23f80ed029e02fc1308cd50d8e3abc3bc8f7901ea022413580e71ab602dc25a81c3039607ea050c0b1001e2c943598b17164210ec6ea8af115ea02cc7bc836f163a0ddc7398cc103ca36540628d4501d6030c24d85570446003c777833d1b3a2c5c2f78f5500463d04591820d01da053c13c8cd50d8e3abc07a826b02e6039c25a80b71d7209fc1ff81fb01420b5c0d286d51192181c1c0832713ae094c6ad40b39646008c58e8b21067a15cc09e84a9094e192c58e847f041e054c029840c81632c740a78b1e80670abc1fc400f801e2c740ad8b20801f33046a28b1d00463754590833d016233543638b1d16420cf477783771ce633040f28d95018a35140758557014e3974216849b04461b1426a8023164602ec7bc81f1162e17bc7aa8f41029e111400783d308fe2c7c75786d101b2036c762817d07ee1154059846308ea0df42f48da901ca134c1818205016e399401940b1964202c404d417596420cf422280ef01b2036c25781b482e71adc21f80899b2a0a3435b8431000900ce15086650db2132c04486d5018210fc1cc400f83e22c74590833d0b9611141e9847f01b2036c0be81b50166045c00785e9083e17842c1857f074200ca07ecb1f077a176c1cf830f01f90086103825f004204ec2d981c282c3142c2c241558a220ce207bceb90a863b3419240ed9642084c2b3408d963e176c0468435077a0f1206ecdd503ca365406280eb0aae088c36280f5040a0374732827b1e822c8c58f8eb104e63ae425a827f0606199436c84cb08b218247a483d71eb6165422d82d91eda067c00e801b030d03966ca80ed1b3a063407a828d0d6e074c13a40e181362c8206bc16d071206e2069c2551642059c302834d029502fe213819d0afd02ee25285f2816307142b3406f9e823b141be83031eaa39745918e65016e0a8475c866500de1082053c0c5001500e659185db0622091c308803903a902960e480a5045101e67a08b2304fe116433286090db23d242658595074501be76686d91ece3da4265851f14420d6430a83c90301015609c84c30739010623282a280470dd40a780231646149c59083751646008c0208047893a011c124404193ce0102023c17306a211fc271820f0176192a020c023163e2c6c02f8b1900aa1de458b8add008201e453280710462283448a806f008d010658c8b1b162e008c02a8b1f00be029c02f8b1911ca1de456e896f14ca0d240d08041141a105425e81dd04321a741a780f701f62bd411d87430aea273c3e081fe80df07c456e8b1f12de0dd458c8b21058215b406b847507b20f7c0ba8a6500de0bec58d406f852e2c6c0ec87790462078448a850501c21104547806e814f141451880a5922a08c2050c1a509c20b5a03ccb1911ca1de456f8a650f3a12f40e480e080ab2c6458d877915be0dd4590847f00460d447778cc103ca) (q (ReplayFast.packedGroup 6 0x1342fa8246807300d459180091642036406d863b0da233540078b1700b2005c7778a6313ce3de402f85ef1cba330415d80fb0bf6244c264812b049e102c6ad82c300720114757898f132618ca026c51f0bb6075404f404991ca0132022cafb1baa07946ca80c51a8a03ac2ab8223014e08d411780a11cca09041bd82991d8a2c5c7aa8f4116460d942758021065e070c00e801f0c0e1c6c16b80b08073276c0448284806b33040f28d95014e39740048afb1baa08d400780171dde298c4f38f7915be017c5908f550bde008c7a08b23018a35140758557044608bc01a81a7067a0d0c2c38347059e39c43628045023e059c302823d0c96054c10e808508920cd466a82a5055e097423c8481014202fc1438e6508be39ec14c8303098e012473d8335090207946ca80c501d6155c11186c51dde16846d483b1040a081c150861f0071012624a82071d0e0b741d8835b023a0142022c00915f6375466081e51b2a03146a280eb0aae088c72e8b21006a0cf473886c5001e298c4f38adf034e0b3c2c38343014e08d41178b1700b2005c7778f7900be3d542f780231e822c8c07080550e5a33540228255089236a405082d5055e0814732845f1cf60a64247830308e60a8433286d9099600e426884eb050e3abc23c831280733bbc1e985610b420cd42008417076211e414384e91ee20b647b68f5b1e9202bc02486d50b1e000c0e7830d02a900d666081e51b2a029c72e800915f6375411a80c51a8a03ac2ab8223045e003c58b8059002e3bbc5318f7900be2c847aa85ef00463d04591806d006a05ac0b38605043a154c3258153001a33542248043012a083c75780a1054a0abc231825d08fe120413583651cca39c414382411cf600e424082a51646172c5468aa30ac2168420c866d0c72024410d83ce807302fc762829909a212e410380d30a8500d65918b21002e017c007800914c62c5c02c806d198207946ca80a71cba2bec6ea8235018a35140758557044608bc77789e71ef22b7c7aa85ef00463d040708cd50d8e0284732824106f601147628299060600d472e8e651baa07946ca80c501d6155c1118eef1e822c8c2e583d303e215842d08da90bd2081406a8b2303e20f4c2b085e90b4211940198019007211e42a5816081ab1cb406a854b0a9e025a06ac0d51646013c1e783070922006a06aceaf012a1114134836508c611ac7388401050e39ec76c84c7091e03da01ac055012a0954232846308d60b541628eaf1b520a1c1b2803481a718ac11540bf94c6279c56f89170112027605a8337057601f2036c30700020f4409b83e680ab036c3258553020a027407d81290401013e090811700c60b2a022ca6313ce2b7c02f89db122e25bc04486b302ba02d402280e30c02151409480011312197406981ad032a1562022c9170336038a004c017001e2c8459180230012129c2548afb0c960fac7578cc103ca36540538e5d1baa08d406285ef0a6a038466a83c10aae088c117826b14c609540ec80bf1d8a36a41a2809508c60b1416a846b050e3bbc51d8af115ea14b425289ed15be3d547a08b171a8a028402c86c7040a39941b2829904820c0c2638035004a166c0278bcf008a39747328ec5001e005c7778b211eaa008c7a0806b00da193432e806900b2192c04a804314c62b7c02f847f0bfe083c2a6814507aa054c2ad805306c60e7402a8147140a038c094840b0376264441581ff07c6232407982f280db39c473d848f1d720a8476686650db23dc418b813f062a0cc47b68f5b1e9202bc06a8608808b062c15987770a860bac2fd86651226164c36c858f1ee21b5418b832f027e097c0228314809f166c02c8a6315be017c0ac804f00da1cec32e864d09da174c2db88c913b2083c348814516620aa44b383e2809f062c07f877701f617ec09540459d72048a01acec515f637547aa8f4109d612e42a180c107c1009e36c84a280130d145918afb027a05b42af8009162e2c8c183805f00b2006c082828300c6192c090809504aa118c235850b0a3617440f5401b8bf6144c07d40179636013c7588cc103ca36540538e5d004e2bec6ea8235018a008c2f78b23002e33541e08557044608bc1358b21008a2c7c02080d11dde003c7bc84650bb60ef41668273029e10dc73880e50d8a3b142598035003611542a181a31d9a03b201aceb103ca36540538afb1baa08d4117826b09662c8c7aa8f41006a12e42a180a106c9013e0228027164217bc0078cc1009e298c4f380f5034e09dc58b40f596462c7c188808d077a2b7c53189e708ca176c12385f900320d2c2418109023a2c5c1d7827705ee027c49b82c30506139417589450795013e5918b1f13ce3de42ed861309b22c5c6a28dd50d5e16a40d38d5b016e3b1402740ed9d72028418040dd83ca36540538afb1baa08d4117826b096612fc0508f6706ca02c2022cb21163e0ef40228027001e2c7c58b814f1ce2397466085ef087637545918023002e33540508e651cf63ac40f28d95014e08d40628d4501d6155c111822f04d60c44590808d08ca05dc0b28eef15be298c4f38f791eaa152c07681a706ba0b3c1368e870006356c1038da902920372022cb1f08ca2c8c18885db00820114267833281db2c7c2ed82cd085e00cc219850b077a11940208019026612043028653053d039653189e713b6) (ReplayFast.packedGroup 6 0x17a40ba8557018612bc2568e710446192c2128449066a0a941578401083611e405083b11db23b14143848509aa02a40738eaf00660342002c1691649000e58b800308762c6a001cb171646008c001800f00422c84002825b00b2009424f89ed1636017c01440059646008c007800300422c8408580250942192c24f8cc103ca36540538e5d1baa08d412d8eef1ef208e42f78f41018a026c66a8b1b1b520f042ab8223045e001c0f783d50bee021419a82a5055e11fc2408d45014239c436382051cca1b1473d837b091e11cc0198eaf1d72065c00d86c508e6335477785ef19820014232831301760252002c44b01123abc6ad84bb000a3ae418c80d6803700e476282a1004d001e66081e51b2a029c72e8dd5046a031401185ef1646000c0108b21013633541e08557044608bc0858025094236a46ce8db316362bc457a864b1dde17d407c86050036025412a846505aa0b14757826b000e008c591800f00060084590810b004a1284325825503b22c6c4ed896f15c21acc0498a63122e02241288544800f00bc0b982ab1cca1194757846b1646042c250864b093e13d4278802d1ce2001c73d848e800f399412083651d8a2c8c12d8f7904723d0475c82a1032e3b3433280a5045600e408780071ce100ce1ea85db06221194190808b08060ff2017ccd5198206346a2402d88fe195c029807a804b2c5c58d8b230046003c001802116420ed4012825b00b2017c0a18029835e019c1ab4025963636a466081e51b2a029c72e8dd5046a031401185ef1646000c590825b013633541e08557044608bc085831f0c960ed47778f790472009419e8b9d0b0e0d1c2fa8e710bee054c36282a5055e0cd46a280a108f212041028e6508be141c73d80b3091e0ee4239841d08063b141508ed9075a199423380a4804b33040f28d95014e39746ea8235018a008c2f78b2300062c8412d809b19aa0f042ab8223045e042c18f864b076a3bbc7bc8239012a1194231846b1d5e09ac01281ef07aa17dc19a82a508fe12046a280a11ce2141c1028e6506ca1b140598e7b0772123c20e840305423ae47628ed9004f199476680a4804b33040f28d95014e39746ea8235018a008c5918003001e0084590825b013633541e08557044608bc085831f0c9602542328eaf04d611ac2318d9d076a3bbc7bc82391e82181407c825503b20b541628507004a156c0168e7100ae06c40cc86c50b4a356c6b68ec5024a0e5c0b88e6506ca39ec24782a11d721994766819700720292012c36906ce03c2010cb210046000c58b801708762c6a00dc10b0c9618142fa83ee802f2c7c59183110bb60d04219842f011a0c7c020810b0c9618142fa80f9005e0ae41a5811d075e152c03740138d9e230c276400380062c6a004c307094e16e2001c00f14c6279c004801700be2c840118b23162e016400980291646008c0078b21002e017c0048b1700b2004c66081e51b2a029c72e843b1baa08d40628d4501d6155c111822f1dde279c56f8f550bde3d041a2868302da025466a83eb04aa118c23580a11d5e076416a82c5050e39941358365009a090414c8ec50606131c010803f035e00946ca8cd50bde36a46608205001e016400b8eef14c62b7c02f8f551cba3d04591830d0036212c3bb86850146062c00185210cba1b5431a832f04be356c15081490cca02bc01340258962244c49b840b0b721314012898909121022014c27706ae069c49b884b0d0a018c3d1811101c60b0c17c8941128a010c3e887c30faa0402010c16d0a8212941e981f10bfa16842b8401394c6279c06c80db002609dc1ab8937020a06bc071864b02a6051c14d401381b6036453189e715be0d140b6838900da0152004c0351642008c591803302d6059c0a9821d00420cd40048eaf0bb6119404a802900920c82004ccc116463d04011800f1cba17bc590801700be00247bc80351a8a00cc57d816b02ce087436380211baa3354050804502d6059c0a983350902087466a8da915f616ac2fb82a503ca36540538dd5046a03140758557044608bc732824106f60814009404583ca365406280eb0aae088c0538235045e3994120837b02a60cd412e847f017e0a647388e7b162e3bbc2758045040e356c09d88e50cce1de412286a70c6900ce66081e51b2a029c72e800915f6375411a80c51a8a03ac2ab8223045e003c58b8059006a005c7778f7900be2c847aa85ef00463d0459180e119aa1b1c0508e6504820dec010825503b20b541628da9040a004c026804f1ab60114757814f00660c4c73884791cf60a1c2478494809f298c4f38adf0cce1de4266847d014618d2026c9e715be276c4b780890d6602d40498544802739941208afb1baa3bbc7aa85cb0b560f4c2fb8335055e097423f84791ce202fc1438e7b1d8a0a6424783030542131c33286d91ee20b647b68f5b1e9202bc01c86091d9a3ae4757846501a2004c024c08b0806154201cc22b01820e9a010ccd50012003c58b8059006a005c7778a6313ce3de402f8b211eaa17bc72e8f411646330436880d901b6013c31d8039020a0cdc3bb82830d0a192c18380491ab6013476281e51b2a029c57d8dd5046a03146a280eb0aae088c11780a11cca09041bd8b171dde12fc7b38495004239ec1978e710386053c00e801f1d5e1c6c06e404d808a3abc2ed8465075e)))) (q (q (ReplayFast.packedGroup 6 0x3a003c0070022040c1c182bf07da18ec4b88203080e0eca008cb1d122e298c01d8ae50522003e04e8b1c801700c401384370765001e2e483c704b211bc2808010800b00545908465031233040f28cd50bde0f04116800b007a2c8400a814f1baa088c02182731d8a2c6c58b81d7163a0164003804f1d62149459289e7164611740108e5d1ce21b1410883bd08ca3bbc7a08303002e176c01b839f1eaa01240b280050b0200a2002c01516420ef476284651dde2c6c75883bb056210dc0024007964200541de8465004a2c8c02d801516420ef42328025164600bc7aa8e5d029e39c46ea8cc103ca33542f783c1045a00f411186c50016010c6d48b1d16362c5c1398ec51dde0dcc4f380210092356c02a86b70b0201147a083031a8a006c4f38b1d00b2075c4658a630d4200ac02f80070c7a0aec489840b036e262c4c78027001d006e758801d06ca00cc016804d00361b64228405b847e13ec0f8863b09820c8420c83f0809b005459083bd08ca00940178f55029e39c458e8ec51dde2c6c75883b304e210dc01383050099013e5928ac50bf60f6a024cadf14c6199c3bc88e5002611f431a4005804e11ec002402f863e0432002c0051d9a199403986d90c12132c221804f060a018a012cb21068e19aa00acb23004a00545908b25067a111406c80db0c7603ba012c015162e00d458d4015964200945928015163a298c58b8b1f0076276c58d8ae500621acc0eb8b23037a0f4c1c1863d05220aec1c2854500ee02d40f9853c804b2c5c58f801515ba25bc58e891714c6090c01d89db03a22c6c0eb80410c7a0aec003838501fd00565908b1b162e005419e8035164a0f4c22280d901b62c8c0da863b03e900567628eaf163633040f28025091a08b40058dd5005e2c940b48e5d046a2c84591803d0bde335458c8da900aa125c11183730d6e039c02483d31ce23d040f8824b015a02e416d8f55095e12b42f4864b066a112423c8401054a0abc76c8287002900d60eb88cb163e1a84562804100ae0f6c4ba86910bf60bac01a806e80af2c8423f833d163e0f4c015806f0aaa11d4036401587620052017cb1d16362c5c0eb8b1f158a019458d8b1f13ce0ea4578883715be2c5c0208b1d14c639c40eb83731d8a3bbc5908cc103ca00946ad848d045a002c7578dd502d200ac66a83830bde016415d8e5d0c7a001c11a8b2312263d0420583b51eaa03246d4803d005e0154111849b0d6e039c2c08049020e0c0c76683610cca1b642288d4500ae01d430484ff0179015e2b7805700ce01a47b68f670a3e147430a85b308b60c6402d406587b601642fd405780ae019c0348f6d089e0f72017ce871d1201ac09d82c7051e25a4176802f004d00d623a8034806739c426d4025806600945928020806701e458b80250066058c590833d00ca1a4423f83f680cb2c7c0128b25158a0f6c58d4033964a077c465879d163e2b144f386a103fe193432485fb00ca03a415a83e500da03fc17589c11392031c17e844d00662cc42ec80aa80f3009458f8b25158a2c5c0ef8b1d00b217ec1ed8b1a80eb3abc58f8609092639c40968b1c80e710a4228804f027e01d418a406d81d21bd2031c06308a5019659289e715ea2b5c1bf4025962e2c8c000cb1b03ae2c7c59083d3000200ac032802b1642239435681f100490196041807d052203ec06686c303e20b6a000cb2100f20f4c58d81d711ca1de458f86a10706020c03e800100e6008403d86350e3e1bfc036863302c601ba000c38316420f4c0eb8b1f00ca03fc03e8291000e03ec0958b1d0002242448281a700de1114361847501b60ad40c182da81072c8436686d1066a097423f806c80fb00d41db816300de2c7203dc1f107ea061203ccb1b11ca135c34c81f305bd01d6031806704723d542b7406f80de2c82038c08717820542037c33d0a9101b658e80fb05760a2a032c8cb09d901561e08074809b019476683610cca1b64031804d027e01547b6812d0add01a60268055027d014639682bc802b1b1422a8543031e131c028813f05ce018c36c8eef0cc9004e03480128023004400a829a80cf3dcc1cd40639ee20e6a02bcf4908c101567bc814080a33de4184404f9ef20d62026cf7908d10126135837c808b0a0425940078522001a00cc0191641010e0c88424808320dc441815e807f2c7c08585db008217d405b400d964203640064039841608241f940358c9213e2019c809101a0c6a014cd5b005100be4e4848a804f1a9c013402d9d8a09cc2a1401f964211fc383401d8632007400f80fc8053375406f8d44802701c441b8012804f1a6c39c850c804b0fd416d402385aa140a010cb1b106e2b7c174859c80373b14139812680271de447282fe801f020c07f400584e609fa001cb1700062c940f88b2300062c942e58005093e17b42234005800a2c6a003c0fb057604aa002c003164a2c8c00287a70b96003c0108007000a003c0018b2516462c8453185cb15f22bcc36788df0026098c16f8659003601e414988b302b60cd40c5825d0eee1dc426e85d700fa139415d8a1314321ab406540218d9e237c02c863104c624dc24c401b964a172c09a84af095a0de2003c003164600141498370800b2c8c01180031642149c7bc8b251baa3d542e58f41198207946ca80c51dde001466a85ef07820f4c0ab80ef0172) (ReplayFast.packedGroup 5 0xc59040119646023c002400f800a14fc590400980122c92006cadf1649002e2fb8b2480131a440008b21019e002c58e897512ee002458c811b14da0cd40b78b1a8017000459080cf03c5002600480011642033c4bb89750d22002c57d812f001a093458e400d80022c8406781e28017000459080070a7d002634885970001000e58b800b0f4e2c8c00080cf0012018458e800308da0f4c00581f10b9619645318a4115f6009419a815701321064040400b800201841e9800102d216bc58c8b1d0cce29b406784f703b60764178800b04420b94119400b84ba0cd2004c00107a6165a003cb21019e11b410b4003834e0b2404a4001800e2c740a780011646002458f4001800e2c740a78b2100062c7c3508b17119600140008b251632002c0038b1d1646011c58d8adf0026010407f89e704f90026002854102da001c58e8573067e2c8423f81cd001212a43258095003e1954029836304c1002e0028007163a0cfc32684ed08ae07fa003c007029e001c0008b25162e2c6c01a8002800f003c58c800300ba0014591854102da2c841a2800b0622176c00383eb022a0ef42328019001a180c01c80db090211e4112872d0712012c352400b80022c944f38003163620dc56f8b1f158a017c1c78b1712ea002a007c003001e00145908345077a1194006802500222c8c2a083890aee08941994011800a003c590866707d61b441a2801904ba119453886a1162e232c59185410622001c18e864707561edc18581f70585003e0018001164a2c5c0ef8b1f00b2013c58d400980120012003c005068a00341f580db000a0c441c485b8800300140008527164500060008afb16420014007800708c616441e981f101b2036c15b807f002215cc0b6835f00460142008c00f00022c640028b17151a28b451e80710006053c58f86a11196015a007c00f000a149c591400f800a0cac0008aa3162e2c7458d80030706002e02c863c8003000402e8002800300140008b21068a003c1f5800d0032036c23c82b7001600140b6811503e2173c39684e8801f00140008b1f001e00442528b22802300140b68b21068a002c59083d303e202e40bf872d026a17a42e38096801f279c00183a91635002e00283450a7611da000cb191646000c58b800b029e0002005cb1d04222c6a002c0050005001e59083d300dd001602e8015164200142328188800b00540a7800516362c742258b19002a2c8c0038651164200fc01d8b1d164a279c328833701ca085421b83db09de0b32003c015029e0054591831116420f1c2328025000a2c6c58e89db0016001c23283c7163a245c4ed800b14c62b944f38243005e)) (q (ReplayFast.packedGroup 2 0x1c00540178002033c34881b28007000c322400980060022006c0030019002e001800a802b000c0f44013871a000e0018b20800b2c6c590800508da0044009833b019e005c00a82ad0ef2299400784f7053a07f40ec833d0b822c7200bc0150022004c19d8005164214fc53284f702dd005600380048027) (q (ReplayFast.packedGroup 1 0x2458d800d0006001c009400b963600540f98001001e001458c400188720002004cb210016002458f40078002033c15680068017005c0048010800f) (ReplayFast.packedGroup 0 0x59080010006001458c40038016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900400100000000000a000000004000000008020000860100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900400100000000000a000000004000000008020000860100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900400100000000000a000000004000000008020000860100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 54, 59, 77, 87, 122, 157, 159, 204, 218, 228, 231, 235] 0x8900400100000000000a000000004000000008020000860100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
