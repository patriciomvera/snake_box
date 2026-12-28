import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4294)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xf21642b819) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43683d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1857032aa)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d6394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1101f7)) (.fork (leaf 0x10f1a5) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16c6d129c)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfa1b43284d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f470881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c8e8)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1b616c2984b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b634c6585b)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a631461883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2bd)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1776e75cc)) (leaf 0x17a2d459895)) (.fork (leaf 0xbe16c2b81f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16629451883) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11b806))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2102202402803004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x160eba296)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61742d853) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1101d9)) (.fork (leaf 0x2022043f861) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18bf102ae)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xd619431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a815) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1508f0)) (leaf 0x1e62d459893)) (.fork (leaf 0xfa1742681d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x5a034)) (.fork (leaf 0x17a2c45682d) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1686c929a)) (leaf 0x1822c456831)) (.fork (leaf 0xc21742d84d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45a839)) (.fork (leaf 0xda1a432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e6f52a6)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1181df)) (.fork (leaf 0x16228448889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12581a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb6294)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b21642a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3783f) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1887092ac)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xce19431823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc31853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x16f6d729e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1656c3584)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b616c2581b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b435865) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1722dc5a839)) (.fork (leaf 0xda19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x117197) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17aeee2a4)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfe17c2b84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a2334658c5)) (.fork (leaf 0x1021c437869) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc558a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc576)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x2022043c841) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x151872)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc217c2b84f) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3746689d)) (.fork (leaf 0x13e2444788b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde19c31827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021e42c839) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x6704e)) (.fork (leaf 0x1da2f45682d) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1696cb594)) (leaf 0x1121b1)) (.fork (leaf 0xba16c2a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19623445883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a839)) (.fork (leaf 0xd219422825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x10e1e9)) (.fork (leaf 0x1722844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x181efc2a8)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842e851) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x202384688a1)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3746688d)) (.fork (leaf 0x1e61d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2b452825) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x15222414809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 52 7 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5294)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a432849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15687c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe619c32863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1181f7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f86e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21742a81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10f1c5)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x164ec2582)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b616c2981b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f636c6585b)) (.fork (leaf 0x18624c41803) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x63e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e27c4b817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1528f4)) (leaf 0x1722d452895)) (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x124898))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2402803004003004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(finish h)⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1616bb574)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043e841) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4d897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239462865)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c234466851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc217c2d857) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1762744d81b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021e43a839) (leaf 0x12a824))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x5d03a)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x168eca592)) (leaf 0x1e22c456831)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722d454839)) (.fork (leaf 0xea1a432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d239454869)) (.fork (leaf 0x1722644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1548f8)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3346284d)) (.fork (leaf 0xf61d439853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21a433829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2844e88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12222408809)) (.fork (leaf 0x17e2c45782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14b866)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b617c2e85b) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x104131) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x2022043f87d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15787e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1706d929e)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc35867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee1bc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x4f01e)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x165ec4586)) (leaf 0x1e22c457831)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19224444809) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b43582d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc39867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1be17c2b84f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10d1df)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c434831) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17a2d45683d)) (.fork (leaf 0xd219c32849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1422744d81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5388f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd578)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1b617c2d81b) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x12622c41803) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x18e31461883)) (.fork (leaf 0x1d61ec35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2b9)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234448851)) (.fork (leaf 0xf21d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee65ca)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc217c2781f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x72064)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14e8ec)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1558fa)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1021842c851) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61d439833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2d452825) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x104a07) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15deb4566)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f42e83d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21a432849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2744681d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xd619c32863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d639471863)) (.fork (leaf 0x16a2744a893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16ced229c)) (leaf 0x16e2d459833)) (.fork (leaf 0xc21742a84d) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20238460881)) (.fork (leaf 0x1762bc5582b) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x164ec2298)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e26c4781f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2bf)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x152874)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x124818))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb296)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1b61742d84b) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2022043f841) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x18c7112ae)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe619431843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466891)) (.fork (leaf 0xe618c29833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x172ede2a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742681d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xee1a433847) (leaf 0x11a804))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43a859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x168eca29a)) (leaf 0x1622b448831)) (.fork (leaf 0xc21742d81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1922a444809) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1d239464869)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x154878)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1be17c2781f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1a228448889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3346288d)) (.fork (leaf 0xf61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x18620c21803)) (.fork (leaf 0x1de2fc588af) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15eeb656a)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf21642a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf61b435863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1c619c32863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61cc31833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16fed829e)) (leaf 0x1762d459833)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744888d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1a433863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1762744d893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x87)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 49 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x165ec4298)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc54839)) (.fork (leaf 0xea19431825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x153876)) (leaf 0x1ea2d452895)) (.fork (leaf 0xbe15c2781f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c437851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd296)) (leaf 0x1622bc56891)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6985b)) (.fork (leaf 0x20220430841) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4781f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2b7)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c31823) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc217c2b81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e2444788b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc33827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e86c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c23746d89d)) (.fork (leaf 0x1962ac45883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa33462845)) (.fork (leaf 0xe21b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1101e9)) (.fork (leaf 0x1b22844c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15587a)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1021842e821) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15e6b5568)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xc21642a819) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a432829) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1568fc)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xce19431843) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61dc39833) (leaf 0x12681c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14f8ee)) (leaf 0x1762d459893)) (.fork (leaf 0xc21742681d) (leaf 0xda19426845))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1656c3298)) (leaf 0x1822c457891)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1b432863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a6ed2a4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021c43786d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1822f45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc296)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1b61742d81b) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x118a2f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3945686d)) (.fork (leaf 0x1be2844f897) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2b3)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x173ee02a0)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc217c2d81f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744c821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xde19c31847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e434839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x6604c)) (.fork (leaf 0x1da2b45282d) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1696cb29a)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xfa1742d855) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d44c839)) (.fork (leaf 0xea1a432825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b22644a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762b45582b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1816fb2a8)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1021842e859) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023846f8a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21c434867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744681d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45788f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 52 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14b8e6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xf61742d853) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x10e1d9)) (.fork (leaf 0x2022043f879) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf61b43584b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1578fe)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd619431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1111a7) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x150870)) (leaf 0x16a2cc51833)) (.fork (leaf 0xfa1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xde1a433847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x5602c)) (.fork (leaf 0x1622b45282d) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14d86a)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742d855) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15226444809) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b435865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822e45a899)) (.fork (leaf 0xea1b434865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17def42a6)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1101df)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd219c32829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c4578a7) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c868)) (leaf 0x1622bc56831)) (.fork (leaf 0xf616c2984b) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14622c41803) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19631461883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1be2844f81f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619c31843) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1ec3585b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16bed029c)) (leaf 0x16e2d459893)) (.fork (leaf 0xfa1742d81d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b42682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x184f022aa)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x10218428821) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d6394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3344684d)) (.fork (leaf 0xf61dc39863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10d1f7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43d86d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2faa199c16f0aae07ba13dc27b17a909de13b8bd4865f26fc42c86cd0cf90c4e4de818486232f641878c4d06c50c3e1b38bd885030a045ea430d863a0c5c0c1430b835a21343b58764861305bc26e4307909a0c165ad8b3e860706b43b587b10ec90c061408c3d04f50bfe1f983ef030d0bbe1f885b707c50bb647188eb17d50bae5a28cbf16810ba652e8a6117d50b9e4fa89f903190b965e985bf013a08c2094c1270252061a170cbd30b82028411842df874a0e8c0c142dd97a608ec616823685b30e641cb818285af267c51742d586da0dcc0c342d1a12a4292113c2271dd90b361138eea8597089c77442c9844e3b9a163c2271dc907560ea8dfe858b07546fe42c383aa37ea160c1d51bf10afe0ea8df683b7076c6f842bd83b637ba15dc1db1bd90ae60ed8dea856f076c6f441e183c2374a158c1e11ba10a6e0f08dce853307846e6429183c2372a141c00b1b8509b60ff8d6c84d307fc6b5426783fe35a2131c1ff1acd095e0ef8d4a83cf079c69d425583ce34e20f5c1eb1a5908360f58d2a83b3347410681d91a1d094e1068d0a81532f2405440639792018a128cbcd014611ac08c424f873e060a126cbd90aaa092e17e835e848f205c3b887e28483001c47188b1123508ce3a8875317d508be0d28687135619f2116c11d179908ae77f8f0104530bfc5ec42279dc200047714225811a021a111ca8915160612110cb9f15d100ae5eb833b00560d0a105cbcf0fc631bc3f041ed9a8635140f1c69117a1029e35280a717a507866e381ad1b91076e6f28de702e31e2c5e9817117bd075e6ea8c291bad06667008e0303321eb45e741d59be606c46fa40e18daa03845ea41cf9b6636c46118d8681ff366c07f8d9c8017002c6d68d9b1b3a074400581fb03fe36b40e78d5d1ada35fc00581ff03be36b40e78daf1b2636546c38d7b1ad608846ad41d19ae2307c6b941cf9b3a366c6a98c131aa9002e11181d503fe35bc0fd8d6103da35440f38d4103c607440eb81db03c2073c00590a321423342005c00b19bd073e0e78cec83c3078467b41db83b634120ebc1d71a2907460e88d2483c7078c69941d583fe07ec0ef81e703d6360c6c28d711ae635b46ae8d5f1aa635546a68d3b1a5a082c0ec81d51a1a343c6848cfd025e33ea105cd1d1a2e3464083820a844707fc0fd81df1b2e36646c3821f1afe35b46af82219a96350c6068d44843f361c6b88c1b1ae508361068cf9031e33ea106c1d519f9082e3908bcc83ff358c0d78d6483f7077c0f68d4e83bf07ec0ff81df03b2075468f8d211a3234346878d0919fa049467d41ff83d634ba0fdc1e71a7907b60f681eb03c634c20f6c1e71a7d07ae69380031a51079e69a81a51a6d078e0e881df1a4507460eb81d11a25075e0ed81d71a05076e0f081db19e907860f081e32142427c66741e3801633720f0c1cf19d5077e0e881d91a2107460eb81d11a01075e0ed81d719e5076e0ed81df213e427466641df8016336a0edc1cf19d107660e881d519fd07460eb81d119e1075e0eb81d9213a426c66541d9801633620ebc1cf19cd07560e88cef03aa075c84c9097198d075e0058cd483ab073c67141d183a2075484d9099199107560058cd683a333940e7cbc919c1002e5e28cd280130024636800a83970024635800a837f0024634800a837b0024633800a83770024630800a800f0024621800a800b00145fd8006836300145fc8006835f00145fb8006800700145fa8006800300045f98002835b00045f88002834b00045f78002831f00045f68002831b2f2c5e38be6830f2f245e28be4830b2f1c5e58be283072f145e48be08303002c5e1800882ff002c5e0800882fb2e2c005417b9712002a0bccb21001505de539800a82eb25540034173929e001a0b1c921000505863d0800682bf1e7c003415b8f3a001a0acc79b000d054e3cc800682a31d8c001414f8d72001a0a6c6b5000d052e3568006829319ec00141478ce2001a0a2c66f000d050e3368006828319ac003413f8cce001a09ec665000d04e63318006826718ec00141318c72000a097c6370005049631a8002822f001c31880048227001c31680048223001c31580048207001c31480048203000c313800081f3000c312800081ef000c311800081eb000c310800081e3000c30f800081db000c30e800081d7002430a800a81b30024309800a81ab0024308800a81a30024307800a81930024306800a8183176400440bf8bae002205ec5d3001102ee2b58008817311ec00440b788f2002205ac477001102ce189800481630c3c00240af86120012056c2cb00010266163800081270af4004408585720022041c2b7001102060c2800480ff060c002407d82fe001203cc17d000901de0bd800480eb05e4002407382ee0012038c175000901be0b9800480db052c000406b828a0002034c0bf0009019e05d800480b302e4002405381660012027c0b10009013605780048093021400040478106000201bc081000100ce03e8000806301e4002402d80ee0012015c073000900a60378004804f01b4002402580d60012011c02b000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x91e1238bce85670a8c159453396b22a1459f45319b661d2c6d8452f8dce211c117452d87d230441f1452994563224519427d97aa0ebc619827c82432f4443b8c7b10e9029e053812089bb13745ef452590e62f42290c87117a1147e003891a8a370004492451995422f720dfc1bf171d072e0e586048a2b232c5ea450f918e2f52285c1af0d7d02a605280a8859f00041674507800619da282c1bb14f505560d681548a070694043433b86762f5a27cc18f005d0ce619c8bd6862b001418a44df89be2f7a27ac4e717bd13962728bde89c7138c5ef41cd839a2f3a0e3c1c7179d01ee001807a8387070c5e741c983922f3a279c1ad0ec908d611a8bd2846f08dc5e9423984722f4a1b0c36117b10d0e1a18bd686830d045eb433d867a2f5a278caa517b913be3f08bce89db1f8c5e744eb8fba2f3a274caa717b913860e58bb486d30da45ec435f86be2f6226dc8cd17a913564378bd089a72a745ee411b82362f3208cc1191799133e13e8bd484ff09fc5ea430186022f52266c73b179913260d2867c898f1cfc5e644c58e6a2f32261c73d1799130639b8bcc897f233c5ea44bd8e722f3225dc8c917a912ce4628bd4866f0024305429b89e613e45f4426797a6228c19b41eb835a213c10987650f122f4a065c29b019636ec0e78db11b6636f43a58bcd1b3a36846c581eb1ae203846b941d19ae21b946b940cb8966099c6ce8d9b03a2099c6cd84b3019607ac6c68d7504c611740f68255041a11f41298d07180234220e8cd871b1607440f540cb9ae2032c6b944b997aa231c64b88ca838b07145e7432b86560cc40c144b797be17245ef816f03fd0cce71a881f1c6d00c601880270665047e08f8bcc88fb11f468d426784ce3692237c46f20d112d623790668967099c6d341ed83da351a22ec45d1aad12c65eb804300620cf2257cbd1114a21ca256caf715fa0d4a255d045208e15845ef44a98aba15445f444a79ea60dd47aa44a59d1222a474540af97ae0cec057833c892b20ac104818d092700140c344919d8e0a8c762448f9d2e3a647448e8b1cfa30fc73a433f867e2f5a246c9051189122e37088c489130bf4273448797ae0d0c5ff833e890b05b44808bd289072d545a78bea89032f6418c8465082111fe5e980a3070b172411842ab8f621ee40c242a392122f5415182ab17a6244c5e6436597aa0a241d7427997aa0a2413c8283843a086c0c142698d461cd212bc36517b108b63e487cb0309087e2708bde83ff157c20741fb831e18f20f0c7c50f7a06120efcbd116b21dbc43741db9356269c0c24123979a08b4608812283af0fc41f68be883ab3d4c1c28f5481ff28b465b8a288017075c23f81d503b6079c6f181e104d2095c00581df03f607fc6e18db11b8a35c410f80ff1ae636cc3758d4481ff352c6af80ff1ae635c46d98db11aa6355407e8715179903fe6b68d5b1ad636046c980ff1b51095e12b8d7b0506073c6c742698506073c1348d931b56002c6e2447f833238320ebce211c3e11fc70781d71c2111fe0f38ddf057a0b14158c1991c15079e158847f04ce36ac0f382691b2911fe6e082671b4a366c6ce8dbf1b6630946d8426783ce36446c7821f03d707646bb41e783b2095c6be41d984ce11fc24081e703d611f40ec448183da352223fc45d1ab111f623e8bcd1a32198468b447d9a2e018468c447b9da6001c76a44799e1a001478744779e36259c78e44739fae0dfc7ec447197ae11c45ee903b162e40f2238cbcf2076152c81e446f97ba4194201906288db42140e5908684db4234004908e84d3095c6c0826d08ba07ec6ae425784d211b40f6825688db11746ad41999c0206645ea87cd1c0508c61188bd288cf2f445ac877710dd11766a980a51aa9116e6d88db30eb21d5c0c6445796b221045a2445585ee0cac167445397a21ddc5e88b5911da21d2227c68910f1110e43a8bd088831b0c322863c887f05c4052888d046110e636086c3030910de34581a513621a4c1bc4433a03e13dc810442f90da2f42211cbd70a9600aa210cbd3047208c404d8187048608fc5f4441f8136061a20dce891d1622e45e8424f8736093a11dc23b17a510665758c9915e510465ec82d5030e0154188440f85fa1372205ca7f15020612204c7df179d10165ec846b00b60d7a201cb6917a110065e6873902960ffe3a2818c87f714ac29a8be887f304a40c3804101f50f760b6823087b70334067818287b32f641bf836887af001406080bf0629052e5e6873902961cd21eac2d506790f4e54f8bdc87a32c045ee43cf85aa0c3a1e6cbd5054a0f060c58300877f0bf45ec406180c22f621dec75b0eba2faa189c9bf06250eee36689bf145500d601a8bd686c70d8c5ec43b99c763942090c12117990d4e5b78352875f09e45ea43ad8eda1d920ded04f037a41421d5cc3b04f10ea65ea829d06910e9e7d183f51f4904760918bcc814f2f34607811c814b02940538bcc873f3ddc7c543919fc606ec7f24381a0de0e021c1c89d17a50dae1b5907887030dac83b437f88da2f621bec73b18ea1cf21bcc6c10cf90dde40c881d17d50dae83981bf20e90d561aa8bcc86cf217442d818486bb2e645df43558e6a320439b435396ea2faa1a7c7ab17aa237c48286c5175a23221a4cbd5042609da1a2c7ab15e90cde5e9889d194a225219acb6d16e6)) (q (ReplayFast.packedGroup 6 0x14960c281e10f0618a20a9c4d502a61492331c2f9059d11362268bd681130254044465b9152076232bc74f0e9a2faa32ac8170f0e20521bdc37b030d19462df859a8c9f0274043464d902e0632324cbd1114a1a340ec45219f0608367cb8fac83b32f442908c8b0a49073e0ec81cf0419191e04785de8c5b0a243168bd08c873d7431fcf331e8d07e671a81f91c6d18a611186288c7b2f7c10f8c4d09c918ee80090128c73088c59f4409881213ba31bc2b1058918d671a882b1c6d18ce72f8e6684cf2f4c3c382668423083c1088182852f0a5c13d46318ed60612146ce35104a38da143c28d050e2fa2317c0a507bd189e45086268c5b1ddc5e7462b89e60612314c1850ece13ca313c8a717d518967cd8fb08113022428146239dde0b8c7784139828204e42604349853e0d220a1c4eb028613b2310c2ab15d510266458408879b2f5414483cc8c3f22940c6461d914a142a30dc29f179918663d287a90309185e34184c88c2b0f4c0ac84e88c272f5413b8c31099d18462638c7d0979183e5e687430d321332306c69f0991182e34788e90e1118263d587c706ca2f3a303cbd5050e0a5418045ff97aa0a1c14984ce8887237c2ff414d89aa0534221460597ae14e4022833a8c0716f42e58b3c8c0323642ffc7a711a1041605281050989064e0c981828bfb029405184c48847026c11a402b8056108c58b8bce82e713c40b983d28bf317042e78b3c893b127424b8bdd0bdf2d6459f423b97a608e460a823a8bd7029434f83e28bd30b4c16745e585f60b3a0f8c1f103ea0bfa2f0c4a1093e060a0e1c1c3185e07122efc1f103ea061a2edc0df08c210b2201c40317b917665ab8a7d167d175e24d85ba8bab2a1454381848ba72e7c4b28a288ba32f5c22645cd9f620e9a2e1c37517ad16ee5ef85c902da13722b5cfff20210b267f98fcf0591154e7d48fba8a9f3dfc7cc454d9efe3e4a2a3cf591edd08ae1158f4288f73cbc7a1447788f611da2a2ce8f1d49150e7478eaa8a830b6473c453d9cc639e229dce631cfd0afe15f8e508333066471644919c2a38b223cc1991c4d0b1e70a8e2685730ae42a98f9485730ae42a78f80857309542a68f7084ab09542488f5a84ab08ac23c8f44845708ac12a82b9058e3bda115c22b1e61095629d82550a8e3af229dc4950a8a3a9a24ac4750a863a4223ac2d90a8239ea16cc2d90a7a399216cc2bf0a76394a15fc2b7057e38f215bc199056e38a2112c1a500260b6411241998522066470b402f801e00340c7805b061a00ba043c1a5019a0234108808688e32094100849486f326ec34181a510a21a7c1bc446f97662e02236cbb3157502ae23a80aa80cb17f403241d983b215aa106c1d91b4208342388db885230764148846d1b4506f60de846e8ab315642374567837a159a2dbc5590acd16d680e902c8b67406c81645afa03a40aa2d6d01b205516ae7fc900a8b533fe480445a79f8e0b322d2cfa11f6d16867d08fb48b3b3e7c7da45959eee3e322c9cf4f1ec9162e7a88f668b0b0b0c79d42279d62089a2c1ceb3044d15ee7438e9a8aeb3a1474d45719d0e3a722b7ce5b1ce1002e0058e488adb002c723456b9b420a420ecc56b03b235e22b5cd751b1909b683e826c858b41ec13642bda0fa4202158d07b2101032e0658e3084a7032c717400b8196002c71941e784a63862065c56b05620b1415e80cb03ce37822b5c2531c3915a61298e1a84db41fc136436ba0e20daa237d06108dd159e82f846e896b417425a455ba0b612d20ded0390379156681b81bc88fb40d423e4473a06611f222ed03108b90b367ea82cc85973f4c16543919fa20e442398fdc87230e447f445539efa153e7b6854d9eae12467a0847984563cb2161cefd05850b0677d82c085773be415d44779dea0ae2115c2c708ee11e4779822b1e0511e623c8f1088ef11dc78f42279d86089a14ccec10531098e75f826288f73aec12a42c78a8e0b1c23d8eb909223b2223dc47b1dad151e75185459d1a150e73b85419cc214f6727853b9c720afe71282b78332384a148cdb7041906662388199057e0adc6ec8db5052106660cc8e0488e3367c236cd751b1107b668481ec85a3341c0f6426d85a209b4236908a84db09b484942d185a211c4236908888e309b484841bd837a41342389042837b06f482b447d88fa412c238904088fb06f482a445d88ba4124238903e88bb06f482942cd859a11cc7f042cd87223fb2165c2cb08e63f7a165c3911fd50b2616484731fb50b261c88fe685870b0c164822b1e150b2623c8f18858711dc79342c185820b0c1158f08858711e478b42c188ee3c9215dc2bb058208ac78342c188f23c5215dc4771e450ae615c82bb04563c1215dc4791e250ae623b8f20844f089c15c84911da10ae623d8ede85330b3414c84911d9d0a6623d8edc84c70b2c13184911d99098e23d8eda84ab0b2412a84911d95095623d8ed884a7094c16180cb1bba0aea129c1991c11083610682c105720a646ed420d8332381a0f6c26308ba07b412a820d04a611f229bc77d17a1127624e8bde89cf2a1c3b7884d09e5122e5ea8905091512265ef85bd09111156578856117b10006000845481870694061809d010d11060c78440877f2f7c58f83bf09cd0eb60d683ac86bb06940508086801300241ae4535834a0de2197c1a5065d) (ReplayFast.packedGroup 6 0xc8424c82fa8883197c2204433a03e4084219875a8ec31d845ea47af908a1dac3d784f28fab0b8c5e389428923125424847d394821b1c51747d1870e19b23e7c93113a51a8641f86a08f9b214442687cb92ca258c0c241eb83d62f423e4c3bb044502ee05d8be88f87126424d81828f7f212459f47bb892e2f7a3dbcfc305950c1e545830689f3017427c478597ae2fa429f87848f6706140f08789107a1e82331c5e10cc51eb653e8b57168d1e764d1879c8f5303940c147a3979e19142d347a18ede13ca3cfcb6509c11e76111879a8ca3084c328479b96b61cd642087348f3317d42f98768885f2f4421784d48cfb2f444768777085e19f23bdc77b17b91a8634386a08f2f119421642d794820b5a3cac0d701b6060a3c9c40b0831113622685a88f230bf45ef411f856e0afc1dc81f91c4504765e6811f180e04723c7cfad0f1b1c2c7df83908f172ab4810464d903619323c2cbd712ce0d0c35a8bd88f07057c0c641359b6636c409a86d71799154e20589310a350b262a982c8845b258c11645f58bea2ebc5ea44b397aa12cc64184da8f031d940c2896314511dfe3668683107e1a823bec191032a060a3bdc77716020f4a217cc9d085d02c605881868ef339f474947699466321451447678446258c28d4009922a00223b2c9b3136e0612350c9b70d4213221cbc39705a60c5c331432783520034193803b0ebd123e74c848f1ce639f23b1cbd9063609323b0c27f183209da1b1cbd904ae312c1b1437d86fa2f323afc18307b613e23aec7a90c8a07ea3adc4fd17d11d564d48753948228aa220c7a908811d465e985c907b912c606b84b08de73a243798e8a8e9f2f3c14481c6840f2f5c19f8c450679080e101820717d112c604f8502888f111c5f440af815e12c40c3474d8ba228ba39fc6cf20091cf617e852c8e7731141e347398cf62f7c39bc16d0c7913fe27f8bde8237046460b811a8a6f2f7429b84d28e6b2ddc5a4473387ca312c1f142e385c62f5a0aec15d0a311cc61e58c0b07891c9e3938bdc8e5f0b5419f472d91b62f42395cbcf0a721c92394c67b0006061a393c519191a13a2392c04503890f565eb831b07a902d605a8be88e4705ac26e472197be05940aa807d043d1c7e5ac8b488e372f4c11c8c0f046918165eb844b0c09174e51485d30e351c76101820703ad1c6e4b183668e2b0a8c480871517a51c661898b488e2b028c11846af8a6e2f72306c5bf0b9e2d1210ac6db0c190826357821517a5080671a8e37040208240c3471388d61a9e05183de87ff1d0c1ff460196b22f72096c1c500ee071a095c12b025a2fa217dc38905f617a2059c0b3030d169e5e78777160213aa2b4c9050c0110362e8837f081a28ca2accbd50da62e9425c44ab8d8a12fa168c2d10ab1113622685a685931a9c22682c888bb0b4422e4391889a0e4224ac4ab0ad111de31184768577188c15d41ed895607b424a8eaa8583188c16045858c461612129c4ab04a5079e25581e6833307b42558198819712ac065422b83da12ac311822a8a8312ac0f6854088eb12ac0f68474857307b431184ab057109560f684ab0c4609547b7447983da12ac23c470f83da12ac24a8ea4857f12ac0f682be856f12ac0f682b6852312ac0f68290839f12ac0f681ce85b312ac0f682d91cfd15be005856e8b6f0b442db41bd85a206f22b3c2d10acd11f6168847c88e70b4423945ab8d4e16aa2d4c6a70b510b2e22682ca859b11347e482cc8e171a9c7fa46cf8d4e3fda365c6cb0d9e0612383c16d02a91bae17d83de833f236c375419d833a067c0c1448d891a2f52382cbd504fe308414041a7834e06a40c146f9891e397473346f795ee2bf45f54401979a044c32e84008de722dc45a818c8de30dfc5318bd905fa0f7a376cbcf0512065c0e246eb920a1f0446846e9935e26c40c2404197ae0dcc0208340864b11545ef431f863e0c940c146038c061724373c85517a51b5e6d9874b1b6114867bd83a70a411b562ea818512622aa234dc5d50d360612361cbd503421b0614e827e8d7f407c33d90208d7b07b425582b706660ee235dca410da228aa35cca7d173e2d1a35bcbd50512065c14046b586de0dc45f446418cb219040fd46b3894e3d1c7948f328d633d747af84a71e5211ea352c36b0ab60e0435246af90862f42280c50117bd1ab622f838707bd1aae1bf835e8d372f745ab856d92620f4a005c4ab0ada1aac71186a90d36002a355c25300151aa60fc8e0e8d4f3fbc5468ff0895737545ee85371bad0b462558bd883db1a9c0f6865305a11a9e5e78bd705a2012c0f646238c462f5a226cfcd089a3f2a352d08304d91a6e0f380ca8d2b1b6c34e84c88a4f065c2aa85268d230ccc708468d97be0bf4345c55509b919fe5cf85288cfb0a3c31684d4806b014401a84f883ff07fc5ef467b956a2acc0c646798342068c5754677979a1b6c34e84c6879b2f5406383cc8ceb029435183e28ce706140f0866e8ce30dfc53183e88cdf1b7c32f81fa8ac7158c2ab8af285eb0bd41f7852c83d706143b781e117a2061420581ea8cdb0bf422f83e88cd71b6c36f8184899b016c01c4147973e29f45a44039807213e209fc13f028e1302097c12f024a131209ec4cd027a1312334cb770b960fa2333c7470e922faa332cbcd0e861a5c26346298aae149a29ac69d0a69))) (q (q (ReplayFast.packedGroup 6 0xa164238bd484ff2f54142829304fd211e142829504fd1fae41f8534852f2f5414282968df30dac1c086368ab7156c1c040bb8d7a32cc37c40b786760cfc05b80ba8df329044cf86c714c628c235ec99f14c61f4a08fc6f9108d038637c80e1023d188e37c80e10d79151e3f5854683db038437c81ec8b2b1fac2ca439f8fd60e7a0ccc0e1033108ae07086f90455150607086f90a8111d607086f908e90ae63f586f901c2188c15c447981c211e2387c0e10df21c3a15fc0e10df20afa15bc0e1056d073e07081ce87731be41dc42d98df2038416c400b8df2002c72c8e7086d7218c1b5438190c60e02440c7eb1ee521fe37c8e5690fb1be472a487b8fd63dd225cc209042612e230fc8a30c3d21e65208ba90da628aa43bc03d005d037601e80dd005d1c565d486d311a1095637c87eb01c23cfc12a46a590c6159c352453789fe06bc33d4485890a1c5228cc6af0a32330429b487596021ed4575472597ae1fd45808725179d21ce27f84de90e326a42ec486d8ede1f622a1c54304c521ae5e88ba9018e2f34424819e90d32d643df486798a20ce2432c38f13520f22234c469066d08ee5e9816f0475059603f807d0399055e0b2815702a91b9e2e486e690c72f7c83585cb20d915be37c8e570add123e741848e90c322a41248bd28c63191431846f99c96082472646f597a639d474086f883f712f437a81fa8b8f171c19b485f80860dcc103485d8bf617cc5a3485b8e7e405a0cdc04b0675064e0cd81928ca7151423b404b8ca6012c5e7408781420e34043485397aa0a7c3ca861280eb01d4040823a909f153416443e787ce30541f444238b82108a425c31b17ad211e0708333179e080409a811e908b3a241228e8a8ef3092472e8e8b1cce1de2421cbd5053e037c30946b7853e031c35b451b830a1d9428d429181c22f346cd86d7056d074614880e19ae235cc0e880e117991b667348e7d0f05082610486d917a9204e051881290731c2c7a5483781420f7a41ac845108e0612148c291039e1b5c6ce42e78f52117c3d0413d85ce275c4ef813c8e472bc46598aee805b2f7c2f082fd0e4500a6014802d067d126e218849a8f931aec3e4432f814a028c1978bd28d4f1724353483385fa1724389483197aa236c25c482f97aa212425c482d81462092414c2631d263aa2317c5990b1e0eba2fcc8050c2e17e4317482587be315c1f0481f903e2cf2257c5210f190f2e520882482a712bc0a94059878601641e548258d1e274a131c62304c511de31184768533188c14c45838c46160a113c623044d08ae311822a84ab188c12a481f99422d1a40ecb4b0ccd083e3a8820f17a51fd63fa8bd684ef2f5414e82768c8f0f2c1e382db0c8d072e5ef82fd091201d426e40b18b46072a024c37f0ce2014c0584037806e01241ef405387d2014c1ef48198b7a172c5a247a1886a0e1c216430593520c12376cbcf008a1bb2319ca810f41140674b848f094a18ca091cbcd00be048a27fc4ff0a02061a40bce35106638da3c1ce951cba14f211bc501046d0dee0a1878309d907567a98f5503aa0dea074c819103a0ba2032c06501d12056326877704151ca65d28569909215a211bc4ff0e5101ce5e9829f046e01cc118468b97be1a2c2aa84f580ea13d2409c29f04611a2e3458bde902303c407b87a50eda1e24315480f950e0eb2406c097023920065cf8965100108be428822e90171554192425797b20da46038256900b2134428818488a32f642af805f06bd111e228844690071e24279461b8c36184a184c30917bd200636f87de8a1315842848af08613157c18447fb871e2cf23fac54b17ba2c045e744b397aa2e8425947f394fa2e7c3f046239d6e1e6c75a40cb8c46032c3f88e2a8197032c72147f19c6a38dc61c8e228fd73dac7b4838e8fd32f445ac84d48c57175431541518d9a08ba0a4c14902a206123f2ca7d17b91b766598a2e86132f7c2df83088db3212c5e841f78db21b740c241f383ee07cc5f4421f8026003c5ef85e10b7e05b410f475395e6325457443ab9c2212445e78e3f1c8207e471182c684f72f541d5827a83b7076c3a9434986922f520a9c15303191f8e372831314511dce1c7837f18b22e7c3b44661979e205c3b984ec80c319840308bcc8fbb07ec3ee4747979a23f43a384c6893710ec5f444998932126c3d447e1935218823efc9b514c628a2388c6450e211d8e1bf87628fbb012c5eb47db97aa0ebc60e827e8c432d5c2d5457b960218822b8c57b0ae23a247458e811cea30fc73947d997ba2d641e947d792ca2baa367cbd116b205322d5cb3f194a2d1a2d4cbcd1b3607440e742cd859a16aa15dc2cd0b51098e13182ba84a7094c7214623819639122d5c6cf0b550e46367900685870e447d48fc085830b0431182c31e791ece1608f388e170b0479b439187221c2a165cfc505951ea607187a88ac315845ef46c981c21b245e645618ac22f62372c0e10dca2f323cdc8f117a11b8e07086e317991b565ab86d48cc7102c3d94015802a198a2a9c0f90aa5174e5d085d28d371a6c5ee419f8d8a067a3adc45f06fe11ac3e98bcc842b267c34382148c5b268c3cd4009963a0022255cbd5120a12aa200c1110801133606284cc89d72f7c5ec82fd0ac21372147c289051e18b427546098f821822112c00d04490e5e24f83968643) (ReplayFast.packedGroup 6 0x1d6c2d4887d0a5225941f288d10dea3ab414c870b1e963d8443d8e671cea39f44b3883703be2f548078bcf205e3fec0348f3f1c22079c065856f10fe39ac2b88ea1044e3cac2c28bd717b2129c2c985951cea2904294896705fa16f43ad88370abe388c5ea8213179e1364265849f09421784409901f0efa13346cd8913058e047c122837300a20c3a034c91507c201a453e891680d3361c7fd8f3f1c22079c065856f10fe397473585711d42089c795858517ae2f64253859317be16f41dd8bd114820bf42af8e230eb616a443e852912ca0f9446886f51d5a0a643858f4b1ec221ec2ca8e671cea39f44b386d703be2f541098fb9201e3e3c5e78561205e366c1a586d91d52098c4028a7d00d2000c00b801b117208043fa870f02ea23d423b86f3086e1afc11540699cea2f643ad82fd0b7a091480f88fd09a2026c034842287c3084c051829f106614542fc406980d20f82002c3b9000a1de410045f98ea20b7a19fc0a50de1077e2fa8bd717aa0eec1098bdf0b7a2f445e78bd905fa1d6c41b85fb17ba29042fa85290d8e2f641dd8bd512c625944b38bdf05fa16f42fa875b106e2f5c5e88bcf0ac216344028a7d0b1e17e43e581e1035a077c3f288e70f3600f419f45fb979a028c14f883307461df45ee851505be1d442fd86428b530eac2d480a310491a166d9813b1b610eee1dd8bd88c872f445208bd50bea1e6435d8a2b06fe222445483e487772f5c5ef8bd517a22f3c1dd8191032a239c5cf81a505fa2f4c2de8a410eb6238c5e685290b6a2f7231bc46b11c50eee5e88bdf05fa16f42b08a410c6e2e7c1dd875b0f922ba40f083e517b918de5e88bd317ae1a3c17e85bd17aa2f3c4b28cb312c61d6c31b86870b6a2f7231bcbcd0a2a238c47381ad030a0cbc41243e594821a3c5b3893113a60e2c1f245fb8bea1d6c17e85bd0b6a20fc0a880a5104916d64b289630cc510be35784f083b703dc0ed42cf885e0e8c18b82ce885f2f443478bd50efa1454473828302aa2d6c3ed86af085d145606d8876897f236c28a8c9b097d16965d087be8a8b17ec2f98b5b167d08ae5ec8f3f0d0a08ac358450b91a62f3225ac4a51ce90f9662e83e8839b073435783d28237046c5e64381915e142a122ca410a52259c2e08bd90eb63ee47c7853d0f063aa4131864311023e247cd85a50b9a11343db873f202e16d48138473037a0dac31b8381096a1174811901320021e3425d847b08ee15141c58bd71d123a2c389824506860f941d8434b9b0e38445e78bcd1b361b5c070433f97ae2f3c19f875b0696014c41b82d5122a04b248bcbcd17a62f645e78b9f17a229043ad86c70a5225944b1838b17ae01142b0891717ae112a48bc34306760d2c3fa85f911e924560c88195122e1df2478ce751d261e0c48a86f2913311dc2a282499d123a2c3798249048a124a389ce891d16092412282d486b72f34051875b04a20d6c412442d8722405a213c45f063210b220acbd7084e105444c833b00961c22358c8811f1212ec7cd878d0b4a1734800844d0f6e404c2d686b0885f1e6c21740ad853e1704056825100b60d6c16f871291131b343688888823f361c70888f10772001408f447b9e562f5c5ec8f3f094e11ea48bc2df1155245631a83b8845308a4412491397aa0f6c1b249119e8e2372487cc5d0fa1233e23088ce921b0e1c0eb83e8899b16a40e884cd1b0d242623084d6863f06540c8824f063e1df2482cead053123f680f84ff2041145641d88db0a29135e2de84d711c6178244ccbd7008a2262375c5bd03060b7c37548fb9c7e21f21a3c347067523e65768cc115d123d620581e115e11f963fa87e515e10c7e18f85e491e3361c7088bcf07720384146845a91db0a7c140462194fa1882473c30d0029238e1d288ce91bf11c471b4837874a20da468c6630d0f1a1c468401585be00540c148dd9eba220246acb5b10a22cfa3a7c0450e9d234e1568250868f0d1c19c41db8d9a076a468c83f0d290c561b68314919f027c1ef44b390aa12ca358c73f2046405c22e902708e61ac2466c3b91cd1232e1dc853c91930e1c17f83e4918f1fd457648c588ba230e25a838091833d744408f82905f236c41740ad8b821e5405183a3115602b41ef441f9f2e1e3a1f2c3e907ca0bc420f48bf9d52098a45ec18705aa0c5245dc3b91cd239f2059c3e900a602ca45ccbd700860dcc19f48b5814601ca182c80506090d0e1a18bd680c7018403148ab85ee0b3a454c2290aa5229e02982d49147105c19d48a18c8622021a1c34318060d022a3d01f0a6e408225dcf851f2e0e9c7d6402f807600ba216c39d087a034c216411b8146046a246c965106907de0fb8255920a123464f84ba845708ac12a8547113b129c794447b88f6151a44dc83d107e061244ccbd7087a0cea44bcb9f06091efe5ad87be90c33a244308e8a8ad32e842b44895973e1f2c3aa489390262f4a279c78909e522465f588f70e29223e5ea8831906a20c2446cba912022342444c66317a105d65ee8b67126e05d41e541df97a21a3c0ef46439e7e2f645eb8f2b094e190a443c7bd0f1218ca37cca410e111a9623e86a482eb05d427446b1837a12d437c46859e7e2f6479a8f470d6114d634285348b9f173c2df8b4691070ffc200865d18fa131a431c7cb14c628d2423ce891d2518e65cf86cd0c71)) (q (ReplayFast.packedGroup 6 0xef46d8426f80fa0722130c12d030d097615882c4848b2f5442488db0ab1087e2e08836800b001442342059042208c5f541bd86321e5a0bac423072e0a0a0a8c8db095504f60e782c6823b3d842664119813a140a080cbd503161b02014c517005103068019013205211cc0de82bd04da230c22e902501773fec2b540b99f3a3ec205bce35040a38da029c219016d00a6014805304ea2f442158150816f2f4c15682e4800b39d45e988f1000a1e0a029c0530be62f3c0148bd10d1e15842fa8a410f82236c3698415118e02d6369896512c6223a029cbd700522f7c02985f5179e21e435e86d317b225944b18bcd016e2f4c5e888db106a054425c827304c217742118bdd0d1e2f4c4b1896512ce2f5c5b380b509aa1784357870703060e5a05bc17517a100a60148bd8814f237c71a40939d123a2c20d88b105d100a60148bd0810b1df41804067a03e08dc810402997aa30f4014402d96ee051a014cbdf01762f5c5ea8bcf179a108c08085f30bba00b42a88c4d0aba014c520802917aa29042f985f50efe04f2014cbd30b7e0a7c014821f035a06440b6831f0e0e0c0411c837f010a06dc0dc80bf068e02dc5f483590172029a014cbd3179a2f5c08c8bd3179a17d4626856117ae239c0d282e5013a13440b482dd023a019c04982d5068602e425480c107ae22f42088029081a1fd44b1896511ea2f7208cc119013a0c3205acbd3179a1544626855d0ac22f5c172809d048a13440b482dd023a010c033809305aa061c45e834307ae02d2122cbd3179a2f5c0d282e5013a23d40b482dd023a152c033872e827b18b43ce8965093502ee5ea85f30176014a080cbd100a62f7c0168c4d0202014c37286a117aa17cc2fa8a41145616d45ee410197ae2f4c2df8bd504ba1b9413785f30bea2f3c52086bd05ae28ac5e6837f12ce108c080872102da08c40838097079d040606b88e6805b2f7c26c805317ae2f3c2978bd10b1a2f54250849f0f52184c1518b9f17ba2a343168245005a2cd45e6821514c61b1c14b860f080203c4080848b027a063449b83548a5f2f445ea805317be2e7c26c8a8d17ae2f3c316802d01762f32016cbd3053e108c17285e08027112c323400f8026003c016452581ea03e43b341db81da076a28cc10110ae2042193c011001e0c9a160c5830581089e11382c08a2b160c2c2436b844e161215ec36b05790ac61b582b08a1321ec2ca44d790f63e22266c87b1f0d094e129887e8197032c43f42999d5e0a62265ce4110f912fe2e58bde85cf0c64173449b998a1f22024ca63009112363e5867289172014292414182822f521ddc3bb17a9095612a8bd488ef217c5eb443b8dc21ca221bc3f30b920e1c22f809b05fa0faa218c0f50aa50f2e47783ca885f26ac34340c5907a221a017c0c5005d10a628c8bdc884f1fd428443b187620d0a211c1950a290f962178706859f0b3c23b43e18e1e11da1e5ca550f3d013e118804f0471037606e86d884c72f34089888283db07b413143bb907612fa1dcca6304510eae21488a2848b2d6c5cf862d16922f4c428884d048a0a5c5e6411986ae0d6408c435b877214ea1aacb6707950c7e114831f0f310d2e5ea829f0426184a18fc6cd0f950b3e72e870e848b2f542f98244852f29043638862848b084c421422b862e22aa114c6dd1461083634f837c83ef083416541df9752122a056c3ab10f9014e0298ba900a602b45e885a514fa2f72056c0ad17b905063628254815b2f445ef8053015a05045eb8bcf008a2f645eb843d073a16f42b082fd08be0d1c1ef87f50f82029422a88f9150229fc0ef852f0b69077e5e98833179a07dc0a9c5f3084d05060568bdf00a62f4446d868f0da62904386870903be05045e888db0d1e2d9c1ce85bd1076054c49b83cb18ba19b45ec41df97a62f641ce85bd0ac20bf422f883307ca2f343e0819f091a23e2056c0ad17a2014c0a8cba90da621e44b28963106102b65ec8bdf03be014c5e8887912ce25944b18151106a084c3e085c91752236c3ad819f0e2a2f3424280ac83bf014c5e88bd302eb20ec46d86d302931f0444640dd896a3a4a029c0dd00a62f7c5e88bdd173e0c1c2e48b5b0ac221c442887cb11f205245ec81e11262243c1e5414994822e7c3aa867f0d7628cc0a48bcd06fe154c051822882a32f645cf83071482172417e875b02a221443e588950cfe1b940ef8bcc82a32e7c1838b5b02ea22540a880a51049077e14f835a82eb1b4431c40dd97ba014c3f98bd280d30bf44534053979e01a406e81df17be014c5ec40bd82d2061a029cbd5073a17cc3288bd7042616f417e85510aba117c336831900a620dc05e85e5122a09fc0ba849b02ae0b541a141df97aa01a42f98bdf0942127c5eb8bd902eb0c6417340dd979e2f7c03480dd17b1047e29683e90cea0dfc1aa40dd97a20e742de866d05fa2f542f9856117ae0c6406e8bdd17a60bf422f868f0fd616f41f285b503c22e7c47c40dd979a037c46785db087610c408f85bd073a0bf4467849f12121df406e411f8bca0c7c14b851509520a0c05e859a80d3077c5eb8bd50776084c5ef85bd179e2f6417e811f17ba2e7c034411f979a028c14f846b1066238c30983a301b61e5426b816d059e1d42034cf3f1c22079c065887f1cba39ac7508f2b17ae2f642538bdf0b7a0eec5e88a4105fa) (q (ReplayFast.packedGroup 6 0x1c8a39bcbd91e7e07542c9472997a22124394472f8eee1f9a394cbdd175202445ef8ba90942127c3ca819f17991c8616a8720838b39740e246118c222f32390c2db06851bce22f88c888072f6418c84028927211424986f28e3f26d416c44719c6e38d47448e8b10c222dc238461997ae14e418d8476878f023c1e3442b88562f4a2b7c56f038d13ce30c84f28e270b6c1a042f397be155424b848884af0e2c17f83ea8077007c0108bd906360b54179855504ad0046067803b00211c3e141859a8e132e7c4de89bf06260aac3eb46dd8bce117236cc96312ca0c1206ac0d901aa12a422e409194fa0242367cbcf03160b72204cbcf0f56193420442f58b7a0e2c17a452f87162cfa281c9af0a5d02465ac83988117022c048850288a32f6423582fd08a107ee32f81fa8d8b2f743bb8b0102e51a8e151890b047108d605286a30469190e5ea877d06c90ea65ea819d07510dee321877706f61752349c4350e99160e2c18bdc8c471e341d38fac825f1a8c09745cb94fa115a025c04b17ad1326340869309910cb65ef82fd0b750936196824c81c3188c0708bce802f007400b838f05fe1cca0a4c855029113e62b085550ea500f65e7803d02590df65e686c714c60df20cdcbd70636066a129c2531c6a032c0f38e111c1e30dc71b42bf97be172c5be40e78d92039a0e2c1c517a1037615f80dc8023004427c408197be2f4c0b4871b010218f2360c8db17a116e615f85b8824304845e7402d936a00b231cc8490d81175631c8bdc89ef13dc5ec45418a822f6228bc31b0a2d0ef61de8bd482a305445ea43d787ae2f62158c83b0561077e0ef8bd48a4b14e43f24399968a32f459f40c38732030a044c3a5043a033404443a3937e1752000c3a3000110564de8524815b1054056465b97aa084c13f44a38036005c10043cf97aa212446d83ce884b078c5ad88410cb510764df861687ab0bfc1f340f797ae0c645ec402786d2009c1af40b597a202d420e80b501ee03b442883d517b910765128a2112ca258c4028223167e2d645ee43d596b229f4293439b94fa21a205ac39b17aa289405a8bd08387070c5e7439b884a03940718bd7073610743e581ad09462f621cdcbd917ae0f543e581ad0f520b4c1cd441d8d062f421eacbd901be2f34212841d07aa029434e869f17a617041ef82fd17bd0f5651086e50992258c4b283d48b8f171c0eb4099813225944b18bdd17a21ddc40288e90fd101a60348bd888372d4440e406980d20bf41b444178ac22bc204cc6e5013228945ea896512c61ed420d8bd088070b545ec830f18120da21eac80517a1026604c8bd085af23cc270409997b2038c07281e3144a109451084170d061a3c16b8a8d12ca258c3e581ad0f5202641e1840317be17841ea42d792c625942128185035a1ea45eb82d305ad0f564028b3e83272f3c5eb8539008a112c1ea831b025a181416981928d832e840cf46a5a046416435246b191d22f42261c74509850ffe5e683ff031a1a6426146a790922d645a246a1876a03ea314c1a10bee1264314432d865a2f62229cbcf17a21ddc420879b08a6050c30f45a7979e23a42d344b389662f5234ac539040d0e0e1c18bd4878f0fcc1e3468d96022f3c0228bd689630234258468797b2157c02f854308a119ce5e7853905b9194653e88748c8f2f743bb8b5902e5190e5e8884917a21ddc46c86ce8187023406146398eee2d64278405d8306067402e81ee849b2f6422f824c8c5b2f7c2f082f3061117ee1c482d3079117e65ec837f07b2302418744f589ea13720afc83317a505660af8159041517965ef85bf0e6d175642c86948b73037445f45a990921c7a2acc55917a116560c382d505e6095a2c2c9a90fa5160e3bb87d88adf07c400945598be209122a9cb590baa2d222a1cc5106c1128e0c182d3061a22aa000c4a300010f065ea8289078113e60ce84f8878b1cec1e245019cce1bd47418500810b2f54144808487731a3c520870c85b31b1c1dc424f849e1a9a06ec1d1092a38ac47d8e6905b203745e843e180fa137a0f6cb0115d500fe5e781f5007e07320e2c47503d903ce73a83e081df03bc07981c48a4f0c4c5cf8b3e840308041998bce86c70b541034025804a0d8a241c2ff0e6106fe24181be88fb14e429340bb88fa02ec812454188d60932297cb570a5d0e165e9816f070914be2ea8b3e87370e6c16b442b814210aa27bc36d09ed14ae1cf859c8a2f14ac1b884868a1f177c0f74139827214da27bc2f106d1136e03084c682b724c43bd412197a21dc4276815b024113465ee84bb960229f41e944b989fa13dc5f444b5847e1ad20dfc1bf17d5072e5ef85bd0395046e5e6805f055a046a09fc78b203d04e609c813f09dd12ae320818489372f7c2de868c88bb16e4234442b97a616fc0b782308837236441a850e882b124419988fa801f2f7c2de800e881b2f34093880c82372f34235811a87af015c1b98362879f143c64384da877b236c369850e87773a4c14c43838d8a0eea1accf610a110ca632984a517a10c7e5e88541094a194a16ec74f179d0b5e19488aa859716d447c42c597b23cfc2538910856324043e082b0857b1a5c1c1426d857a09b2158c8db0e2907b62a184b503d907f60fe818684c70444131429789760b2a13ac7b31e9508667d782ca8187086406142739b66) (ReplayFast.packedGroup 6 0x3e42814011863a00421c6c38d0961045603082a3022a12f217dc9b105f502c622480b0862b0bc418a42d7960a2e5452582d68907145c5eb44518dd215121cdcba107350e265ec831902bd089e4828226815b02b4795419d839e1252056c389033a079c065800b17a2397473585710a2a140405681cf0c723672197cbd31ce612941974127824e023c07d43e990c2128c40b8492871306740f380cb1d42126c1b5419d97b20e240ce8e1109050676750836b033a002c2b88e5d1cd50e2670883e9092a032c005838908a204c473685710a2a1bd42808e5f1076384446c89010e9d06760658253092a388c0e78d9b0339126e00585711cba39aa242c0a50e960df2241c31b1752259c3288bdc88a30e242418bd108a20e22241cbd305622f42228cbd91c2210ec08d438987d21254065800b1d420dac2b88e5d1cd507d61c481f487d30fa40e78d9b1b3a38445e885691d420dac24182531c4611445ef44838016120c2b8435f84460d7a1c1cbd512060e0a241ce5d1cd511d63e58af48007000c47e445d859e11ea079c47501e510965e888e90d1e182c31884d48653240425940f3865203ca207c44b0c020f0c171877a84630084118440d979a017c28543378b8a0cda1f1cbcd018e0a7c20643dd95c21b621e7c38b090509865e782db0a7209821bdc5bd081d0d9e71a8e37094620ac2a3435f830a1dac27942af8ab2125c2cd4079855e01e2184c213048a2f42116cbd1061208b42cc858704120d7c36689bf0efe185c052846b07be0bf45ef435f861225944b1866317b90c265e98213048a2f42116cbcd06be08b41098bd317a225944b1866317b908b65ea8ba5045a0c221afcbcd06be1a745e98213048a2f421afc9bf179a1b1c104861717a10c261e78bd085f32f7c17c8308862f2bac4b3815e84bf2f34531825e85f7216429a423d94ba121204ac09507c508361068bcc82f31eec24d4113841205445e841118f120c2a050c0a1084a08f2081c113020604440bd8179046e2ada13bc2e303350466108811884d72f3c580820a84973cfc5ec84450b262274385423180360bc412b422186322f5a0efcbd30b7e0f720cecbd908d62f7c17e868717ad057e5ec845f049505263e289650cdd04ce0ef8bd48263388c199868c821b067413b410b826204cc27740f792ce03dc3aa40e7937e1322011c02317bd01e62b2845c80cb08c45e7406391ae23845f540239752008c5eb831702920bea011c02300f20bf45ee815f06fe2f445ac8bd718a229f43e0863906f60c3c0858bcc806f259c3fa85130831008e01180df179a18e45e8402397ba057c01185610aaa29f43e0822112c6259450c836700c62cfc5e8807902be0dfc135863905620d7c5e6402397ba29f401184bf0b7a1a9c5e8402385fa057c1bf8027029201e417e84dd02be0dfc01b886b00462f343ca832d17a60ac45e8406396b22f42011c6ab004604340f4806300ca039a360c86d17b9162e4da838f106502c614585dd0a9202c2222c58b1e7e3d2a163c1d1058d0ef65d483bc880f023c20384450791077e3e081de800b001445f468d9c5623ea301c1d70e6114b645a8bd287d3073c3638d9c862b008400d83148203084c080411f87d20f8c301852d023e2f32301c37f0bfa2f4a2f4c29305422fa2007cbdf0abe003a2e0c7cb17b22f5c0d68397030513664ea835482c32f743ba8161116622b437b84f0825f03d45e6890b091a298c097447f928e24ac28d43b192ce0edc1d8435f81b6035c5e985c1014605b4375432f9d023a5a134c40b03d9097e5e6890b04d1052603c8bdf02be2f74135825f065e2f640a4838f10662f4c1588bd082932f6417e8ba1151a1b8c301810b02910cbe5e6863917a105265d287c117ae2f6417e837f061e31441af84d908fe1b040a4430f97b20c3c1b08561065d07f61f7871d03f9174e22c83ed07cd0f561c383d489ef117c27b452192ca149a162cbd71e561e3479982c50a410e8e4b3845085ef1a0c1d1415f97be0bdc0af84a1093e1e545e6863917a1057e03c8bdf05ee2a3437185e901be2f6423582fd0d1a174c373838f10aa057a373cbd90dc62e8454687fb10662f4c36081488d1b12fc41280a317a60ac45e845e9979a18e45e840178136005a085c107021620922e0cbd30b82224a2e9cba10ba62cf218ac2ff05b60c52274c9a9148208a2242ca3b04510cbe4b3831b11f10bde5ef8bd905ee0cba1bdc6e710310cbe5e6863917a10bde03c82fd17ba09ac37180df01b6035c23582f712ca258c4b38bd705f6060c0d687cb17521f0453e89bf06ce08a43018485104a1c5437f832e85ef2ea4514838f10662f4c1588bd084e32f745e88b59179e2c0436288d906f507d617b85e883df1a343fa874d17ad015e02b81f503dd08c602181f5038d051e214872709d21fd40e1407997ba29f45ef807910922f4203cc7530f821d445e9872917ba09c4135825f01be1d9c383816d0e5a1c5447b890717b22f5c5d487c117a626d427085c90e3608c403c8097020e042416a831112ce0c6c3b48aeb0e7629740a386f68ecf2f645eb80d701b62ea45ee8183072e02445e84753979a2ea40cf8bd0828f0cd45a581468ea30ac45e8474f8f6a1c523a6c8670e991c4e169834286db0db4389474d8fea1a3419d44e1974a2bf44708a4b16a2138239dcb1b15ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2f7c2de81ff02e2210418187cb148214a20c4c18914fa2f720c4cbd317b22f7c2de81ff02e2043408d842f10822e7c5ad801500462f5418187cb031206843b081e5049a2f5c3b18bdd0ef613cc07f4189821a046c5e9842f17b22f7c2de81ff02e2210418187cb173e2d6c5ee877b126215ea070c0e1105102860b785bd08560e94050835c821b00545ef802317aa0e2c0c48a8d0942127c1ed858d0af209f40868bdd16b219f40f1840f17ad04365e98087021906a6153846883132f745ef85bd17b212dc00781ff17a605c4420818900462f5453e8303035106265ec84b717a621045ef85bd03fe05c42af848900462f545ac838b002a046c0f581a10be20abc58087610b460a8c153829501d629f43bb83d3031217520f5cb0114fa2e7c20c418985c606220d4c7cb17ae06940fa401597ba1eac00a418f81ce08da00aca7d00462f541098bd3002a2d9c3bb811b085e2c0410e8bdf03521784255818f03d506a6104802317aa084c5e9801516ce192408d842f0a762c043bb8bdf17b2157c24488030cf612ac284401594fa0e2c580877700462f5410e821b17be165c5cf857d16b22f642af81cb045a2bac268832b05c622ac00a83cf07b606a202fc79b0512017a29dcb0114fa1752119c233031911ce81784728a1f090c25a45098f960a920c4c189046d01c60b8807089572f7453f856c88a70d9c81143cd9002088a152c66b0955056651f88eb0f3d050e5e788e902b2050c31b411b80462f341e68bcf17ba2d6453e86c50236008c5e683cd179e2c045ea82a5018e142418087ab08a5046e5e9811b17b1142653e8b9f160219e41d18bde8a0711342814199839e1aa40cc45038c4a16b43db833110b609b481384d388e60af2161cfad058512462b5902487230e4480c441d8e7e16ba203c4910ae90ff62488570866341642db4329a0b2159a15ed0590ab505de5148177145507d618681f4829b12fc439412f8da2140a078c14d17b900b6420802c81d70af45e940218d9a107200dc0210035036606b80d881ab03b4078812e81a303ac06a40c981a2032212ac25517a906a619881a883bf077c5e940f986522f52070c35f01c1039e42880e6802303d407c400d801a00421cac63117b10d7e0e8835e85f30e543274199833223ea156cbdf093e0be20c4c4070971053649b8ab309a50486458851e80bf050c0a681210319014e02f8bd3055a2f7c0c48bd302de014a0c4c62d0311085e01083fc83132f4c5ef850902de16fc2af8189042e143a284cbdf0bc20be40c141f583ea1422129c08b0305002e00585711cba094a09fc13f0a7608cc34344b5896a0b5212ac7c11752095225ecf8f09791b665ef81670b9b0594038451388be0c643d044bd8b9a3e6c28984bc8d6736cc3ac8db08d5704fc29d8bea8bb312840ab440d85121c921dec09b07e61cca011cbd90d5621243e083bd004618e420643a1873a0e842ec46ab85622f4a297c38f0a5d1a9e1ce83a10b5515be5e780450add0e265ec855f071119be424866e8d2b3dec1d3884e8d0f407c810813f0d7e2ac432b42bd914a0af22d8c3970a11150e5ec837f0a861aaa2cdc5b10b3519ce04e85e08a1f013c287435b86b61252178ce2b05e119be5d080908b0f39d42c346378c3e18da328c8cd053118de227818c8c03237425e42999cea39f43008298805b2d640164339830e0b6c19c463184ea13221f4c82907d212522c3c8cd0b0d185e466835a8c17012c1a045df8bbe0372300ce5d1195177e1f488288bb70c8c21a85da8ba32f6417e846b0d0d171634a8bd689ef26bc5ab87ce88f3388c266847909ed16664d48b48837b0e4c21a81bc8993047435984c88b0f39f424a425597aa1b8412a43eb85fe0e1c1f5441392ce17442098a2a82671df40994545865e397c280449b9e66126a091cbcd054a048a271c21d034d05465ea884902a101c65ef84df18ca138a037c07100de07221b6c36d17ad14f623f88cb026a029a267cbd5050230d42674531979a366c29884f68a77407c558902083ab07545ec453590922f42098c1d10262384228bc2fd0b9211ac41644cd9c461332289cf3f1e8d142e18685e106591426008818284a32f3402d82508a0725943ee43af8f3623641d741a9835200d227bc8cd0d220d7a22cc46b08210dbe5ec836f08b20da2279c9310cd5132e3bb8bdc83a3074447d84cb0fe20b1a24ace5d17a220a424a84a51cea232a1eacbcd1b361b5c23c42f191f61aa40e7401b88be006c17883d489bb2f6418c84f687fb2f5c225872080ef19cc03b872a87ef177c1fb83fd03e5135e2de82fd0c6d077e10b81de89ab032c37a41cf839e23ec26587f1027913360ce8e2b099604c4708813c844f124406585710dea089a0ccc19d033113267b184cc897b3d8c26b44b39ec61422222c7b3088912c6385844489371c2c7a642999d2a0a6224ace95117d094e1298e6a8927094c736400b84a6002a065c0cb1cd91246065800a81c3038429d447f81c214f21afc0e11cd107460e88490862f074424a41cf839e12420fec80506bd071622a8316823311fc0c240dd81ba0712086c10d17a90366006811881ab03640fe40c981920352194c7c106510f7665983dc86f70dec5ef41118f4a0442089c21302250ef61de8bd481cf1b6c073410182022f5200bc9b5002d112665986d881f3) (ReplayFast.packedGroup 6 0x11c416740e186b60ccc2388e1101c107d67c783a703ed04d66d98db1026a1d5c05341eb9cfa00120f2c59f0b35076e2a7862281730e9c05c41d9874e16820ebce23058d0756102851e83a72f34531860e839f16545ec40db81b609420e3ca8b04461b4444a41c39352331457081db0d76088a0dec685057106a623282fd049d06961c789a31065037e06f81bc82c7388c6c38bcf1c220b1c0b1416b9b0e0f5204cc0990a25058e46586910181051e0d281a681e71a140794131a00602ea060cd870182232a091c3870bee176a08bc8270a0d02ee80785b3202640a4194826d01760af2060c28d08fe14f408b845a812b2c041a2407d96021eac5784065a01e16ca01bc37704d500c62d980c0803b0c5c0984013937a14ca006c01317ba29f45cf802317aa003414e8bd9003a2f7c04d85c90352005c2f7401f89261bd200ec02317aa00c40c58bd9001a2f7c0b7829d0abe015c5ee85c905fa137c27f8a7d16b22e7c1448bd7008a112c0a382e303de13c42ea86af02ca070c0c38037042d006681390012026058a006c01317a600343f98bdc801b2f645ef855f00262f4c420802317aa00c41448b9f05fa006400e801f035e023c1f9812317ba2d6453e80910bde2064297873d012a19d43388bd7008a003422586c70bf621940c182e3035a05ac0a3852709be19ec32c84c2807f404c136902909a500665ec8bdf05fa3cfc5cf8f7b201e004c5e9884100462f54018828903163a845ee8ffb16b229f404885cb103200640ea807d1f722f5c795803f015a17444b3831b0e6e366c817811b073e067470881cf01960cbc4828839023a022447e803700c901f65ec82fd08be100c5eb401980262f4c4208bdd14fa2e7c5ac8bdf1032172c5ec82fd0abe00c400c804517ad00fe5eb844b006201141b68bdd14fa2d645ef855f00462f54144818b00320b540c382070682152c1718101007d00665ee8a7d17be008c5ea80310512062c00c816709be053403e8165081a17520b1c41d0d4902267c783a70111050e53e811a8273023c1f983c88063004c5ee8b59179e1ddc26882e300622a3458084f117be2f642af8b9f027205bc5eb844b0286259c02081630286214442687ca82c70e642f78b450c1a0e3c1de82fd0299050e0118bd517b22f5c0068bdf027200c45468bcf17ba2c045cf80870f86106209cc01317ba2d645e7877709a20b8c0188a8d160213c45ef8bd90abe2e7c5e988410b56115c25f82fd17ae112c0a18967008214841d18a190f620c2c0b8888b110a04e426f414380262f745ac8bcf0eee13445cf8031151a2f4c2d5816316022f5c2258bd905c626fc0a182ab0a1a066c57a87f909dd05ce23185ed066d050e0e3811b83da1ee45ac81ed0f62149a018c03117a612dc5ec4031979e2f743bb8b59160229f4278817309a200c40b189bf055621040a14031973e2f7c0098bdd16b22f3c3bb84d105c629f458084f10236008c5ea881f0bde16ac25f820910a221345e9829d02de1d8402787cb0ac6139427f84190062148c2888486838f21442bd412994fa07b2091cbcd018e04a409141a9841221041c241a396ee054a0c4c69f02b100265b9800882a72e7c4da881e8237008c5ea81a303422f3c0098b9f17ba1ddc5ac8a7d160207b43eb896317b2201425b852710062f4a080c2e317ba1ddc5ac84ba81ff29f404887cd03d902262ce8502802b0af41364013820200540118bcf17aa0a240c58bd717b20034009829d060203342f08bde802702240098bdd02362f4c21785b481132f5c08081890b1215fc0118bd50bba179c2fa8bd9001a054c0098015179e046c5ef82fd0bc202240d483f70ce21b1c07f41a9802a2f3c022802317aa0a240c58101031217c42fa8a8d038e152c20c4189804600545e78bd502022f640068bd503162f7c007849f0311054e0118bd502a62f62080c01300462f54080896717b22f745b38bd7001a25944b1811b17be12dc00785bd0abe2f4c0ff83d7091210bc44d81710f96102c3b78633159a0f4c27882e309fe0224473410180462f5408085f30026046c4d48a410cfd04060118015179e2f54144810117a6004c0c5811b03522f5c217896312ca1f2c5ec889b035a003416f818904562f741718b6708161dbc1e98acd100506a60118bd50026046c5eb89a917b2054c520867e831306245ea401380462f5400a8bcf0512062c5ef801312ce2f5c5ec8045089600341cb800f0abe0bf436c836d03060f5c04481868027008c00a8bcf17aa06a40c58289002615cc54685f10bea0e2c5eb856f0fea1062009c02317aa2f7c5ec800f002603342d88bd6802706a42bb8bdf17b216f40ff802317aa30f400a8bcf0512062c14081d317ba2d6453e8bd70d9e1fd400941a997be008c5ea8015179e062c5eb8bd9001a0e5c007818987b609e2009cbcf07162f540c582890ade14fc02280b10c0e0f04153860303ae0b8c00981cc82b31b6c117410d972a0562050c5650351017e34081d8802b017c5ec800f021a00545ef802317aa0a7425b82ad0b1a0f6c05083a880bf2f64007810d16b600545ef811b00462f545e98841085e0624546849f0b1a2f74362877b07b61ddc580893104fa0aac02f4189821a046c5e9842f173e26a40118bd5031217cc0f28a8b04461f2c35d41e5823604344d4802317aa17cc2178b9f17b2)) (q (ReplayFast.packedGroup 6 0x11ac17e84a7074e3dec7c78b5914fa172c0628521045e2dd45b78f3f0ba23cac0a1841907de0fcc711801d06d6384457b8afd0402032c2a2859304e624141cf85b9063e16741ca88a108f60a5414b82cd00dd006e5e88bd7002e0c6c5ef855508d60bf4202802717ba2f7c00b851717a621045ac8a7d17be145c5e9846b05fa08bc40c82ff104a1a2c04f87c280272f4400d8bdf002e2f7428b8bd305ee1b1c420890b08d60bf45eb8b59002629f42e580c50b6a12340f0866310322ba420c8b7516de049439d88250ac22bf433380a5021e150c3a0401b97a22f5c00b831b17be145c5e9846b05fa15040878825097e172c5ee4017802e2e845e6801717a221240cf401797ba361c18b8017003a032c6cd8bcd0dae11e424783fd1d4224141608e2302d60e9c7bd8f8f00ae0264222839f0b3a0224817803f173e006a01fcfb9007e2e7c03a4089973e2f645e8805717a63fec00d8fb91b362f3436b8d87002e11e473a8e7d062e0074065848f07fa3a8448282c11c460e9c7bd8f8f201e3cfc125839f0b3a1134050801b1f72015c7fd83a71f1e3dec6c38317002e00740658d9b179a1b5c23c848f07fa3a8448282c104960e7c2ce844d1cea39f4711816b201e001401f82950f6e216c0448f8f0f562c0447488a10c3212bc00c82990a8d022670888a1095e04c400c8089051902865e78e0f0666177c79588a1059e09d479984bd095e11ec3db80ba813339d473e8bd30b0e20a45e884a30c6a0922044c36708b9006e5ec8089205e015c73a8bd314fa361c18b8017003a032c6cd8bcd0dae11e424783fd1d4224141608e2302d60e9c7bd8f8f17be006c21b82010b0e3cac4508f3f049609d479984bd1f060e7c0fa859d059a01bc23d82cf1c221eac58081ed0fae258c5e88805023502265eb8bd500ae2f4c5ec807f8bee2f7c19082fd0aaa175c173405780ae2f4203ac29503ed01be7c78f7b1f063e5c1d3854d058609e202bcb9f018a21045ac8bcd121629f46c38317002e00740658d9b0dae11e424783fd1d4224141608e2317aa0e9c7bd8f8f17be206402b8bdf108229f45ac88190bde2f3448586c70476286c32f84c517b2029417e86ac80af3ee436381c3047614845e78e110f8a197c3ee8f2b0cca12c45ec839f05fa167415583f3014e16e401f829500ae40bc162827c80af2f3c5ef8bd70aaa212c0cb85390b8a0b5403784df00fe09ba00bcb9f002d00fe79f8394802f2f7400b8bcd0dae361c6cd81991d420e9c7bd8f8f062e00fc6c38317179a1b5c6cd819901962f5400b8075179e3844148848f07fa3a8448282c1056e40bc1d38f7b1f1e2f5c7958bd91e7e092c41c84a7073e04742ce829500ae2f7c5ec855f05fa1b1c5e7818b14fa2f5c110838917a20f5c03081dd03d22d6411d8841055620643e289650fae1f7417f821d0fea09ba02bcfb904fa12bc4508bd11cba038201fcbd31cea13541138905007e2f7c2e48a7d1ef6403c5eb807d0f56158440488070ff207b45ec824b12ce129c17e839f07ae3fec4b38f3f17b240bc5e68f7b0d8e3cac41c811d00ae28742fe86ac80af3ee404485470e8a192c28384010b8617e201fcbcf1c2207e415b8587088a0e7c2ce8bd503160a745ef816f0b9240bc75083a71ef63e3c7958bd91e7e228441c8f330abe015c25e8f831ff60aec7cb81f5007e12bc1618fb90a9a1bcc23d88451cba03043294075979a242c53e807d0f5614644048b1b163a07b45808a7d179a1c243e585ab083619da00bcbdd1b0e0c5c5e686d71b36066406582a7179e3844148848f07fa3a8448282c1056e07e404c8fb917aa06845eb8bdf0aae0e9c7bd8f8f02ce2f4c2c385c902de0a74222839f0b3a2f445ec8f3f05fa0c6c25b8057043a0e541b78ffb0a3a0a5422680a10f6e01d41048bd9096e2f7c2e48f8f093a005c47e82c5003101d60278075050a1b0c0c3828b0535059e53e8bd7054e2f3c29c8bcd0d8e2f540d08bdf0aae2f445ac823b018a210440c85210f8a197c3ee8bd905fa0c6c23b82ab03e20bfc0e4816707c10aae4858a7d0d8e2d6411d8841103214bc32f811e854f2f743d58bdf0aae2f5c53e8b0117b20bf418d83d7054e2f340e18bd0854f2f4c2e4816f09be1ac45e885d50a6e0a6640d864b0e5d070e28c8a7d16b2210411d8521088102665ea8bd717be0c8c2fb829917ae2f542fb81c317ae2f545ee8a7d0bee2f345ec809917a2110411d41c397a62f640e1851285332f3c29c86290a262f620fbc2c504f906f63dc87a281770a3405d411b8bde288408d4163894606f2079cd9d02c6388c7088bcf1b0e03cc35981f6840b1a5c10240db81b62f32148cd8703a20a4429840f39c2236746c38e2302c603cc44c4047808e209214acf8f074e1892146cf8f0d29088e1118b3c84fb1edc16682799ff600fa128ce751cfa0eec2388298807f40041c880650662403c01f4019a01e0062111ccc31685070e5ef8499096d00662168ffb0031068e11181a281e736745e684a301e503866c380e0826b070c44b40e181c204d41ad41eb9cea361c0e88d9b05220d7c0f540bba00610b405d424d97aa1b24363861a847721045ac80c50a4d08be175852f0cd108ae2f485c6843b2f7c17e855f09bd085e14e823a840b1a243a1861c83ff2f6417e8387097e0ef422f80270de605a40a641f78ca6) (ReplayFast.packedGroup 6 0x6bc208406388ce048c37e86ef01d208a202ac24517a100c65ee8b9f14fa00c45e78b010f5601f40f687d712c62f445ac88e90eee201405087cb179e203c3b687ef041500c65ef801d17a62f6428b801117ae001401880df053e0c245cf858b072e108c0878bd100a60d2c429824d0942077c0c8816d02aa025c083810901fa1f6c0dc81b7036a0b54188807b08260ce2029ca7d173e1b4c27087c1109216a411e873b02462dcc0314031848a2f4200ecbdd17ae00445ec801d006200b45e8403197be155418d84970b7a0e2c23582fd01a900765e8801d005a2f7200ecbd110822f5c008800517b203e45ef85bd08d60bf441280a50042002c5ee838b0b7a2e7c53e85b508322c045e781750162010a005c2a9019100165ee8bd1000a2f3c47480110ab217d453e8b5900962c043bb87ab00fa106413589630fde2014050862a800b2f745ef80110b1e16042c88bd717b20e5c06c842300aa00c400280110ab2164406c8bd116b201542c785f511d2022c3bb8851014100165eb8bdf0022160402a8bd30b1a2f642c880810bea03642f98bd10bba179c2c78043136a29f40028b591692002c4b3801c80632f4c14f804f02da1e54129401d97b211ac05182310821002e4f48768800b2f5c5ec84a71e7e00442ac8bd117be164406c85dd0bce17cc02a842300a6388c0058d87062e00740658a7d1e56035c2c9858f17a63974708811b10720d641638e751cce39f42c08043136a3ee481785f5201e212442688511d421f2c06d800508321da47bd84c911422bf457b8a63012607647c18d9d01e602e423d87b703b60b342168031074e03840b182c880ab2f5c5ef80110b1e16042c880d90bba179c0218bd1005a2f72021cbd908460e5c17a84d70e7a11ac17e877d03060fcc1f683f10bb20b540c3820300aa010c03d8361026e12a2091cb4b16da2d2206cc24517a1035e1b585151d420ac437a408b96021eac091896508160c945ef8bd717b2108c00885c101ae259c5e9810f01162f5c2118bd3053e1eac5ef8011072e2c04474812517ae0dcc02a8043035606cc3be807b08ee036409d896703c61e4c3688710824b048c4b389650f96170423b840b01ae0b940e081710f5e0a02045c08b039d048e47488f90f261b44322875d0fee1cba08dcd87062e074406585011cce00444828ea10562014c0eb8250821f2f7c2df80730ce60202070c5bf08d60bf4051852d04ad036e2f987cb0bea267c3cc86bb030a24c426c843081672f7c5ec82fd08d615841df80d509ea31440598055061d03565ef84f500d1030624b803e802300445e840638f82018c44840bb96962db45a340a795ee2c6c23a401785d228ec51a40118022005c3378bdc81431a0c43740998d7e1a24227814f115e1c3451d86aa802f2e7c00b408991d20a62025cbcf11d206f200bcbd10022005c4da8bdd16b2024435c8851109a1f2c4f48768802f2f745e8804b14fa00440488851109a02645ec8011009629f45ea8b59012221045e9801704122f5c18c89b517be173c428884d0f9610643fa8477011102665e78b010f961062044c46517a60bf4051852d07d5015e5bb88410445012e00b8bd702462f5200bcbd117ba00440258011002e2f5c5ec807f17a9012e048884d14fa2d645e68379136a298c36386b90f9600245b68419146a2bdc57e8a3b066a199c47288ff0c22098c0e9865f023206340b081d4802f2f341bc8bd301aa068a009c29f01b6015a008cbdd00262f643f98bd317be145c00980111352290453e8bcd0cfe11245e8401180262f7c0258089179e005c5d08bd901422154008809881432f4c41985350741005e5ec80a117aa2f7c0258bd301460a7c1078089002e2f3c58087ab14fa06a402d8b9f038902863f980128113012c53e801317be02245ec80a117be2f5c025801317b20bf421187f300ad028607c8bd3034a16945e8409990aa240422185190d950226025801317be2f5c5ea8bd905fa108c3f9805680df26c446a405788c22f4c051829f041e093a025c04b179a18e45e8404b97a22f640258b9f17aa005c53e801316ae2f7c5eb831900ae2f4c0448013002e2f340258bd517be015c5e98b9f0b9201ba044cbcf0f562c044d488e90eee115442e88d5060e1e8c36a81fe80eb066400e406f97ae0c643478a7d086a1f444d48a4108920fd41db88d5083213dc3fa806e80af117c17e8b9f179a29f45ab890b05f618843538841018a115c4d7881908a210e402b404b97b2005c009807517a22f3400b804b002501d65e88bcf0f56169c32289a914fa2e7c22488d504d1012e3478bd7063229f45ab89a914822e7c36386b90892235451a841914be29943fa8af715fa012c4728beb02fa0d5427b82e3086a01ba025c6c70d1e2f5c1dc86f90cce012c0be835505c60eac289406f860a078419d865f025d015e1ef81e10cbe02943a384c70e9212b457883cb16360d4a01fc31b08f9005e02b801717ae2f7c0098123007e2f4202bcbd517421b4c4178bd0807f04d44208bd30a2e2f6200bcbdd17a22f3400b863917a9006e0b484df084213ec2f4401780261fcc5e98bcd00262f5c5cf86c707ba2f6403f875480272f645cf8bdf002e004c00d8bd080272f440098bdc8037145c1588bd280272f7c00b85171ce6361c18b8bd3094a101c4208bd7003640bc0098d9d1d42))) (q (q (ReplayFast.packedGroup 6 0xa60088005179a013c5eb802b17a6003c3e087ab179e008c5ec8b9f0d8e2f5407284e880472f542f9805d17b1003e5e88d87062e00145e686d71b3601d4065802b0dea0ff40148bcf0666383c15b86510582013c011844511d20e9c008838b001e0d3c2f986c71f7217d47c78bdf17a616fc73a8bd70b1a15a47958ea117b23cfc41c863f094e0bf425b80970c02388c14a82cf0f6e11ec166807b1f2e01e41dc858501ee1c5c1bf80d5004215840e383d10e45008e15b80750b0e037475080231c4500a65e8804f074e003c008858d0b1e17d47c78bdf00562f4c2df8d87062e00145e686d71b3601d406586f51cea2f5c0a086390be6179c2ee8ea11f72241411386c717b23cfc12584a705fa12dc1de85d31c4605ac05a8011001e163c0028bcd009e17d40a085f317b200ac5e98bdf05fa1b1c2c685bf17ae26a45ad8585148203dc3aa875b0de219c406a896512c602941db88050042109401440b59ef614ac04c85871e560e5431f829511821edc7cb82cd00f211ec1678e1117ba04045ef8bd905fa29f458081ed00fa202c4b384eb039603540b882d506fe0c2c1a187090d25026605b820105360c5203cd00f1ef602d47fd406185421b7202acbd90aa20dc41b4400f97ba00445eb802b17a6013c0028bcd17a218e40a88bd9001e015402ecbdf05fa117c10f85bf073a19b41cb80b10ba60b9c1f8877d094216ec32d84a880ab2f440028bcd01ad003e5ee804f17b203640718b9f17a200145e681510c72003c27480e4801f013c5ec80e317be0bf45e88005179a0544008802b17a6044c2df8bd7072e0e2c05885d300c2388c0b7829d0abe003c02a8079043a0b8402e80bf03e501860158005179a013c7fd900f1f72361c18b86d71b3601d406586f517a218e475089051e7e2e7c795883917ae2f642538f7b023a3e3c1d386250f6e216c113824b012e11340718e7502d601848078fb91b0e0c5c0028bcd0dae366c03a80cb00561bd45e886391d42241479f8b9f1e5620e45eb8bd9094e013c7c7822704960e9c04b8ffb089a3dec08e86250f6e216c2d98a7d16b2036419988e916021ddc03e81ed05ae161c04487d7163a258c31f88051182026406f40619c2207ac31f88c11f2e036c3c7847b0c760b3c229806081cb00445ef82fd00562f4c4d4875b043e03642df8005179a2f5c1cb838b0162174c3be86710cb60fc408384a906e208aa071cbd1000a2f345ee80d7979e2e7c53e804b16021ddc03e81ed04d6258c3f788050c56039c06b864681b7036c7fd404f809e2f7206bcbcf16021eac40a404f97a200145e686c717ae2f7c008802b01e62f6431c80fd01ca098c0e98bd717b200145e6802b17a218e45ef801101e62f541cb85f314fa2d6402784a105cd013e5ea80b117a60e5c21a839301ae17cc10983190b7e079402782930d6a0d0c171851305ce0964383873902b9013e5ea831917a6184c07187a90efa05b438381570e0a013c0dc81b706c503965ea80b1072e10d41c98bd301ae17cc10983190b7e0a8c30980e301ca1ea43be85e102da1c1c38281e50d46013c0dc81b7096a0cf207ecb9f179a298c3638a7d179e2c043d588e90eee01f4323808909da19843fb83fe81e700ac5e9801117a200145e682550426298c3638bdf0b7e0de41e6871f10022e7c3c08a4b14762f7442687bd136a2e7c5e6800906f21b1c273873b0aa6048c0b883350cce239447f837d0c2208d43f68120816b0e9c3c7863b1f1e0e542a682950592086424880b481b70e9c3c7863b1f1e3dec14683950a9a124414a8219016b216c030c5b3019203ca015cbdd17ae2f7c00880050056018405a8bd1071616f424b80f917b20dfc2aa831b05fa035205acbdd005a2f42030cbdd17be00440028bcd0d8e2f6417e890b071616f405a8b9f17ae29f407e8a6514be1bc433880a507e20fb41fa8bd110822d6417b80c5040a16d420c8afd16022bdc5e786270162001c2a18061098e1d1c3a28667095a06fc55780da820f0ec43aa40fd805600145e880f9979a242c5cf86c705ee03142da80f91451001e5cf8a7d08322bdc57e8561095223e400387c506a61c6207cca2d137a0c4c0f081fa81e702e4050826c816b00145e6838317a100ae5eb802b06462f7c0028bcd0d8e02d412f8bd900c215540af40b597ae00ac191801117be125c1c985bd17b2155417e845f01a900ae0088bd717be03cc2f98bd9072e00ac25082e680572f74015802d17a100ae5cf8a7d17ae2f7c0088bd9072e0c6407985f3072610d42de82fd08be144c17387d101aa039405a821b0ac21c3c20c84f911f20ecc0158bcf0f8e055c17f40f3800a2f341c18bd081d316b4460885b01bf3e5c060878f014218ec12e90230171036e30f818d0f0e227a06cc0050d8e2f3200bc17f0302005a06bc55d054205ca068c4cd033a0bc2064d02908e503068138472817340bc46240a3a05e0cc2050d02f05a1025e1ac859c812712cc2ce408b919a123a03dc8dd1f09002e2f3800a80c717c40604055842e2f4a004ca69001100c6582810c80432144010401d87e60342002c01117be00745e985bf0062125c5ec8bd70612020418d858b0a2e001402a80df01822f3c01d8bd109962f745e78bd111d21eac5cf8a7d16022d6402585a7048e022416b826b00c629f45eb884d10a21f2c08c846b031a) (ReplayFast.packedGroup 6 0x5c40088b5b0ef60b8c0008483002a00343d58555092e006419683db17ae0c6c0018063179e155417e836f00021ddc3d585f1042601742ff8447050e0fec039827b100a051c315401997ba2f3c5e98841121603ac064400b979a00bc26b800b034e0a1c3ed400f97ba2f5c5ef800317b2018c008802d17a6003c5ee8a7d179e2c043bb880100f6035a007cbcd072e003a008cbd700062f7c5ec8bdd14fa018c5e78b010baa0404225831b07160bcc09c84ff0081003e06385f10186069c1a4400397ba29f40148b9f17be2f6400187e117a6145c53e844913522f34520867e800700a45ef8bdd00762f6417e8bd7003201141448b5914fa2e7c22580570006031c211846b0a2e2f4c420823b045e206429780ed0f8a1f5c41282cb0fea07bc04f80b305a60ed40c1877d01f601b40774003801a00a401d80571c223fec7dc8bd717ba2f6425380ad1e7e164c7c78f7b074e14ac226844b17be3cac8078b5914fa2e7c7508e23179a366c2668043027a003c420823b1216206429787c50fae197c36f81ef15fa013c16d82010116241441c811d052a1edc008800300fd003e7dc801f120a20e408e82950f6e004442d836700ca161c051863f0046230415e8061001d015e5ee8b5914fa2e7c3d5877b16021b140f6807d0baa1f5c02d403b8032065c5eb804505122f7c5ee80290896015c0638047024e01dc5ec803b0636116202bcbd70032065c1448bdf17ba2d6453e8029173e2f345ec805717be0bf42e4808717ae0c6c29c828917ba29f430282e302021bb40c986af077a026c3ec8825159e1dca02bcbd3108208ec40c852f0cbe013c18d80450c3218140808260809f0fcc065401997ba2d6453e8029173e2f3c3d5877b16021b142ea8081179e2f74014804717ba29f45e78b010baa2e7c5e6801913520c1c1ee806f0062207c33f809502f628dc58e837700ad00665eb800d17ba2f3c5ec831b094e02b479f859314fa2c042ea8b590ef60b8c7fd80291f1e3a847dc8f7b08960e9c295844d179a2f3c5ec8b010f562f7c5ac8a7d173e010400c88410476044429088190dbe01cc04a86410a1a14dc1df4019979e0ccc7118e0f03ce1a342498d9b027a022c4828f3f1e5620e408e82950f6e013c31f88c100c200640448546810307b403e87d70892016e4b18b1d047620143ea8b45128a05ec23782be808f2f5c5ec805b08d62f7c17e87ab16b229f45cf851717a621040888521103214bc02380b3012901ce0a4819a80af2f3c3d58b010eee029c17684ec805326d45cf8bd708962f645ee809114fa2d6435c80570412213442884bf17a61f2c014828900e62e7c35b8bcd1002024a039c41903de0b6c1698073136a2e7c531876880e72f341f180c7084603443be808d013a01cc1fc4029973e2f74048884d10a21f2c4da805717a62d6435c84bf041229f45ec8bd708962f7c5e787ab02022c0427c80d9063602045cf8bdd179e024442688510f9600a2040cbcd07c6031c14f84cf008203540e7850d010103665cf80fe81af062434d40d597ba160c13b828e81a3084447640cb8d8e242c3c8811e81931ddc5ad842f12161464065869b0c9a03d432f810b0caa0322065c0f105e50326152818c817f05a42e6405b80b60c9a05bc31d0a15023e109834b011d025e1cb8bcd008a0a2422580970ef902d614f80c3010a0e5c5ec408f979a0114144844b012e190a026c08f179a298c144830101f61b1c049874b009a06b408a82250ebd025e0468225090a03ea049c765179a298c36382d90f021bec10640518ac22f7c17e83bf09ea16ec14d8187061a060c028875e809f39d45e98e23179e383c027813d07d101fe5e686bf0d2e052c2638a65027d00be14184e3005d01ee42687a5075a05c40bc4079900a1c62023ca8d0f862064023838c80eb0bf42e9405f831a187c02f40619f1e0e9c20f404f899a388c5e78e0f066604f445d404b900a149a021c0d1092500fe30b8494806f16f45ec80b1071605d400580428057143c11c402994c61da42208764804709745d5826c8023216c20e8010802b056c5ee40118146030400a400f8c760322002cbd10022003c0118005179a17c412a4023800a2f34011863917a1008e5ee8005179a00a4011800f17be004424b8bd517ae2f6401f8b9f0d8e1f7c4b18ae715c21c7c5258a3b136a20045e88bcf000a2f3400488050996048c01b4023801e2f7c008849700562f4c5ea8b9f000a2f3436385bf17ae0e2c5e88bdd14fa2f642aa831b007e0ef40bc82fd03962f3c025817105aa008c3d5830b07b2169c18986930c1500a60028bcd17a218e40158bd317aa003c5eb807f17b1008e1718b0114fa160a007cbd117ae003c3e08bd50f562f3c00880b1009e0e9c1c5802b1b0e00145e686d71b3601d418b8ea1044e032c37a89051c221ef47c78bdf17a616fc73a81eb088a1b1c5cf80231f723cac5ec8f3f093618fc25382fd077a024c30085d3052a1edc166805d013200a42c684b71c460b3c23d807b1f2e01e444a84e9067e0082014cbdf002200ac5e9804f001e1f045ea8005179a2f5c3d58bcf00462f6402e8ea10dae38440f58d87062e366c03a80cb0dea2414795849b074e3e3c11384451e7e18fc04984a70c020a547dc87b7059a0e2c17e85d30162084c3e3900f04fe00a42198ffb1ef603a202ec55d00c1)) (q (ReplayFast.packedGroup 6 0x17dc5cf8a63136a003439d80bb08321fd457e82070cce0dd43638a35002e1c0c08b86f6801f2f5c5e98bdd14fa0c64022843d17be10dc007401397b2000400585f3173e2f740488851109a29f45eb8009087a17dc53189b502a6003439d80bb083207bc57e82e30d8e199c51a80170e021c0c19a81490a3604644ee89ed07020632008c001001617cc5e787ab0bee2f7406c8056801f2f5c0d882d506860cf417187f50c2900364b28b9f12c620140488bdc80172f6400080d317ae144a003cbd305fa004c5e64003973e29f4224812880032f640008bdf000e002c0008bdd000626d4029400b8a2e0ac45e94007800218e45e6400397ae00045ec8003008a0a245ef8849174a14e40cb80630aaa0c6c5ee8a7d16b20e6c3378819071e001c0008bd700062f645ef80630cde10ec0238bcc800f04b4034846b033e2f32001c001179e1e9c5ee8a7d04e100065eb844b000e000c5ef800b00022f5c01b400180022f3c5808bdc80172f745eb800b000e031c5ef8003005a2f4c05a400b80022f3c5808bdc8003001c5eb8bd917be000c0058bd3000225944b1800d17a600b45ee400d806e16f417e846b179e20940fe80a5004100060008b9f083229f45ee400b97ba2f5c5ec8b9f0002000c003829f018e2f7c1cb80c3010a2f3c3d581010a2e084c016812912ce0104070400797b2000c5eb8bcd17ba003c003800d00162f4c008801500222e7c5ee8a7d17be2d64006896512c6201440c8bcd000e002c5e9800317b208b40078bcf17ae0e5c1c58087077a04cc00c80cf07b617042f085e5031e0f9200ccbd700062f645ef8397001a25944b18805179a003c5e78011000e2f740058bd3010e04cc17e838b0ba62e7c53e8b5910320ef4058844b00ba08b40228001010a190c149858d00a223d40ac80a50bd60bbc1db87848023001c5e68b9f0d79003600389a9179a290433f400797ba2f3400c8bd3000e0bdc2da400797ba003400c8bd3018a2104001801107162f645ef82fd0b7a2f5c225800f179e0114144800116b229f45e68b9f08321fd400387f5000600441c58bdf0b7a2f5c225800f179e01141448bd90ac2007c067831d032a00f401c833d06a201a200fcbdf000616f45eb8bd9072e003c5e7828917ba007c06683db0efa1784392806b09d5007e0018bd717b22f7c1cb82830ac22f7422581ef05c62f3400c8bd31216210417e85bd001e2f3c0228289003e04cc04682250d8e03e407d80a50a861d2c26d401f97a6242c420838b17ba2d643928365085215dc2c683c709d60efc0b880eb046d001e47c87c705ba04b400380cf063a00d419e804901f1001e3e28313051229f45cf84190f8e1c9422581ef05b62f4c1c58bdf05fa16f40588397179a0a0c00f80cd0dca0f6c3f185e102ee01ac338837b07da0fc4003401f8f8e0e2c058844b0512182418085e70aee020c1e382b3030e0ad438e80ab0e660f1401980a880333fec7dc8f7b00220e9c7c78bd717b2129c056800d00022f7479f85930a561134001838b17be0bf42de800f179e02c41cb8e231b36384409e82891e562d6453e8043099a2f348078b9f1d42017404383bd0ba61df404c808b120a20e408e82950f6e216c03280150832259c4b1801903c2039c03380c10142008c05c90230c760184460863f1cba00fa00cc44b179e01141b68bdf05fa105c00c80bf05c60b540c38025039900661c58bdf05fa112c5e7804503de0d0409c8417017e0b5200acbdf072e2f3c043877d071616f41de805d05fa02c4225804505121fd40f782dd025a0b6c0578187016e1c741ab83e680232f345cf8801002a00443de80928023000c5ef800117ba00445e68a7d173e105c00c80cd019e0de42e04019979a20045eb800317be2f645ee800f005a2f4c109801112ce0e5c2258bcf008a0a2453e8b9f012e023c317857700320b8c360809280330db41098bcf05122f7c0208341078601640c3808d017e17641a6875e802b2f745e6880117ae000c5ef8bd9001e00b45e982130022259c5cf87f5002a033406783790b8100561cb844b179e0114144809705ba04b402680ae80232f3453189b5173e1da2007c00117ba2d6453e8bcd17ae2f645ef8003173e1eac580877b0252175420b87d705c6259c4b1880510320044005859917a6003c5ee8a7d160217540008b9f0f561f5c0948963100a2d64008859902f62f340058bd300622f7c40c800317b208b403e8b1d0e761dec362877717ae298c10a862b091605c43f787fd0ffe005430884c10dca285434c89df087e08d40c682930542090419a81bb0a0a00640a2872f081215240d984b9075e163431e401992ce0b8c4ce8486801f0bf4225838b00820ef400740158cae08ca008c001173e1eac5ee8a7d16021f5c0948963100a2d643bd82e30baa1b1403e8bcd00062f5c3ea844b128a11b400a8bdd14fa2d645cf80010f5604a44b1877b17b20b8c4b38bd70896010458087d7100a000c20b85d517be0bf41c58011027201e427f8071060500565e9890b03fa044434e807904ce0e2c02f81390205004622582fd071604e4007c4ff029a0c5405e400b885e16d2000cbdf00062f5c2f88bd9063615540318bcf00222d6c5ee8a7d16021dec2ea82e30906003c179800105fa13f41b7800b17be2f7453e8bd700062f640318bcf1602175417984fd02f2) (q (ReplayFast.packedGroup 4 0x4c00382fd10820314117852100aa0fc420c812b001d0046000800b0be617dc5e7805700222f72009c001001617cc5ee8a7d16b22f5c21e80d305120114093831906da17b42f18b9f136a19bc048873510ba08242408bd3097e05a417c829f0e361c1411f82430efa1ad438940118002002c2f98bcf0f5617dc06c400980022f5c21e8bdf001617cc2fb8b9f01a60044144804500120e1c5ec82fd08be2f7402b8b5914fa0034420890b047616ac40c822f0f8a1b7c32f87d714360f7c082800f8d4207ba006cbdf05fa000422f8bd70632002c2f985f717ba015453e8b59087a01141b68387051217b42f18b9f17a601d404385c907ce2434149801d001e158400687f50a4a2bcc3e287bd12c6012a006cbd7008a0d1c00682dc801f2f7c5e985c900aa01a4013816909be10841328164801b0b4c3be400980220a24000800b0be62e7c5ee866f012208244208bd300121f1c38282a3053e0034000800b0be62e7c0088bd917ba02444208b59001d003600686c704c500360088001001617cc5cf8bdd012221045e982090cde0a2400487c70e0a0a7c15187c50002002c2f98b9f17ba0244428884d14fa003408c818d0d8e074a004c001001617cc0088bd917ba2e7c048884116b2003c009865d0002002c2f98bdd14fa2f5c18c8009008a) (ReplayFast.packedGroup 3 0x17a209140028001001617cc5cf80071352000c3108bdc8007000c3e287ab17b200240008007001617cc5cf8bdd14fa1eb42f78805126200344f784148007000c0058b9f000217cc5e98bd717b200240228289087a2f7c5ee8a7d0bde1724104843708be2f7c17e8bd7063217b42f18b9f0022109c007401197be01545e9836f09ba009c00d8186801f0cf45e982d502d204b412d802a8007000400585f3000e17dc0018bdc801300045e787ab001617cc00385f700062f72003c00117ae10f45ef800b0be617b42f185f7173e034c0048bcd17b20c642328011051201145ee8b5914fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400800500000008000200000000000001000a000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400800500000008000200000000000001000a000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400800500000008000200000000000001000a000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 85, 87, 100, 157, 175, 204, 206, 219, 230, 235, 243] 0x808400800500000008000200000000000001000a000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
