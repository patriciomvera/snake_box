import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x13766727e)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xc217c2d81f) (leaf 0x7e07c))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021f43c841) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x2bd)) (leaf 0x1822c450841)) (.fork (leaf 0x1e21c437869) (leaf 0xb7567236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x15eeb6294)) (leaf 0x1ea2d452895)) (.fork (leaf 0xe21a433849) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2b446885) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104a07) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822844c891) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x149e8c288)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1c218428821) (leaf 0x820e410819))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18e29c47887) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d2324638c5)) (.fork (leaf 0xfe1dc33857) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x13a26c4a88d) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1c43682d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16e2a453887) (leaf 0x12ce524a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 38 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(start h 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 43 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1428d4)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xc217c2e851) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x115183) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1b62744d88b) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x16ced229c)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf61b435863) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625c4a893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa1f43685d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023fc7d87f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x15369f53c)) (leaf 0x1e230458831)) (.fork (leaf 0xd219431825) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1c237450861)) (.fork (leaf 0x11e23445883) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1d633c668cb)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xc958b240))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x14227c4b88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x188f0a2ac)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfe1c43784f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12689c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x114201)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b4b4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 46 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(bitC h 63 1 3 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x13b66f280)) (leaf 0x3543a8570ac1562884502a)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c430841) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e21c434851) (leaf 0x11c808))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1e23bc74871)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x165ec4298)) (leaf 0x17e2dc59897)) (.fork (leaf 0xf21a432829) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19e23c4580f) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1de33c6388f)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x126645488)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1468dc)) (leaf 0x1822c456891)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x116a2b)) (.fork (leaf 0x15226448889) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1b234464849)) (.fork (leaf 0xf21dc3a869) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1141f7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x181efc5f6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfe1c43786b) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12f6574ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(inc h 51 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x145683286)) (leaf 0x1da2b45282d)) (.fork (leaf 0xc21742c851) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1121dd)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae32463847)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x2023c458871)) (.fork (leaf 0x1b626c4581b) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x173ee02a0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe21b43582d) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1181e9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1aa34c49853)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16a29442825) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1576a754c)) (leaf 0x16e2d459893)) (.fork (leaf 0xee1a433863) (leaf 0x1021e420839))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d639471863)) (.fork (leaf 0x19a23445885) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1ec3583b) (leaf 0xccd92242))) (.fork (.fork (leaf 0xe218428849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1c22844f899) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x158900)) (leaf 0x118a2f)) (.fork (leaf 0x10716f) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1422644b889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1b23244c859)) (.fork (leaf 0x1021fc3c861) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x60040)) (.fork (leaf 0x1622a444829) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 42 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 77 [69, 109, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [90, 66, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 47 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 63 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1408d0)) (leaf 0x1762ac5182b)) (.fork (leaf 0xc217c2b81f) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021f430841) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21b428831) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1e23bc768b1)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1626bd296)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xd219c24829) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11218d) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1be3446788f)) (.fork (leaf 0x10c17b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x10e1a1) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x14c69128a)) (leaf 0x1e2304588af)) (.fork (leaf 0x380400610bc17028020) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1fe37c6785f)) (.fork (leaf 0x19226444885) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b232462849)) (.fork (leaf 0x105177) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1b43282d) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13225442815) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea35469895)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x2023fc788e1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12de544a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x142e7e284)) (leaf 0x1622b45282d)) (.fork (leaf 0xc217c2c821) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14a23442805) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1e23a468871)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1706d929e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1ac3182b) (leaf 0x15229444885))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d2394648a9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234464851)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023fc778df)) (.fork (leaf 0x15229442825) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1546a1540)) (leaf 0x1161b1)) (.fork (leaf 0xea19431825) (leaf 0x1da2b43682d))) (.fork (.fork (leaf 0x105139) (leaf 0x1c234450861)) (.fork (leaf 0x19623c45883) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1b63346584b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11a804))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1422644b895) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3e871) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x4e01c)) (.fork (leaf 0x1622a452829) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 41 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 66 [70, 82, 2] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 46 7 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x13e6754e8)) (leaf 0x1622b4558a5)) (.fork (leaf 0x10915f) (leaf 0x11221404805))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746689d)) (.fork (leaf 0x3043085109211421841802) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x19231442845)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc58871)) (.fork (leaf 0x13a26c4988b) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1696cb29a)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1d21e438869) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16224447889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d43685d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1c62cc51883) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x150e9a28c)) (leaf 0x1e2304588a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x820e418829))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023846f861)) (.fork (leaf 0x15226444809) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xf21dc2c839) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1857032aa)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1c437867) (leaf 0x119882))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1ae2644b887) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1be35c69897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4004047e0f81e038060080)) (.fork (leaf 0x15229c52829) (leaf 0x1306594b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 40 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(low h 128 [126, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1448d8)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1c21842e851) (leaf 0x1322540c815))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c237c6d85f)) (.fork (leaf 0x12e23c43883) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1e43b857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1776e72a2)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfa1c436865) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2744a893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1171a5) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x15b6af55c)) (leaf 0x1762dc59893)) (.fork (leaf 0xee19c31847) (leaf 0x19231c24847))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1d638c51863)) (.fork (leaf 0x19a2b44888d) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x19a3144684d)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1422744c821) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2b5)) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21bc36851) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1b22644b819) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba36c698cb)) (.fork (leaf 0x2022043f871) (leaf 0x12781e))) (.fork (.fork (leaf 0x10615d) (leaf 0x6604c)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 48 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(start h 2 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(filled h 37 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x13866927e)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021f438841) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x63e)) (leaf 0x20230450841)) (.fork (leaf 0xe21b434851) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1b22844c819) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x14b8e6)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xf21a433849) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10817b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023f47687d)) (.fork (leaf 0x1822844c821) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1458da)) (leaf 0x1822c4578a9)) (.fork (leaf 0x380400610b816028020) (leaf 0x14226410819))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x15226444887) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b2344648c5)) (.fork (leaf 0x101177) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1538f6)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe21b42682d) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2644a885) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12581a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x16e2a453827) (leaf 0x12d6534a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 38 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(finish h)⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 104, 108] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x141e7c284)) (leaf 0x1622b45288d)) (.fork (leaf 0x1c21842f85d) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746689d)) (.fork (leaf 0x14a23444885) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1181c5)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762744d81b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x14f8ee)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xf61bc35863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a626c4b893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1e234466851)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x153ea053e)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xda19431845) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x2023846c861)) (.fork (leaf 0x15623c4688b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x15787e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1de1fc3886f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e25c43817) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b899)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x118201)) (.fork (leaf 0x1622a452889) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(prev h 46 6 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(bitC h 63 1 5 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x13be704de)) (leaf 0x10f1ab)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x12621441803) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19a32462885)) (.fork (leaf 0x1e220438831) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc688b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x14d8ea)) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21c434849) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c718a7)) (.fork (leaf 0x1622444788d) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x123896))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1c62cc538a3) (leaf 0x126e4648a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x14fe9828c)) (leaf 0x1822c456831)) (.fork (leaf 0x1c61ac32863) (leaf 0x720dc14827))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1922a448889) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21dc3a839) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1558fa)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe21bc3582f) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x2023c4708c1)) (.fork (leaf 0x15229c52889) (leaf 0x12fe584ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x146685286)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1c21842e859) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12e23c44887) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce32463847)) (.fork (leaf 0x10a175) (leaf 0xc057923a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x151872)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225449885) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10f1a5) (leaf 0x12b64f278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x157ea854e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xde19c31847) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3346588d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe218428811) (leaf 0x2023f47d87d)) (.fork (leaf 0x1822844e899) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x18ff1862e)) (leaf 0x2023045f8b1)) (.fork (leaf 0x10a16f) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644b819) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1141d9)) (.fork (leaf 0x1021fc38861) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xc3)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 42 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 35 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(prev h 47 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 63 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x13a66d280)) (leaf 0x1762ac4582b)) (.fork (leaf 0xfe1842f84f) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1021e438841) (leaf 0xe55c3250)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e21c436831) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14c8e8)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe21a432849) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c718c7)) (.fork (leaf 0x11518d) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x125e44486)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x14d69328a)) (leaf 0x1622b454891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1922a444885) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19231444849)) (.fork (leaf 0x108177) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1b42682d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a885) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023fc708c1)) (.fork (leaf 0x16e29c51827) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 39 4 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1438d6)) (leaf 0x1da2c45682d)) (.fork (leaf 0xc217c28821) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x3105209411822042804) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21d432855) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1508f0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1c43686b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x1a62cc4d893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1ae35469853)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x124818))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023fc7787f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x156ea6290)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19626c4788b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x121812))) (.fork (.fork (leaf 0xc214426811) (leaf 0x110a1f)) (.fork (leaf 0x1822844f89d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x18c711620)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x10416f) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22644b895) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1b235464899)) (.fork (leaf 0x1021fc3e841) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x5a034)) (.fork (leaf 0x1d22a452829) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 127 [128, 119, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 62 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x13f6774ec)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x10c15f) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3846e85d)) (.fork (leaf 0x111183) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa33462845)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1e23b4748b1)) (.fork (leaf 0x13a26c4981b) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x14e8ec)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21a424829) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22844888f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1a233464891)) (.fork (leaf 0xfa1d42e83d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1478de)) (leaf 0x1e22c454891)) (.fork (leaf 0x1c61ac31823) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c237468861)) (.fork (leaf 0x3103205409011221842008) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d42c839) (leaf 0x120810))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x1568fc)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21bc3382f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2644b817) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x1d22c4548a7) (leaf 0x130e5a4b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 40 7 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(bitC h 0 1 2 (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x148e8a288)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1c21842c851) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6b85f)) (.fork (leaf 0x14e25c47887) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1151c7)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1528f4)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21b43282d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13a2644a885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1ec3783f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x15229c51827) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14a8e4)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xce18c23827) (leaf 0xe21a428849))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a27446885) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x102a03) (leaf 0x122814))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c23045089d) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x2b9)) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc34851) (leaf 0x11b806))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1b22844c895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021f43c871) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf3)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 43 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(start h 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x137e6827e)) (leaf 0x1762b45582b)) (.fork (leaf 0x1be1842f85b) (leaf 0x7f07e))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021f438861) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2bf)) (leaf 0x20230458841)) (.fork (leaf 0xe21bc28831) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x14226444819) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14b866)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xe21a433829) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10617b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023f47a87d)) (.fork (leaf 0x1c230450899) (leaf 0x124641274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x14585a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1c220430821) (leaf 0xc216410819))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13222443885) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b2344648c7)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x10f1f5)) (.fork (leaf 0x1ba2744d895) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x153876)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1da1f43886d) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13a2644a815) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 38 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(start h 7 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x14167b284)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xc217c2e821) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x117183) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1111c5)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1e23b458871)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x14f86e)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xda1ac3182b) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a626c4a893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1e234466891)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16a2a452885) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x153ea028e)) (leaf 0x3603c0600b115c2b048030)) (.fork (leaf 0xea1b432863) (leaf 0x820f41882d))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1c236468861)) (.fork (leaf 0x13623c4688b) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1be2844f88f) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x188f0a612)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfe1c43782f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x116201)) (.fork (leaf 0x1d22a453829) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 46 6 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 61 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(bitC h 63 1 4 (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x13be70280)) (leaf 0x3542e8570ac1562884502a)) (.fork (leaf 0x1be1842f81f) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12621c42883) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e21c434831) (leaf 0x11c888))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c4778b1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x14d86a)) (leaf 0x17e2dc59837)) (.fork (leaf 0xd219424829) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c718c7)) (.fork (leaf 0x1422444788d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x123816))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1c62ac538a3) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x14f69728c)) (leaf 0x1e2304588ad)) (.fork (leaf 0x1c619c32863) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1181df)) (.fork (leaf 0x19226448889) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21dc3a859) (leaf 0xc6585308))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x15587a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21bc3584f) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b235c69897)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x2023f4708c1)) (.fork (leaf 0x1622a4538a5) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 39 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x145e84286)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1021842e859) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1151dd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ce32463887)) (.fork (leaf 0x105175) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1e234458871)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x173ee05be)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1b43584d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x157ea8290)) (leaf 0x16e2d459833)) (.fork (leaf 0xee1bc33863) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ca38c51863)) (.fork (leaf 0x19a2744688b) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc214424811) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1422744c891) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x18ff182b0)) (leaf 0x1822fc588a1)) (.fork (leaf 0x108a0f) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1b22844c897) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3b03e0700d91ac35064058)) (.fork (leaf 0x1021fc3c841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x43)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 42 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 63 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x139e6c280)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1be1842f857) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e438861) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1e21c436851) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x2023c4778e9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x14c868)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21c434865) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11318d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x19e32c6388f)) (.fork (leaf 0x1fa2043e87b) (leaf 0xd259d244))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1141a1) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x14ce9228a)) (leaf 0x1822c4568a9)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13222442809) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1d232462849)) (.fork (leaf 0x106a0b) (leaf 0xc458123c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1548f8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1942682d) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc788c1)) (.fork (leaf 0x16e29c51887) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 39 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x143856)) (leaf 0x1622b44682d)) (.fork (leaf 0x1c21842f859) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3744e85d)) (.fork (leaf 0x18a29442805) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19e32463847)) (.fork (leaf 0x1ea1f43c875) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1e23a458871)) (.fork (leaf 0x17626c4981b) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1706d95b0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf61ac3182b) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1a626c49883) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x1e238468851)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023fc778bf)) (.fork (leaf 0x16a2b452885) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1488e0)) (leaf 0x1171b1)) (.fork (leaf 0xca18c22825) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0x108139) (leaf 0x20238450861)) (.fork (leaf 0x15626c4788b) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e899) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11a884))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c4a889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3e861) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x54028)) (.fork (leaf 0x1d22a452889) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 54 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x13ee764ea)) (leaf 0x1622b45588d)) (.fork (leaf 0x10aa13) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3846e89d)) (.fork (leaf 0x3043085109211421842083) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa33462885)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d893) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x14e86c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xe21a424829) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1622844888f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16a2a4528a3) (leaf 0x127e48276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x14785e)) (leaf 0x1822c454831)) (.fork (leaf 0x1c619c31823) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1c237c50861)) (.fork (leaf 0x19226444809) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21d434839) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x15687c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xe21bc3384f) (leaf 0xb0559232))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x4004047f0f81e038060080)) (.fork (leaf 0x1622a453889) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 40 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(low h 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x148689288)) (leaf 0x17e2c45788f)) (.fork (leaf 0xc216428821) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x18e23c43883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xfe1e43b837) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1422744d88d) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x152874)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe21b43284d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a25449885) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1ec3785f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14a864)) (leaf 0x16a2cc52895)) (.fork (leaf 0xee19c31827) (leaf 0xc216428849))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x15a27446885) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3344684d)) (.fork (leaf 0x10117b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1822844e891) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2b7)) (leaf 0x1822fc50841)) (.fork (leaf 0xe21bc36831) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1422644a889) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021fc30841) (leaf 0x12789e))) (.fork (.fork (leaf 0x10915d) (leaf 0x73)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 43 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(start h 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x140850)) (leaf 0x1762bc5582b)) (.fork (leaf 0xfe1842f857) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b634c6589b)) (.fork (leaf 0x2022043e871) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1e21c436869) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x114a27)) (.fork (leaf 0x1b226444819) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x161ebc296)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21a433829) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea394718a5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10a17b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023f46e87d)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x124e42482)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x14be9028a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x380400610bc16028020) (leaf 0xf21641c819))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15226444885) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d2364648c5)) (.fork (leaf 0x104177) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744a81d) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x17def42a6)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1da1c43684d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a885) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x12589a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1ce2a453827) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 44 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x14267d284)) (leaf 0x1da2c4568a5)) (.fork (leaf 0xc217c2c851) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3746685d)) (.fork (leaf 0x18a29444885) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023c474871)) (.fork (leaf 0x1b62744d81b) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x16fed829e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xde1ac3184b) (leaf 0x13225444885))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e2384688c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2023fc7b87f)) (.fork (leaf 0x16a2a452825) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1546a128e)) (leaf 0x1101b1)) (.fork (leaf 0xea19431845) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0x2702e02003906c0d014018) (leaf 0x20238468861)) (.fork (leaf 0x13623c45883) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1f43d83b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e27c4d88f) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1578fe)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1de1c43782f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c64899)) (.fork (leaf 0x1021fc3e879) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x42004)) (.fork (leaf 0x1d22c4548a5) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 41 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 46 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 12, 92] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x13de744e6)) (leaf 0x1161ab)) (.fork (leaf 0x10615f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x12621c41803) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19a32462845)) (.fork (leaf 0x1e21c428831) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x109145) (leaf 0x1e23bc68871)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x168eca29a)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xf21c434829) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a22444788d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x15069928c)) (leaf 0x1822c454891)) (.fork (leaf 0x1c619431823) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c237c6c861)) (.fork (leaf 0x1922a44c889) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21dc34839) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x184f022aa)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1de1c43786b) (leaf 0x119802))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x16e2644b887) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x20238460881)) (.fork (leaf 0x1d22a4538a5) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 40 4 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 65 [67, 73, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 52 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x144858)) (leaf 0x1622bc5588f)) (.fork (leaf 0xc217428821) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3846f8db)) (.fork (leaf 0x14e23c44887) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19231c43847)) (.fork (leaf 0xfe1e43b867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11219b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x176ee62a2)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16a2644a893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xc216424819) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1161a5) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x15aeae55a)) (leaf 0x1762d459893)) (.fork (leaf 0xde19c31827) (leaf 0xa213424845))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2744888d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3446688d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c22844e899) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2b3)) (leaf 0x1822fc58841)) (.fork (leaf 0xe21bc36869) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1b22644b889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021fc38841) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x10215d) (leaf 0x64048)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(prev h 48 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(filled h 35 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x13ae6e280)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xfe1842f81f) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e430841) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xe21a428831) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1656c3298)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf21a432849) (leaf 0x1021e430859))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x11718d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c62ac528a3) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x14685c)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x10d1df)) (.fork (leaf 0x15222442809) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d2364688c9)) (.fork (leaf 0x10a177) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x112a23)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1da1f43682d) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023f4788e1)) (.fork (leaf 0x16e29c43827) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 39 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 51 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x144e82286)) (leaf 0x15a2944682d)) (.fork (leaf 0x1c21842f851) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x3105209411021441004) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1d432855) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x2023c468871)) (.fork (leaf 0x17626c4581b) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe21b43584d) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1161e9)) (.fork (leaf 0x1a62cc49883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1b635469853)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1ca2d452885) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1576a7290)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xde1a433863) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ce39471863)) (.fork (leaf 0x1962ac4788b) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f61f43d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1822844f899) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x158880)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x10616f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1e23bc758af)) (.fork (leaf 0x13225c4a819) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c236464899)) (.fork (leaf 0x1021fc3c871) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x5d03a)) (.fork (leaf 0x1d22c454889) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 42 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x142854)) (leaf 0x1622b45582d)) (.fork (leaf 0xc217c2e859) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x113183) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19a31442845)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbc571238))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1e23b474871)) (.fork (leaf 0x1762744d88b) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x16c6d129c)) (leaf 0x17e2dc53897)) (.fork (leaf 0xde1b435863) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x340580a012223044010) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1a233464851)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16a29451885) (leaf 0x128649490)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x15369f28e)) (leaf 0x1e230458891)) (.fork (leaf 0xda1a432863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846e861)) (.fork (leaf 0x115189) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a42c839) (leaf 0x120890))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4d88f) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x1887092ac)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1c437867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae2644b817) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee35c69897)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x110201)) (.fork (leaf 0x1622a453829) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(bitC h 63 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x14968b288)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1c21842c821) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x18e25c47887) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b2324638c5)) (.fork (leaf 0xf21dc33857) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744d81d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1c43684d) (leaf 0x2023c4608b1))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235469895)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xf216424819) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x15e6b5294)) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21c434867) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d2394718a5)) (.fork (leaf 0x13a2344280d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10317b) (leaf 0x122894))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822844e821) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2bb)) (leaf 0x202304588a1)) (.fork (leaf 0xe21bc34831) (leaf 0x11b886))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1422644a819) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021f43c861) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x7c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 43 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(start h 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3512115c22b048b08dc698422b845609161208245844e091668d82459a3a091668882459a260916681824599de09166748245983233aa010c021048b08c4122c23d048b009c122c003048b08b4122cddd048b08a4122cdbd048b376c122cdc7048b3514122cd57048b359c122cd77048b3634122cda7048b361c122cd89048b35fc122cd75048b3594122cd55048b350c122cd3d0e8108a60138229845608a611b8229846208a611e8229845a08a60018229804a08a61148245847e09166c582459a3609166d282459a6209166df82459a8a09166d082459aae09166c382459ace35da013c027048b000c6bc4027804e09161168d68804f08f4013c0271ab108f6118823d847a3522118c231048b08dc6994231845608c61188d2084570904115c22b1a09090667e824183c633fa11fc23f1b5900860108241800609061168241804e090611e8241846e090611882419b8209066e182419b5a090601282419b4a090611482419b1609066bc82419ad209066ac82419a92090669982419a3e08fe688823f9846344a114cdad045335f4114cc391afd00966d680259b26009661e8d9480430094010c23d0043009c010c003004308b4010c237004308ac010cda9004336ac010cd9300433654010c229004334cc010cd4900433564010cd69004335e4010cd8b00433634010cd7f004335dc010cd670043355c010cd45004334c4010c021047f341411fcd1b047f1bac689402199fa00860108cfe845308c4114c22b0453347c114cd210453344c114cd050453046c67f4025845200960018025845a00960138025847a009611b8025846200961158025844e00966c780259b2200966be80259af200966b480259ab200966a380259a92009669d80259a66009668f80259a42009668880259a0e0096012823f99d233ba11ec237047b08f469a42379a5208de0f28d2a8453000c114c2291af5000e6b68003800635ba114c22d045308a46b5422d9aba08b60f48d5e8453009c114c2291ab5009e1208027847a009e6a580279a9a009e69d80279a6a009e6948027804e34aa114c229045b09046a74229845a08a61148d38845b08dc116c22d1a4d08de11f8237846e343a11fc245047f08fc67d4245a20609168808ce6848308a4120c23d1a6d08a6116822984523492116c237045b08b46864237847e08de11b8cf8847f440411fd0ff19c908f6114823d8462348a114c22d045308a4685422d846e08b61168cf6846f43fc11bd0fd19c508c6114823184563422114c22d045308a467a422da1fa08b687d8ce0845708a4115c22719e508a687d8229a1f2337a113d0f9044f43dc66e4225a17208965fd90b48017002c7be421580163dea109c00b1ef108360058f7684173dd4005cbf31ee10026004800b992e002a104c0090413325400540078012001e649800a800b0014003cc8d000d080600282019916001a0fdc00503f7322400341f5801207d6629800a80070014001cc37000d000600080039866000a0f8c00103e330c400141ef800207be617800283d300040f4cc2d0005079600081e5984a000a0f1c00103c7308400141e197fa07865fa8c0e83bf2fec0efcbf3181907765fa81dd97fa302a0edcbf303b72fec60441d9958a002a0ebcac10015075655d800a83a32ad400541c1952a002a0dfca87001506ee5048006836f281c00341b5940a001a0d6ca03000d06ae5008006835327fc00341a793fa001a0d2c9f9000d066e4fb80068333277c003419793ba001a0c7c9d9000d05de4e9800682eb273400341739392001a0b8c9c3000d05be4de800682db26e4003416b800e05ae4db800482d3001c0b4c9b50009059e0038167936600120b2c00702cb26c40024161800e05864d7800482bb001c0aec9ad0009056e4c6800282b320ec00141538f22002a0a8c78d0015052e3b4800282871d9c00141418ebe000a09fc6af000d04f6356800682731aac00341378d52001a09ac6a7000d04ce352800682631a8c003412f8d32000a094c6690005049e3318002824718fc001411f8c72000a08ec6370005046e31a8002823312a40044111894e0022087c4a5001104362518008820f1284004410588fa002207bc47b001103c623c800881db11dc00440e988ea0022073c47300110396237800881c3119c00440df88ca002206cc46300110356230800881930024064c45b0015030e00480c388b2002a05dc0090177115c00540b9801202e622a800a816f002405bc453001502d61e7800481670f3400240b187920012057c3c7000902b61e2800481530e7400240a7872a0012052c3910009028e1c7800481430e34002409f8716001204ec3890009026e1c3800481330e140024097800a025e1c08006812b001404ac37b000d024e1a8800081230d3c000408f82ee0022041c173001101fe0b8800880ef05bc004407382da0022038c16b001101be0b3800880db04fc000406b827a0002034c0b90009019e05a800480cb02b40024055814e0002026c0a50001011600080458146000a021c0010087027c00140418002010604e8002807f000401fc09b000500f6000803d8132000a01dc0010077025c0014039800200e604a8002806f000401bc091000500ce0378000805301b4000402780d60002011c043000100860208000803f00fc0004019807a000200ac03b0001) (q (ReplayFast.packedGroup 6 0x66c20bc1a9130d018e384806380c6105e32d8bf6882b2fc420ac7751211104e4718bf08823279c208c9ed03b910261e9840987fe113a07fc0ff08130dbc0ed440597de101614e8290868f0d1c5fc440184ae2fb21c6c08b071b02141c6c089071b0e345fc43fd817a0ff606281da87e70fcc1fec57518050fce5ac8c0087e31df422543ef87de0fc660b803487df2f9c1f7c06507df019c01643ed8376077212dc06504b7019c12d43eb813e0fae05883eb80ca076a1f3c7a117d50f8e43683e390e60f7e1488bee87b7214c1edc85907b721841edcbeb07b3060410b43d597f20f56181834687a3191c3f943cf97f20f3e1b383cd85ea0d1a1e5c757079732ac3aa410d842e0436110810d80e6043608681de8793131410b43c797f20f1e56683c783ae261a192c32517ed0f163ab83c5996a1d6a1e1caf307872bac0f043bd95fe0ef658081e085cf1eec17343b197a630021d4cbe7075319f41d1c9150c590e861b48518873f06141cfc7a717d50e764368bee873706041cdc18507372f9c1ccc6cd110506c60bd81b183620e5e1bf8520858f0b1c45743958d9a0e563d1888a87232f9c1c8cc1f005f00bc5f3438f944a0cfa1c6ca19071b1df43a84389871240ca1c5c38920690e1e1c39088871340ac1c4c20120590e1e8418387841242121bdc37b070f07741c3c87111150d461a8904a870b0d448264383a0b60e0e208905c82e7428c0b9c4e5214904c63a881318eaa04c60b98131826207721c0c00708d90dfe26c837f89a2077a1bec8cf17dd0dee35c837b8d9e07721bcca2b18010d7629c835d84020d72087cc03021f176c087c10f06f313640ef436f8e4a0dbe0818bee86bf2fc41afc775120d0d7620383a286570cac5fb432986522fda1adc3b106b70ea40ed435991c2242a1abc775120d0d560038355899611b21a9ca0d06a728540ee4351a0860d460029044869f1e0c483434596762fb2168c80905a10d0e247846c821f176c087c10f0bbd0d066008341942e0cfe5728b8e86730614441433794220cde51081dc847708ec19bc85b17d50cd65dd8c02865b2fb4196c86d11110c660428be6862f300c18bcbb7062f06ac5de431581da077a189c67d12f9016e02d83138c9e2f9a175c49505d50c465738311898e2fe2187c10d061f0464290430d88960c36640844686171484185cc830a350bbe0c781dc85db28dc0ee42eb86e2146a174c1dd05d321c4174c6d111590b1e16382e78f860782172cb5517750b8e11c851885c318c45f342df892e0b7e24c82df97d60b7632b87f285b72e5c600418b8316085a16cc1c305b3072c0ef42d7811a2fe216ac6d105ab1adc38742d38bc2300a168c80f05a3071c168c1e105a308240ef42cf875e0b3e1d381da80c70174031c063059f2f9c165c6c50e110b262ef8c02858f1eec163c86f115d0b165f682c58f460b0e362888282ab0554160c90717e10afe1968bf6856f43cc882425184a2401215ac25120050ace1289000845308a475a42b184523aca157c2291d610ab61148eae855708a475642a984523aaa010c0211c8109261248e2c854f092471542a5849238a2151c2491c4d0a861248e24848b0914702429f848a380a14dc2451c010a661228dfe852f09146fe4027804e37ca144c0271be108f611e8dd4850f08f46e942318462367a141c2311b39094e1298d828503094c6c04003800635ca13fc0031ae108b61168d6284fb08b46b0422b8456354a125c24b1a8109ee1258d3e846f08dc6974279846e34b2120c2411a0509de1208d00844f089c6784275844e33ba139d0f719b509be5fd857884d72fec298426997e60cda133cbe704cf00ac133cc110059098e27c82638b8a113a130c90b17e1096e323825b8cb200d601a8be684b32fb412bc7a11105029e22280a7814e112212ac2f5064909467fc825180023fea114cea7045307c47544027847a009e6ec8027804e08a211ec231047b08f41284027847a009e0138da68463094c118c2311b0908f6118823d847a3622129cd7d04a735fc36142519b4609466dc82519b7609460128d9c846308c4128c0031ae908c61188251845a3592118c22b046308c46aa422b849608ae1158d42849734ec125cd3d011719fc045c08b17cd00861248021804238ba124ce21049307d47114021804209260138249847a092670e82499c16092612782498492092e6de824b9b4a092e6d3824b9b2a092e6c3824b8dd235fa124c24504930084124c22b049308c4124c22d049308f4124c00304933874124c24f0493387c124ce0504930934124cdf10493375c124c2490497350c125cd550497092c128cd6504a335d46c4424f9c16093e704824f988a36b2126ce0b049b3824126cddf189d092e115824b8462092e116824b8006092e705824b9bae092e6ec824b9b8e092e6dc824b9b46092e124824b9a86092e6aa824b9aca092e6ba824b9b0a092e6bf87388493371c124ce0b049334f439d4021848a00860108e06848b37e4122c1ef1bf500860108245847a091601382459bea09166fb82459bbe091612282499b0e09266d38249845209266eb82479b8a091e6258dc6845308a46de42459bbe09166be8245987635fa013c23d004f009c6c6423d847a09160018d76847b08f4122c22d1acd08f6118823d847a355a010c22b004108c611582318462) (ReplayFast.packedGroup 6 0xb5a122c24518010e561cc8bec86870e545f64007800e0d0a1a7c34f17e1123e2478bfe87230e4401a435d874e0d7203ac1e500e90a5614a8bee851f0a3c5f7417983ea05e2145c28b17dd164e2ed8c028b2324245f8458f921a2fc22c6c8cb17dd0c9e1938bf6806300c45f3402d805a2f9a0dcc1b917d5162e4688bee8b1322245f64587910e2fb22c2cb8f1801160e4c28bf88b0325fc5fc41ef92ae2fda0a2c1ef028915fe2ee8c02851b0a345f745798bc6300a2bbc98317f115d64c38bf88adf001c54541e997223002055c1e9015515b63fc8bea8ac315845ff456b8fea2faa2b4c7fb17d5159e3f98bea8acb1fdc5f545638c662f9a2adc88317d90e4e0fd8392805700ac5f3455783d21a7a2aac95b17ed154e4aa8bf685a31df43ab41d383a60b4206ac21b01ab085c06ac1cb01ab070c06ac0d503bd15461b585188a9f25f45fc454d9552153655181e08a9307ec4e5425597ee09561df825586d2095602c825489d72fac275c2e70ff1129e27584a689ab1d4426ac75b09ab05b426ac1a709a908be5f6822f8d7e09620f8c1f1045d151e1b58444844f089c68b44c7898e3aea2a2c4c71d79150e2638ebe8a833c4478a453f9e223c5a29ecf111e2514c679c8f3c8a5f3ce479f44c389863d32295c4c31e9d14a62638ec08a4f131c761451f9e223c62288cf111e3514367888f1c8a133ce47a045019e723d0a27ecf391e8913ee2618f5089eb130c7a944c18982409a279c4c1205112fe25f905689e312fc82c44b98972420225ac4b5212112ce259909889df131c76244ed89863d52255c4ab21b1009e0138e3e895312a4860447b88f64322010c0211cb10b7616e8bea89d714f45ff407b839201ee03d843885af2b6c16bcad705af0b5c10b429188460a42274c7a309d31e84274cbe709d302140c544e78f5e139e3cf81e089cb21643f9427597d609d63d1827489bf284c21e44dd8ca213763228c0689b72fac26dc7f509b7227c38844d78116135e046875089ab04f40ee44d395ae2fe2267cbed099f21c4267c6b7111508663d182198f4208663d3821997ce08660428218899b2cdc44144c98e460df2248c86f1115095e12b8bec87a327941a9428997da0a26438849084eb0f445f5424f90da222a126c71b049b1c8c0ee424b8f4a092e3cd83c2849318bc5f34245942e09165e2843084832f9c120c02b0483304c018423f8e1208fe385823f8d8210f211bc23f1b69008601080278492009e0138237846208de1298237800608de1168237845608de1258237846e090611382419a2e09066898241848209165f58245848a09365f3824d80be3442122c027048b08c4122c253048b000c122c22d048b08ac122c24b048b08dc122c227048b345c122cd13048b192c6884241804e0906118824184a609060018241845a090611582418496090611b8241844e090668b82419a26090632c8d10804f0904013c23d004f009c122ce19048b093c6da4241804e090670d8241853e090670c8241849a37b211fc23f04830094120c2831b6d08fe11f8241844e090668b8241846e09061258241845609061168241800609061298241804a3662113c241044f089c122c273048b3364122ccd7048b09d4122cce9048b30546754027848a009e0138289850e0a266e382899b8a0a2614484c99bbe312a263ceb7098f08ec75c44c39e92130e2098f468983407c260c1fb204112fe82884bf86f2413a25cd07b0973001c83e44b5a11a12d6234908a8967424c259c009212912ae60084aba1a612ae86a84ab895612b65b08bee89574354255c3f321a512a685d84a9980212a61a290bc88f7430c23dd0c508f711ec253cb49180511ee23d8bfe894b0fa4218419d8d6a077205ac37f05a5029e32680a78f461fca04cc4450133112404cc0a70133026405ac0b503b506560ce8195832a3012251cf7f0947245c7c044a19f2e12867cc84a1926e12864958c06893f1e843f94499817a1266062842489231adc44343e787ce0b7a247cc6d0ac1120e28284838a1e086a238cbef08e3235c238447d832e077223dd0c308f714f4862447982fe11e60c4837e88ef1e84445447591162fb2239d0e721d511c6436837c87370e6c5f6441d980210765128430852721b420e419185262fba0c6c191031b063460241a1832606860d081de88df364c237c6dd1b29039628e80e581ca1462236c22108db30ac10f446b9c8611ae3e28e4488af023422b446989322ffa233cbf908cf2604233ccc712fd11961eb846587c2076a231c62d17cd118660184619692117215fc327057f305c15f445f846e092a22ecbbd1805116e305845b876a111222ccc0508b301440dc43239efe0c8e48f8f8086373e5c18dcf9906370c6c191c3231809115e5fc84578116115e04284579306115e48a8be688ab0e9422343ad88920eb622283ad875a1092219c4330855114e1b88453886a111221ec6d1087b1b6c0ee4439843210e66328220886f022c21bc08d085510d61d28435875a108a11dc23b17e110ce5fc8433995a261a218cb93180110ae4c08bf886972e54600434997f20d261a4834b983e0d2a212c3ff084b101c0ed43998f460e6216fc49505bf0b7c5fb442381d6108e07981da8843266c210ca9f1669107646b88ae88332fc420cc7851211105e4b0841792d6301a0cdcbf90337))) (q (q (ReplayFast.packedGroup 6 0x1d422f1c2390bc7126c29245e197f2178650885e18d06177e3ae85df836e119a2eec4130b25176e5fb85db86d20c922ecc24d0789175e68885d780be344a2eacec70bab21cc76442499f9a09267e582498b8209264b18c06823f2f9c08fc643023f1c4408fc11f04910d8e206836386c6113a0c2c1850bab06042eac55b0bab1b145f3446397ce118e0458463811a118e23185d5923e2fe22e9c2f90701174636285d18c921c22176ca3b05d9039e07381de879b2fe41e6c0890799170e6e385c381ea37122e0cfcd0b8325bc7e543219f320c861908f96879b0f345fc456382a6158e0a888ae85df04cc177424997ce09261248563995a158a2bec08b0af916fe22285bf889216fe05982ce833b1b1c0ce449390b22faa054c3a701510cd624983348b7b11fc2dec48b03bd0b765f582dd95560b722dbd05b0b6f124c82e45a58116169604685a5810a16921d1c3a317cd169623185a5922a2fe21d1c6490745124e52385a48913124c244c48903bd16c622585b18b6a1582182c305070102a622580a9815215822d7c44b0b5f31ec22445ad85fa0e020cac18d032b06540ef45ab9252301a2d4c05f0371169e17d81da8b4b29140ee45a39f9a168e4b48fca8b3f3eac2cfcfa70b3f16642cf45a186e2168624d85188af7074c2bd459f9f86167e7df859f9fb6167e7eb859f8a7e166e29e859ba022166e807859b8b36167e2a1859fa0de0ac22cec25d17d5162e1e18c028afb20bc10b457b90da162a22dc37108b515de2a785778aee15ee0b6857b834a0772286cbeb0a1b31740dc405f80be14363258be689e302fc278c0c703b513b621284ed859e112a1e0c3c117fd087e187821f8962087a263c677180d130e7c28f9c84573e147d1420d8a1a0832105c22b041512ce286820a895b3b9427842819dca0a0213bc2771d990a6614c8e7a8953398473d447b9cc23a02151ce371c91094e71b8e4e845b08b4129422b845609e62768279898e09e6261827984f20a8e2598299895a089e2548227844e11ea0d7c183035d089e1518227846e0a62001c227000512ae11384aa8463089c118454b844e167a115c227045513b611384ec898f089c26344c3844e130a13cc22704f112ce11384b2895b089c25644a9844e12a223dc22708f50a8e11382a28533089c14c4389844e0e221c5c227071508de11382368837089c2ce4283844e0a0a19dca510cbd0b36166833a87f7106c1fd45338a9614ca11ec57d0af508c6118823c8b3f08c46e7459d8462167a141c2830b3912ae14184aa87130e246e5438b8716372a001c0031b95167e1c48dd08b3b0e2c6e844ab8006374211bc003046d0d4625590e0844b42a411242b186a24282157c2b1055d166e158906684a33f8412845419fc215022cccfdf0a81165e7d78fc68a633ebc7e4400b80163e4a284c5311f250ab628482ac8a4f142429345018a02149a2cacedd1de9130676e8ef684533a34114445f9d1a1302010c0211ce50a7e0108e70850f0a1c14f423d847a117a1c4c3891b61000e0018db08717000c1c5427399d209ca2a2cceb04e50e166758384855f0abc8344543855e418a001c0031b3108c600182308713000c1c444aba19e12aa112d0b104490d4683983508563405415842519fee09422a0cff504a10ad67f982b48a7f3fc415a42b39fde0aca29ecfed0565002e7b7800a8a633db400542159ed60852297cf690429084e7b382128a573d94109420d9ec60832294cf610419082e7ae820a855b3cdc15645279e6a0ab2155cf330555147e79882aa85533cbc15445119e5a0aa2150cf2b05410a5e79482a0845708ac14b450d9e4a0a5a115c22b1e4d1426787850c8a033c3428644fd9e16144227dcf090a2113d6783851e89e73c1428f44f19e0614fa277cf010a7d13b6276854085033bf42a0422b84560a02276ceff045708ac77144c79dce08ae1158eca898708ac76742299d4608a2260cea5045109fe750827e897f3a7c13f427d9d3a09f225cce9b04f909ee74c827a896b3a5c13d4279896a09e213bce9304f108ae1158276896b3a54115c22b1cf112ce73e822b8456397a256ce63045708ac72344a99c9608ae1158e3488f708ac71c42a79c2a0a9a152ce1305490a8e23d82a284a7383c151422b8456094a23dc22b1c210a7e6f7829e88bf37b414f429b9bd60a6a1f9cde905350a661f98298845b379414c422b845608b21f9cde7045708ac6e4423784563732118c231046d0a0e1418236845708ac6d7438b9b6608ae1158d96871308ac6cd4227844e117a15bd0ef056d0e1e87882b684e7335c139438599b209ca112c47b044b0894254435189660d4625a8351870e0d4683c84b885630ac427842af855e12fa158c2b107090abe157835085630ac482042af855e40fa158c2b107150abe15783888563407427942afa0361302156c4fd09d90aae28084f48553142427d42a18a5e14aa14bc53109850a0677d853c845308a4277427f8562149a13ec2af0a5109ee156854284f30aac2a24277898e09de74882a884a73834150422d9bc60a5a001c00304a508ae1168280800708ac001422d84ee09fa115c22b045909de13e82779aa209de13d82779a2a09e2139c27704e709cc67643b987e612b21ccc3b9036327c45fb41af835e06c21bdc37b17d90266032809884c7326c13142d795b2) (ReplayFast.packedGroup 6 0x11f22a9c43d115507be0f78553998e154a31dc6a90c7718ec374d00f055d0a7e305829e8dcb0ad4372c2af0dcb403c159c53d05670acc372c6231fa51b8e1b88446850f3004143ca0f050d113622686e399221112370cc6110690b0e3d582c28c231dd4308c6bd0e110b8e26282e28bcf1dd42f3431397f20c4e48a83128baf18442eb46d986e21b661db8444837f06fc36cc15103c106664578199833222c236acc010dab286c21840f781ee1b5607682d28d731df435c46c986ee111235dc3690d77125429146b994361d42348cdc70d233714348c6310d2303fc5f7436f9b8e0dbe1b78dc480372f9c00dc5450037006c1c242a5854a1a422a1cf210a87231478f42b19cee0ac64018e74855f4044157c2af0563150c15846b78d6e3e6212ac64704ab195c12ac25517cd1ac632b86b197ee1ac624a86b1876a19b234fc04b0d3f003c01843078d620c1e183869f86b61a7a35bc9351f2d1ac61e986b187fe1122183c1db060f0d6c183c3dd08890bde18382f785ee2f9a158d06f05611abe72286af8816390a356c8b10d5b330c45541418da605060a087108d571efc355c7c10d57105c17346a9a15a1aa60b982248adf2aa42b7cb370add1a9e7cc86a792623e5a352c86d1161088e0bf82238386088a351c0850d472f9c351c7a30b491a861d3869f880e111a34ec7430d3b2dcc1be469b884a111a34cc71b0d331c8c208469785ce159234ac8e118051a4e25d86938916146233fc51b0cff146433fc4bb06fd19664f3865993da19660998659834e19662088659837610c2310c7510c43069c3ad46198792186610d861980de186208cc3110a3101ce03981188baf26a42ebc9a70889167e425859f892e2faa2cdc3ff089512ae32c84ab8cfe166a13cc65904f319fc2cf42298c4208a62eb8278844f1884113c5d7044d0086010822888bf008422f40038bae000a1c5c5d709550e262eb8388854f175c1c542378bae08da141c5d70505094e3108252846308c4153454b8bae152a157c67f055d0a8e31082a28563196415845438cfe150a14cc5d70533188414c420b8bae082e310820a8d23188471d45138c4238f2013c0271cad134e1f284d389a60fa2283c5130a0f141c0c54609934e18221f4c3e90b0918264d48609933618263048444834f04cc0d3c1a703b91a3e5f6868f90da0d0a30cc6190a3119ae56c866b8cd6085a02dc05b0d1f017c5f5468d8d7e161a345c24d0ead1a264cd8689933e146214fc36b053d1a1e219831592ce0c564af8c068233046418a46858d7a1a1632387088d030604340cbed0d0317445f345fb9f9a17ee4b68fca806700b4019c267006700cc602414b831e052e0a585fb83ba17ee51a8c068b5b12342d642cb8c8e0b2a2a4c17b0a93060c0ef43cd9222152214fc4970a310a1e5af8430848f17ec1e64021804e008614f80219cba008672d80218042091e721824798ae3912118c5d7046308c4123cddf048f091c14346239fc6188e3118fe48cff40dc33fc3992071196684e86598622426a013c0270c4338c4310c39f1c65175e68985d79a22175e2eb86218cb22faa010ce5500410a1e2a5828685ef0bdc310c62117ed19e632b87088ceb0eec334462f839a18be3178bee86230c4460046719efe19c617f8f808cdf04440ef466d97ee19b632c866d8c8e19b62ed866d85ea2f9a148c29117dd106e211828e816b02d460142838506106e012841a8cd72b6c600466987ca151a333c4950ccb0dc428c46638a3a198e63e85208cc312545fb465f887a1c3232dc8770b0d186e25b861b8396086a22ec86f08b912be28d84af8a3a12be23f84ae8adb2fac2b6c61b0ad9186607286198a3a186624586188c9f19ec327c6cd0ea1190e0b7864382ee0932320d0cb06a1039e28c80e78a36039e25e80e78962039a163c86d058d18fe1b4863f898a14621d0c495074118f631e8bea819b03340ed463d8f42187231dd0090c770ddc803425597ee095624a82548c732cdc30e463783ce3a3a31acf990c6b31e47cb43079efe0c1e1838f8089d72fb4275c4eb17d518ce3cd84748c63371c318c7251b8918be73b862f83a639d2316c3790c5b286c22246239f9a188e63f8fca88bb300c22ec1e108bb0f0c22ecb4508b918867bf862192323e02199c327066731dc19443319f9a0cc67e5833186660cc61988c0489d713ac310c4750c4321bc310caa10c432a9c0f0431d9f320c7618e8f968c3f108c5f7461d97d61876275861d85ce186e65985688c3304640ef461797d6185e2b486178ace185e55382e68c1b3ba430646158f4a18563cd81e08c23266c304460f81161d42306c4ef052d181e39386068c130f945fc459b8456166e7e0859b9fba166e29f859b8986166e7de859b9fb2166a303c0ff0c0f1c74303c20103b912be25781de8c0b2894301c36b17f1102e3e8860285df3914177c1a11c8506b60d682ee8807416c201d05d0807100c205c40b03b5180e3e681e08c0328945fc45ff8d9a2f9a2fec7270bfb1c740ee45fb898a2fe22fbc7170bef1c8460342f79efe0bde17b8f80839b39dc0e6c1cd1ce917ce17a85f3811200aa2f6cbed0bdb21bc2f6c79b0b1109161228bf88bd7203c2f5c80903c10e7e1cf8bec8bd3191c2f4c6570bd32f9c2f4c3cd17ed0afe15f8bf6879b2fe41e6c3690799179e33d85e58d7a)) (q (ReplayFast.packedGroup 6 0x13023ddc3231da11ed617b8f88804f009c74342318462394a3d3c0271d111e2e1918ed48f0b0c8c76c46f185ee3e2a372c2f71f1d19c61188e508a273efc289cfa1090b3f74289417d82fa12160c381de87570eac3da43ef8a6e0fbe242856080cf2f9c033c06707dd14fe601853f81d61e9a24fc49f17d50e3e5f3838f85fa0e3e0c3802a855f0e3c60042798f2a09e67d582799f4e09e67e282799fb609e629f827984a209e6157827984f219c680786718e6a1e2a272c4e517d517566c985d5987e36522d3cfa10a273eec22fc79508bf3f64372445597de115607583de875b11541d6c46507591156203845486670ccc5fb4021804e008622f80218a2600865f780218042169e1588e8e8a27009c289c1cd08bd009e1188027804e144e72885138a26128e2358e5c864717545f642f789460bde5fb82f785ee0c8e1918bf888bf3a1c22f415597a2055642c815486db2fc41b6c84b02a90d861b0836d86da30122ccc39f0b331bc42ccc0890b33317c0c54231846214f6705853d8ef2382212dc06104b7096c29ec5a700550c863ca83219f660c867d583219f860c865fb832197da0c862ea83219dc20c862cc832184f20c867c483219fb60c8629483218a7e0c8614b8321855e0c862778321a01e0c8677483218a7a0c8676883219fae0c8625a83219f7e0c8673f83219f4a0c8673b83219cea0c86190878486470c8c338c67117cd17ce2f98be687a30f443a442478f1e091e1a5824786f2091a3dcc7b917d90ace7df82b39f420ace7ee82b39f760ace12882b28f731afc2ad462d8d520d42301ca250c07180c316465f892a197e175865f86e2197e2b0865f8b8a111a0aec15d0cbf059c32f449197da12463cd84908c33131430cc36b0c310ea65f383a98f460ea231dcbef0c7721b431dc24d06f900762a2801d803a0e1231ac7950c6b1ebc31acfdb0c6b14fc31ac5410c6b3e9c31ac1730c6b42b431ac2250c6b18ec31ac2790c6b14f431acfb10c6b3f5c31ac6350f733e847e046978d2e2faa3dac5390ac11a5e2a686968f63073473f47af9f561ebe7e187af9f8a1ebe7d887af8c6a3e923d6ceed09e5197e208865e8f5325942ba47a781e61e9e21287a783b61e9e29c82c88f3b132c16c4799868a15823cbc6d10821184632486108ec328943b04795a0121e561bb90068f272fc43c9c8d70b1d1e46303828a83a316140e8c1d106951e3e600878f86961e3e66682da8f1b1d443c6c1710c411e2e7d0878b8a7a1e2e7e08fd68f1308e43c4c4d10a411e1e600878797a616121a2c34518011e160e381de8e5f1764397c72f048d1dfe01a877f982e00b23bbc5c50a451dce3bc877384760b023b5c10b05190b0e1618bec867f0cfc60044138476104e20982608ed308ec3b4c58f08251d9e3bc858e8ecb1de42c843078bea0c1a2ffc08b0bff02342ffc0890bff17fc35c476381161d8e04687638d7a1d42365cbd30d97285c21841ef83de2fda362c6cb079911f6071847d828e11f2325c64b0d8b1b1438847618d061d423afc08d07911d663ba890e8ea70ed43a9c65717ed131e33984c68cff19fc3a9c37f0ea7320c290474d8ab61d361a28c008e97284c3454749887a1c3a3a3c3370ea11cee045873a8e8b2f4c160474184760b0239dc3790e7704ac3a8473785b2088239acfb30e6b18d47d844c997de13265af84c88e670ee41ef43c387860c5a233c2d9032107660ec84668dcf1b9c456405780ae1cce02d85668e5f0de43454027804e39ba289c0271cd908c61188512895f1a4c25740a981522ffa15cc2b918051a7e34f8be68d1b1a345f6466d8cae19b2231c08508c515be3d2856e8afb0e7c2be472990e60642385c4170ae91c0656b8584856b3eec15acfbd056b0ad47d94335866a112a169c4790a3907e60fc82d38eea2fc20fcc1f905a7300c169cbf105a73004169cbc705a723842c841f997f207e639481f88333235c0cc41f98bea07e65f681f983f20b4e10382d3873e0b4e5fc82d398020b4e169870197ee1c0638587018e5e1c06380873397d61cce1d487338ade1cce0c4873382fe1cce0ef873380121cce5f5873385ce1cce32b85648e631afc398c4110cf11c063808731892e2ffa394cbf10e532fb4394cc010e532894394cad70e532f44394c71f0e532fac394c1810e532f9c394c71b0e531ca4398c29d0e6310c4398cbef0e6322f42c842d383f20b4e10382d38cce2ffa15cc2b905a50ea65f383a98d9a0ea632683a88e5f1364397c5210e5f11fc5ff419990da0662395c57103bd199e30586668e3f1c7c5f847298d9a1c9e33e875c8adf2b7c2b7c9130add1c867d287219f421c867df87219f761c867ee82b28e3f2164160471b8d9a1c6633e87508e1711a4385cbed0e1707e4385c2070e170e7c385c5210e171c04385c4790e172fac385cbe70e1732cc385c6cd07511c160c08be68aa3182c2a844a385ee128e2518bf88e0308e4380c17b0e03060c380c207072d04363ba810d8d7e1d4206cc10d01b3036410b46ff97e21bfe3c186fd97e21bf646b85908df7104c16446f797e21bde47085908de3022410e44c39802130e1a9858485a714ec16942b59f620ad631a84c285673f64159c2b505670acc31d46ed86ea3012375c40d18091ba635086e988ca1ba622686e988921ba61ff82ce88fb103c0a24135826a) (ReplayFast.packedGroup 6 0x144423c1b9108f0654423c023108f037c19448438a46210e632851a9003235c4004809897a0dfa3ddc3e50f77023409d431397f20c4e5128312870f08ec1af42b7856e0e1e2fc83868f6b3a0c13f47a79c9a08c20cec19d0f171e0c3dd462d8c5a300a3c2c3b905191a1e5fc868793421a1a378c5390de316e414846e5810a1b9607784b887570eac5ff467f86d2149220dc41b17dd167e63a828c885f300c217cc01085f0dfc217c67f085f146c217c521085f2fe4217c311085f1b2c217c3b9085f10bc2bf410f9806043e1bf810f8b3e043a1e0cbf10783212c1a742e5894e0b9629c82e598060b9647082e483630f040d844b985b210e213fc7a704fd009e01384b88ce31e9c25c4231846239aa25fc2311cd1094e3388e68845b08b4129420d841a1ed210ac2150dc9084e10986f084ff09fc3c244b9897e1e1213ec27d0f150a9625c878a85370a6c152465f8cbe2ffa12dc25b17cd115622a8bee816b17bc05a40cf819e2022289c51317e120064008bf09083093c5f64807900e3002409c853102512ae42984aa82bb05a40ae43ef87de2ffa362c9ed0d891b2e3658c0082bf1de40af47b3873e1eca2d6c23b10c90fd61bc83f486730d1419c40ef897a16b2033c0ef17dd0196032806688fb0af423e476591c61d92135c34504d51c066008701944a1c02289c8d704c10c765fb831d9f660c7618e8512907f10f4389440b881606e241dcee91077399441d48018eea16423ddc6230f771c243ddc9eb08791dc67e187718f5e3eca13dc27b0f75045e08b828e8da70ee440042e598060b9636882e5887a0b9617682e48a5f14bc37246238e1a188e65c871087130ee414842a7879e12a2012c389004b009415345418ee21506369870e896b399425a42518a82094612886238c463f6a410c7291043312414545f98bf220864108c0286b30d645f8483d85f60c9241dce7f0fa920e61ac8bf08bd7165c3de42b597de0ad678f82b58bd60ad614b82b4896b1ed425ace7f0969206640c8296906f17ec13c459b8006166a416cacd105b2b7c0f0430186020b62415cbf11057212c13043b385f20eca077c29d01df03bc415c1c9052916b60c485ac90433004410cbc717e1115616c845583be11562b88190815b3f8c056c0ad08a90a8e11682a2903f1afc5f643f397f20fce7f283f3866209e211ac3f3054907c611a81f0903b245440eca0f103b15d440ec1b5086111567e5827880d301a422a481b852e206e732881989de205e73f88178faa3ba21edc08507b520564708c029027021425541d383a60872408cbf1102323842c8480795ca1b2a2cdc22d100d0f5e1eb859a901f076441a480d810a1fd2405c8e3052920260a68809881e2026065880988ca112a3bfc77f0965201e25982a385461dfe3bf8280900b18c400143cf845a0a8a043cbf9010f021c1e7c3e5079d200e2e2856090030c4421843b387660e4a30ccbf10c331e0c30ccbcd0ded18363068bf0838f39dc0e3c1c71ce914a63058618856b12a415ac529056b09dc15ac7b5056b0a0415acfa7056b12cc15a47ff8b2a2fda3fec0e318091fee27787cc81070a3c041c08307bd1fe600485bc8fef003c0bc47f582fe1fd60e184388fdf14a43f7c7b50fdf3e9c112441b8a6e106e29c841b85b2106a295c7bb0a5709ec295c1cd09510e960ed83a5884a0e961d2844e87b302141ec445f8a56117e294845f8de2117e3da845f9f56117e7d3845f8a620ad67e2822484571384115c3650a4500465f38011870a00462a28011802208ae00b8c04844b08ac112cfc1044b0ad4112cfdd08bd007600e8be682e72fdc0b9c7af02e742b40b9c173044b08943f7cfa70fdf09e43f7c2b30fdd117e128845e8fe733142c747ef8b4607721ecc23907b11bee37b86fa887714dc21dc43b0ac118b631684728fdb313413147eb898a15423f3c5110fc714ac37847e186d60b8a2f5ce770bd717ac73a45a797ee169e7d885a78942169a3a2c9ef0e8b2664536460d8f061d1225ac4b50c1b14a4306c7bb0c191f6e12e8bfe8d4f09945ff42b397ee0ace7d882b38d4e0aca2d3cfbf0b4d1bae20786ea890b140c2bf43238646121611584858e6a12167e084848f0f30043c3ca170f0d1f6618483928d27182c349c36b0d2500665f5801980322f9a3eac4b50f751efe29587bf8a521efe37887be8af72fbc2bdc8d70af51f4627181f08f9f14dc2b046df9b261b7e36f8d94816b02d43e7c53703bd1f3614b87cb8a521ed22cfcc750af10066024801887cf125c1f3c59f07cd1f2627087c986ca146a00cc50d0033006401a47c785b21ca23e0c2d90f831f043e3c17f08711f0616c87c183be1f06258821a8f7f1ed413c47bd88f61ef625a87bd8f761ef677487bd89de1ef615487bd8a561ef637887bd84f21ef63da87bd8a521e5614b879585421e5678f879585021e560e6877f895209da2cac77f17cd14f6188853d95ca14f6290853d88f214f6042821686432d54190c1dd064310f419044ab847612ae42c84ab844212ae0c08bea86432d1c45642f785ee0c8215ac2f705690a9629e82a486470bdc191c795095508a619182298a7a08a2113c53d044d08b629e822c80170bdc005422b85ee08aa14cc53d0531082e191820b8a7a082a284c2f70a1109de1918276804300842cac3230b29130619184c18042)))) (q (q (q (ReplayFast.packedGroup 6 0xc0408ac5b1022b162c230410997de042614e810997fe042620f845a820f182c5ff40d997de036614e80d98276036621180d981b2041e1c9810785f2119a07bc85906bd036614280d98442036610d80d9820e1522028cbf700a32fac028c14f00a3051c028cbef00a30a74028c06700a30f7c028c19100a3042c028c43500a3072c028c1bd00a3085c028c36300a102665ff809981b202665f5809982aa02665e8809989a6026620b809997de026614e8099858a02665f38099810a02663058099813203de03480f788a604ea04ccbed01332f4404cc41701332fbc04cc29d0133134c04cc0d901332fac04cc1550133216404cc6bf0133156c04cc2c501332f9c04cc085013303dc04cc60b0133161c04cc873013302fc04cc1090133062c04cc099022b145c2df409997de026614e809987be026628b809882130364084cbeb02132fb4084cbd10213134c084c15502132164084c6bf021303dc084c60b0213161c084c87302131084084cbef02130a74084c3df0213142c04c40f791c61d6206cc35701b32fb406cc6bf01b3182c06cc11501b3161c06ccbed01b3055406ccbd101b3106406cc76501b31dcc06cc77901b3105c06cc18501b31afc06cc4d301b32fbc06cc29d01b321cc06cc10901b3317406cc81101b3224406cc71101b31c3c06cc5d701b3017c06cccb101b31ca406cc3df01b306e406ccbf701b3072c06cc1c301b3042c06cc53f01b303dc06cc0d907670ecc0ef410997de042614e8108822b182c08ac417022b2f4408ac4d3022b2fbc08ac29d022b04542aac45b00d104565f6811597de045635f81158b0e0456439811597a2045614e81158bae04562aa811587be045209ac08d026b2fe409ac085026b2f9c09ac08b026b2fb409ac6bf026b2fdc09ac1350aef19242bbc9150aef05742bb45d787720b6a2aac8e30829115e04684578442115e3ce82168213042422bc3df08430ee416d435797a20d5e132835797d60d5e42c8356883f212420fc1130e650e26424838987c20e22100c201083f2fb420fcb39083f0d1420fc48f083f158420fc0a9083f0eac20fc4a7083f212420fcc03083f2d54174441790a6105e5e8835687470eac34a43018ac20c062da8814837f129422241a590aa2fba034cbff00d32fdc034c86300d301a40d2c9f1034b06fc09acbf7026b2fb409ac6bf026b022c09ac08d026b021409acbf9026b2f9c09acad7026b266c09ac649026b245409ac457026b1c3409ac54f026b0b8409ac555026b069409aca1f026906fe1d381bf875e06fe5e881bf837e0c0609d83019002187a0dfc559037f2f440dfc849037f107c0dfc3b9037f1dd40dfc6fb082901a65fb806997da01a635f806980d206fe0df830197d60c06272830190b20c0632b830197ce0c0616e83018d46141a0dfc069037f125c5ff415b96be11c2094c43d025321943a4406997a201a6034812997d604a642c835680d32fdc034c5d700d3218c034cbed00d31afc034cbd100d32ffc034c85100d301a4094c08b02530234094c0850253115c094cbf902532f9c094c3a302531924094c9150253153c094c2e102530694094ca1f025304a40adc25d02b705740adc43d02b707740adc71102b70a240adc87102b7184c0adc76f02b71e040adc34502b715840adc4a702b722b40adc55302b723740adc8f302b7301c0adc41702b7056c0dfc421037d01a65fb806990a201a62eb806990c601a65e8806997fe01a64358069868a01a62b080698f7601a6180806980d21f665e887d982761f663ba87d986ae1f6640087d986261f6637b87d997de1f665f387d998061f6640987d98a721f6629b87d988461f663ec82d880d32f44034c84900d30f84034c3b900d31dd4034c41500d30d5c034c80100d30c4c034c6f700d3238c034cbe700d3300c034c18100d301a41ed47bb97a21eee11d835680d314e4034c41b00d31194034c0df00d301a4016430197da0c0635f83018eea0c063dd830187ca0c0637b83018dfa0c06601830197de0c0629c83018a6e0c062118301873a0c061c9830186020882435cbed10d71afc435cbd110d7161c435c77510d71054435c89110cf1c3c432ccb10e2121465e8885197fe21463ba8851882a21463a0885190a22196470886590ca219e1a288678f9e300a432cbed10cb1afc432cbd110cb2b5c432cbf910cb0234432c77510cb1d04432c39d05ad218e5e8886390c621965f5886590b20d5a431c26517fd0e761cf839d8a920e7623a839d8c360e72430c7a30e9913965f584e58f46139632684e48d8b287c362485d836a10ca36cc3790db3286c36c485b84760d5a42ac8b90b0d214616b839a909f21b42c345a184721682363c8d70b1d0f3650f83cd8d8e0f32426c7cf03bd10ee5ff843b8a3610ee21d81de86b32f1c1ac44e589ca2faa424c3e510932fe4424cbd110932b5c25244e595561392423c777089d1ebe5ff87af876a1ebe1b887af81ce15822d3cbf70b4f1ebc2d3c2510b4f3ec42d3cfa70b4f09e42d3cfbf0b4f17042d3cfdd0b4d202618885208d6b1b4435ac6b50e211f4629f83de8bd714bc2f5462d908e2faa15bc62d056d11ce23982b68a37146c3e8c8090a3111661198459837a1f420f8cbeb03e3126c0f8c5e303e312c40f8c1f303e306540f8c1f108b1211e0ca845880a31224028cc0500a3) (ReplayFast.packedGroup 6 0x2b4c034cac900d32f44034cbed00d317c4034cc0300d32384034c55b00d311d4034cb7708b9014620b805197a201465f6805197fe014603480518ef201463b98051829a014620c805182aa01465f580518d7e0146049805180a202661da809987320266214809997ee0266340809980c6026628680998ab2026647080998bba0266076810680a3024c028cbed00a301a4028c14d00a31afc028c15500a32fac028cbd100a31064028c77300a31de4028c09900a32ffc028c34500a3105c028c05101b32fdc06cc86701b30364084c39f02132384084cc030213041c084c4870f9d041e5f7810797ee041e3bc810797da041e35f810790ce041e3688107853a041e08a810797f2041e4cd8107826a041e1108107842e041e25e82d881b32fb406cc6bf01b3224423a405181260146034805182aa01465f5805197a2014620c8051829e01460a38051989a01463b280518ee6014604c805197fe01461a28051882e01465f78051893a01462b0805191c20146601805187de014602880d9873e03661b180d9853a036603d80d986e2036622780d98b8a036629280d9897a03660f884b880a3024c028c06900a32fb4028cbd100a31064028c09900a30d14028c15500a32fac028c8e100a3300c028c3ef00a31afc028c76500a32fbc028c29d00a311d4028c87300a30144054c183015305ec22a405180d201460a680518ef201465f680518d7e01465e88051883201460498051813201461a2805197fe01460aa805197d6014624e80519122014638880518e1e0146658805180be01463b28051882e0146439805180ce0146626805191c20146601805186c601462b08051829e01460a380518ee601462868051831a014602880a98b6a02a61b8844e8127182c5ff406997da01a604c806997fe01a60498069910201a6083806997d601a603480a9877602a61cc80a98ea602a6384877480d3024c034cbed00d3041c034cbeb00d31e8c034cbe700d31e6c034c85900d3105c034cbef00d30a74034c0a900d30264034cbff00d32cdc034cbd100d30364034cbf700d301a4084c6090213195c084caab021302fc084c0c7021315ac084cb3502130704084c24b02130784084cc0302130754084c3d70213129427640d9882e036604980d997da036608380d997d603663d180d997ce036604280d997de036614e80d98a0e03665f780d9813203661a280d997da036659b80d98126036605480d9820e03665f580d98212036620b80d98f4603665f380d9853a036643e80d9873e036659c80d98ac2036606c813b980604ee1f786e48213105c084cbed02131e8c084cbe702130214084c29d0213141c2474107882e041e5f78107853a041e054810797da041e04c81078126041e440810797fe041e59c8107820e04261dd8109876a04261cc8109874e04265fb810980d204263ba81098c2204263a4810997ce042600284f0820f2ffc083cc5d020f02a4083c10702132fdc084c6090213105c084cbef02130a74084c0690213042409dc23b0277026409dcbed0277024c09dc87d02770e7c09dcbff02772ce409dcb3702770d1409dc5610277123c09dc0d90277300c09dc3d7027714dc09dc539027713c409dcbe702770c4c08ac29d08ad041e08481078476041e05481078132041e5f681078126041e43e810797fe041e59c8107966e041e1a28107893a041e2b08107891e041e06c81079806041e5f78107853a041e22d810786e2041e424810787c2041e22381078772041e2e5810681b3129c06ccbd101b3238406cc56301b322b406cc6d101b310f406cc32101b3036408ac4a5089504265e8835e820f106c083c5c5020f12f429240f797a20d7a071cc5d0ac102a63058bfe81471044389409397a2024e04980a397d6028e42c80a3814602a647182608147024c051cbeb01472164051cbed01471afc051c09901472cdc051c4eb014711d4051c0a301530b74054cbf701532ffc054cbef015321cc054c29d015302a4071c84901c70f84071c3b901c72d4c3e840a988b62ffa051c60b17fd024e5e880938126028e471841481272fb4049c6bf012711d4049c1070127133c049cbef01272ffc049c41701270a74049cbd10127024c051cbf7014701a4051c0a301530eec054c39901531054054c7750153224438740a397de028e14e80a397da028e43980a3883e028e04c80a397fe028e43780a38d7e028e59c80a3966e028e1a280a397a2028e30480a38896028e13280a398ba028e08a80a38ac2028e05480a38322028e14880a38396028e06380a38146038e5f380e38c92038e0ae80e383ba038e06c80e39806038e29b80e38a92038e16c80e386aa038e40e8bf881b3129c06cc5cd01b323841e1409397da024e5f780938d7e024e23a809390e6024e0338093853a024e04c809397fe024e083809390de024e59b8093868a024e5e88093876a024e24e80938212024e09d80938712024e07b80938b5e024e22280938126036608a80d986e6036606c80e387be038e0c880e390b6038e14880e381c6062e0e5818b837a062e0f5818b8726062e17c862c81b3105c06ccbef01b30a7406cc38901b32ffc06cc3b501b30d1406cc49d01b3158406ccbd101b31eec06cc0d9031710540c5c537102904ee5ff813b876a04ee1a2813b8746080208ac561022b2f4408ac3b9022b)) (q (ReplayFast.packedGroup 6 0x52e425835e8277097409dc1b30277008c09dc7e102772fe409dc239027704ec0a5c5610297129c0a5c1470297300c0a5c359029723840a5c7df029722a40a5c43d0297283c0a5cb5502970c5c0a5c43102970ef44044147853a051e5f681478d7e051e29b81478cbe051e0a7814797ee051e32b86a282772fb409dc6bf027702643ba4109827604265fc81098046042608487ea8277200409dd0db027704ec0a3cbeb028f212c1af413b8276051e601814791c2105209dcbef02770a7409dcbeb02772fb409dd0cb02770d1409dc6bf0277054409dc14b027704ec0a3c351028f11d40a3c473028f21cc0a3c14702ab15840aac5cf02ab17340aac6f102ab0f842254151853a05465f68151868a054635f8151804605463bc81518ee6054620c815182a2055623a81559122055643381558e2205565fb81558c8e05563d78155901a2f9a0a8c29d02a32fb40a8c39f02a31e8c0a8c4e902a3087c0a8cbe702a312f40a8c80d0875052e790814b9dc2052e010814b97de052e0e6814b9d1e052e013814b9de2052e293814b9eae052e284814b8706052e72d814b97d6052e5f6814b9672052e1a2814b8d7e052e6d6814b8b86052e2a5814ba0d6052e011814b8276052e23a814b90e6052e0a3814b8cd2052e2b0814b891e052e7f1814b9df2052e235814b90e2052e237814b89f6052e129814b8006052e28f814b9d06052e14d814b8a5e052e152814b9c9a052e776814b9cca052e279814b9cfe052e288814b8faa052e3f1814b9dd2052e7d5814b89de052e298814b852e052e3e5814b82e6052e1b8814b8cbe052e1d6814b888e052e209814b81d6052e2da8404828f2fb40a3cbeb028f1afc0a3c399028f1d4c0a3c7090ee904ee14e813b97da04ee1a2813b873e04ee3d1813b97ce04ee042813b823e04ee2b0813b8a6e04ee1c3814e823f2fb408fc6bf023f0e6408fc753023f1c243ba40939672024e4368092823b0a4c08ec7d3108104565f681158d7e045642081158dea04563e986a4821308ec1af40f790ea18ca04cc39901331d4c3844091908a03da028c8111805008e5ff80238132008e132802397da008e5e880238122008e04c80238046014608480518e8201460c2805185ae014602881158b0a04565f681158d7e04565068115942a045614483d082132f44084c29d02131bf45f74099812202665e8809997d61c7a048c78300a10236437808d8f3e11d2033cbef00cf060c033c7c701c5008e02880238046019e5ff80678c32019e2f78c028047105c011cbd100470424011cbed00470144011c09900472fbc011c78300471d04011c6bf00472ffc011c34500471864011cc03004704ec011c02300cf019c046c3b507dd019e0468067853a019e5f68067873a0452011c41700470264011cbef00470a74011cbed00470144011c10900472ffc011c25d00471864011cc0300473174011c345004704ec011c3ab00472f44011c78300470b04011c85f00471644011c8e300472374011c8df00471c7c011c26500471d04011c6bf00472ce4011cb3700472fe4011cad700472684011ca1700470ed4011c147004701a4011c3ef0047129c011c14b00472794011c11d0047133c011c47500470774011c87300472244011c0a90047019c011c6230047017c011c1b90047008c048c085012310dc048c11f0629008e14e802397da008e10b80238442008e0768023837a008e06f80238862008e19280238652008e1dc80238122008e011815187c605461b987fc823b2fe408ec9a1023b2fb408ec6bf023b21f408ec11d02a3022c0a8c08502a3153c0a8cbe702a3189c0a8c62302a306740a8c6d70d0d04761cf811d97da047635f811d8f0604760a3811d8e820476076811d8862047608e815197ce05462198151836a05460eb8151887a05462a981518c96102a08ec11d02a318ac0a8c6290a9d047602e811d97da047635f811d871e0476278811d800a04763c5811d8aa604760a8811d823a05563d981558cba055619d87b6829701440a5cbf90297285c0a5c9a102972b5c0a5c78302972fb40a5c6bf02972ce40a5cbd102971c3c0a5c74902970b540a5ca6d02971b5c0a5c1a90297052c0aac6730855053e10b814f897a12e20a3cbf9028f27bc0a3c745028f1c240a3c749028f25340cd413b813204ee5f7813b853a04ee5f6813b80a204ee084813b97fe04ee3c1813b97a204ee132813b8e8204ee35f813b967204ee5fb813b934e04ee4f7813b8d0204ee3a4813b85ae04ee506813b94da04ee0d58430826b05fc09ac18903bd04265f5810990b20426028810997a20d3a083c7790df903de46c826081db0a7439b40e3873e11d206cc39f049d0266028809997a21bfa049c4a7012714ec049c8ad01271b6c174405180a2024e5e8880080d30d140714051882e01465e8805197da01465f78051853a0146028806995ae01a6564806995a601a65fc8069811a01a603480938ee6024e0aa809385ae024e30d809397d6024e1cf80938a92024e35f809388ea024e104809390de0782034c05100d30c44034cbef00d301a4049cbff01270e64049c29d01270eec049c3b501272fdc049c61101272f9c049c3db01ed01a6028806995ae01a65fc80698cd201a6028806997de01a614e806980d2024e1cf80938a2a0b5a034c05100d32ffc034c81f00d3) (ReplayFast.packedGroup 6 0x1440a8cbed02a31afc0a8c58702a305740a8c18b02a3008c0a8c7e102a32fe40a8c78f02a304240a8c15103532ecc20a415197da054601181519002054602881518d7e05462ad8151873e05465f781518b0e0546439815182ba05463f0815197f205463c78151877205460d481518472054614e815182a207065f381c18a7a07062c28a24835308e40d4cbef03530a740d4c5a103530bac0d4c311035312f40d4c4d903530fa40d4c2d90353053c0d4c76b08b5054623981519cba05461c181519d1e05465f6815180a20546011815182ba05463f0815197f205467f18151900205465f78151839a054635f81518b8605467908151a1b60546835815083370c440cdc6890b05064686582b682a33ec40a8cbf702a33b840a8c02102a3009c0a8cef102a3149c0a8c50902a3161c0a8cdad02a3152c0a8c25d02a33be40a8c46f02a30a240a8c4fb02a3000c0a8c51f02a30a6c0a8c151032314bc0c8c4bf032339940c8c59703233a0c0c8ce7f03230a940c8c7d503233bb40c8cee9032313cc0c8c4ef032314440c8c29703231f8c0c8c7cb032306440cdc9ed033705cc320419197ee06461e6819182e61902084cbed02131afc084c55b0213161c084c153021321cc084c39f02130b14084c7a5021304245f3418b97da062e011818b8fc2062e5fc818b8f1e062e1dc818b97de062e14e818b90e6062e1d3818b875e062e148818b91c610520aec80102bb2fb40aec6bf02bb01440aec55b02bb161c0aec15302bb21cc0aec39f02bb2fac0aec40102bb0b140aec7a502bb2f9c0aec11f02bb05740c5cbf903171e3c0c5cbef031702140c5c29d031704240c5cc0303172d4c0c5c1e1031708240c5c14f031708ec41c415d804605763f5815d8ee619a2084cbef02130a74084c085021310e4084c1cb02132034084c78f02130ee4084c10902bb031c0aec8e30829031e5f780c7818e0f7a084cb5302132ecc084c1e102130984084c209021308ec0a740c7816a031e29f80c78612031e1f080c78a5a031e063839280a30144084c023021304240aec7e102bb2fb40aecb3902bb0d140aec14b02bb15840aec15d0317300c0c5c8110ee905760a5815d8046057611c815d82ba062e5fb818b8b42062e32f818b8fda0baa0aecbed02bb1afc094cbf902532b94094c77502532894094c6830253177c094414b97da052e35f814b8732052e1da814b97ee052e5fc814b95ca052e3ba814b944a052e341814b8bbe1d22028c051029739740a5c023029704240a5c23902971f840a5cbed0297432c0a5cb3902970d140a5c80102972fbc0a5d0db029741ac0a5c14b02bb1de40aecc4d02bb20440aecc0302bb0e0c0aec13b02bb15840aec53702bb05740c5c5a10317098c175413b873204ee1da813b97ee04ee340813a829704240a5c051029739740a5cbed02972ce40a5c345029720040a5d0db0297052c0c5c18b0323300c0c8c8110ee9062e2b0818b8046062e11c818b8fc2062e5f7818b853a062e865818ba0d6062e1c1818b8a6e062e32f818b82ba062e2dc818b8b92062e2e6818b8b9e062e290818b8896062e25e818b87c2106a0aecf5702bb3c840aecee102bb2fbc0aec1cd02bb3a3c0aec02702bb3bc40aec25d02bb3be40aec4fb02bb147c0aec52f02bb00840aec52702bb14240aec5c302bb152c0aecdad02bb11bc0aec00302bb0a6c0aec4bf02bb3a0c0aec2a502bb3bb40aec4f302bb14440aec7e302bb3eac0aec53102bb3f8c0aecbf902bb2fb40aec6bf02bb008c0aec47302bb0d440aec15d031711d40c5c4cf031705440c5c4b502e505765fb815d9eae0576790815d97de05760e6815d9d1e0576013815d9de2057627d815d8a3e0576297815d80420576293815d8a1205762e1815d8a9605766d6815d88de0576001815d8536057625f815d9d060576152815d9dda0576279815d8a2205763f1815d9f560576298815d9fc605765fc815d8046057611c815d853a05765f6815d8d7e05761cf815d829e0576042815d97ce0576324815d8eea05762c8815d90ce057635a815d913e05760b9815d9c8a05563e581559c9a206a0a5c14b02ab300c0aac8110ee9052e1da814b9002052e5f7814b8212052e7ab814b9e42052e770814b839a052e747814b804e052e778814b84ba052e77c814b89f6052e28f814b8a5e052e010814b8a4e052e284814b80a2052e72e814b8b86052e2a5814b9b5a052e237814b8006052e14d814b897e052e741814b854a052e776814b89e6052e288814b8fc6052e7d5814b8a62052e011814b8fc2052e7f1814b97f2052e5f6814ba196052e59c814b8d7e052e86d814ba0d6052e1c1814b8296055623a8155899e05560a881559cca055673f81558faa0556774815589de055614b81558f9605560b9815586a20556239815590221dd20a8ce4d02a339140a8c88f0829052e1da814b97ee052e1cc814b8212052e028814b8046052e400814b97de052e1cf814b8eea04ee11c813b853a04ee10f813b80f604ee3e4813b97da04ee35f813b8ba204ee031813b8e1e04ee5f3813b837204ee36e813b87b204ee406813b88fa04ee25e813b8a3604ee1ba819480a32004028cbef00a304ec028c77900a30db4028c15100a104ee5f6813b8d7e04ee084813b892204ee400813b97de04ee59c813b966e04ee1a2813b8276))) (q (q (ReplayFast.packedGroup 6 0x1f5409dcee9027713bc09dc29702771f2c09dcfa7027709e409dcfc50277089409dc5fb027712cc09dc6af0545047e5f5811f82761dd206cc29d01b308e406ccc0301b3021406cc18101b3203406cc3d901b3051c06cc51b01b312f406cc53701b3043c06cc4270ac1024e5e380939806024e5f6809397d6024e5b780939702024e59c80938046024e3f0809397f2024e35f809381b2024e46b8093823e024e03480938a6e024e049818b82ce062e0c581b38eea06ce391872683172fb40c5cbeb031708e40c5cbe7031702140c5c63b028f0a740a7411f978e047e601811f8732047e5f6811f97d6047e46b811f90da047e59c811f8d7e047e011811f8eea047e09d811f89921d22084c65302131e04384408797da021e35f80879b5a021e747808780a2021e5e380879806021e1c18087a1b6021e86580878046021e15b80879dc2021e0108087a0d6021e08480878ab6021e2c38087858a021e1cf808797ce021e0428087828e021e5f780879e42021e2e18087853a021e0e68087823e021e2a580878872021e01380878396021e77880878a4e021e0a980878476021e11c808798ca021e72d80879eae021e284808788de021e23580878006021e12980878536021e74180879c9a021e15280879cca021e77680879cfe021e27e80878faa021e28f80879dd2021e297808789ea021e28880878fc6021e7d580878a62021e3ba80878b1e021e46e808791be021e44880879126021e43380878e22021e77c808797ee021e32280878ca2021e336808780c2021e1b88087810e062e124818b9fc6062e192818b85fa0bda0a9c2c502a72f9c0a9c08502a72fb40a9c6bf02a7156c0a9c39f02a70a740a9c43902a706f40a9c80d02a701ec0a9cc0302a71fac0a9c7c902a7054c0c5c14f0317146c0c5cbf903172b340c5c0b7031714dc0c5c37703170dc40c5c3750317043c0c5cbf70317103c0c5c3ff0317101c0c5cc05031713c40c5c267031728940c5c91703170f1c0f4414790da2fb2084cbed02131afc084cbc70213300c084c02302130d14084cb3702132ce4084cb7f02132e04084c109028f2fbc0a3c29d028f04740a3c561028f14dc0a3c491028f062c0a3c475028f051c0d9c23b036731940d9c7750367163c0d9c8910367219c0d9c71103672fdc0d9c64703670dc40d9cbe70367148c0d9c4790dc9051e2b081478a6e051e5f78147853a051e5f681478d7e051e3f5814797f2051e0a381b38ef206ce62681b382a206ce5fb81b38cae06ce35181b390ce06ce38481b3829e06ce21e81b3912a06ce0d981eb8aca07ae34b81eb929e07ae4a387a882a30bac0a8c2630ccd051e5f781478a6e051e5f681478cbe051e0a3815197ee05460d981518cae054634b8151801205420c5cbef03170a740c5cbed03171afc0c5c39f03171e8c0c5cbe7031702140c5c6e50317053c0c5c4b903172fdc0c5c23b031708e40c5cc6503170e040c5c65703170c140c5cbf90317245c0c5c7750317163c0c5c4db03171c440c5c709031715340c5c43d0317253c3d4411d97da047635f811d81321dd2084cbed02131afc084c3450213042408ec48f023b158408ec4a7023b04740c5c7930ee904265f681098d7e042604c877480a30144084c14d021319d4084cbf902132004084c18b02131e3c084c3b9021304240f5cae503d70cfc0f5c1eb03e709945f541eb97de07ae5f681eb8f4207ae41581eb909607ae2c481eb853a07ae47181eb8e9e07ae370872882130144084c10903d709945f540cf819e11f2084c10903d7300c0f5c1eb03e708ec1ac41eb80a207ae0a681eb8cea07ae5fc81eb900207ae0c581eb8f1e07ae08481eb980607ae5a981eb82a62fba0d4c29d03532fb40d4c79b03531e8c0d44109900204260288109829a042633a810997f204260c58109877604220c5cbed03171a9c0c5cbeb0317062c0f5c7a103d720ac0f5c84b03d707ac16041f1906a1a0a0f5cbed03d71afc0f5c70303af11d40eac88f0ad1062e1dd818b868a062e5f6818b8ac2062e247818b9672062e59b818b83162fba0e0c87d03831f4c457418b894e062e353818b97d6062e0a6818b8cea062e5fc818b8776062e5f6818b8d7e062e248818b8316070660181c19022070647081c18dea070645681c19152070643881c18f86070617381c1905a07065a981c1894a0cd20c5c023031705740c5c23b06bd057629b815d97da0576353815d97d605760a6815d8cea05765fc815d877605760a3815d8cbe05761cf815d97ee057632b815d8d2e05760048151826a0ea2028c05102a305740a8c02302a31f840a8cbf902a30abc0a8c80102a301440a8cbed02a31afc0a8c55b02a3161c0a8c15d02a3062c0a8c02302a31f840a8cbf902a31e3c0a8c3b902a308e40a8cbef02a30a740a8c87302a30e7c0a8c1510383300c0e0cb5503832d4c0e0c1c103ab2f9c0eac4e703ab08240eac14f03ab022c0eac13f03ab16840eac37103ab0c440eac1f303ab0fa40eac28d03ab042c222413f97ce04fe5fb813f922a04fe324813f85c204fe09f81d58822075638681d5879a10f20e0c29d03830f640e0c311038316145124153853a054e5f681538d7e054e2ad81538b0e054e0a981c1858a06a63d281a989d206a65f381a983c206a625e81a9810a06a610487c082a33d5c0a8c80102a3) (ReplayFast.packedGroup 6 0x1dbc060c0c1018d033e2af8014818f056c21e40c1824603060cb80c1826603060ee80c1850e030639680c18b5620b2049d06b0127300c049c2b701270e0c2d3405191ae01465ae82c6806715b4019c89f10cd00663bb8446802b2ffc00ac051002b005400cc019006700cc049c093018309945f5409397da024e35f840080672fb4019cbc70067300c019c3bb0067008c019c14d006719d4019cbf900672b94019c34500672cdc019cb8100671a9c019cbeb00671e84019c84b006707c4019cbed00672fac019c7a100671584019c823006700cc049cbf701270dc4049c0930183111c060c2050eed00ce0ec861c80332fb400cc01500331afc00cc05100330064019c587006700cc060cbef018321cc060c55b01830e7c060c40101832fac060c2c301832f9c060cbc70183300c060c023018320c4060c08501831f84060c23901830a74060cbf901830304063c1fb018f1b14063ca1f018f2fdc063c1e9018f0dc4063c5a1018f0174063c3b9018f146c063c1f7018f06e4063c28d018f01fc063c0f3018f03ac063c595018f044c1d240c1804603065f680c18d7e030600a80c180a2030600c80c1880203065f580c18fc2030611c80c1858603065f380c1810a03062ad80c1873e03065e380c1980603060a580c18182031e06380cf97ee033e1b880cf80ba033e28d80cf8372033e19280cf80fe033e05080cf8b2a033e05f80cf884a033e37480cf989a113a063cbed018f1afc094403397da00ce00a80338d7e00ce0288033803200ce436858680332f1c00ccc0300330d1400cc019006700cc063c561018f2fb4063cb39018f1afc063c023018f0304063c475018f21cc063c0cf018f031c07ac23901eb024c07acbf70251031e01180c7978e031e60180c7868a031e2b080c7819e031e5f680c79672031e5bf80c79702031e06080c797d6031a067c3e5019f0dac067c4c5108d031e5f780c79096031e14e80c797da031e35f80c797f2031e3ba80c78d06031e3ae80c78b1e031e37080c781ea202a060c56101832fb4060c6bf0183008c060c7a101832fac060c7e1018308e4060c09301832fdc09440938cbe024e626815080672fb4019cb39006501ee0c3807b89760c12019c0230067052c019c11d00671f845f5401997da006635f8019849e006641480198d8e1dd200ac019002b0054019c26517d500560288015803200560a68015877600565e38015980600561eb8015804600568658015a1b6005615b801581260056087801597de005614e801597da005635f80158ab600561cf801580f600562c3801590e6005606780158f4600560a9801597ce005611d801584860056119801598ca005604280158182005640680158456005610c8015980a00560e58015806600560238015806a00560068015803e005600a80c786ba031e3ba80c788ca031e0ed80c78ed2031e2c780c78896031e05080c78602031a087cbed021f21b4087c6bf0b0d024e5e380939806024e1dd809397da024e1a2809384be024e35380938ac2024e5f580938d7e024e25380938126043e5f7810f9e42043e1a2810f9eae043e5f6810f8776043e12f810f9df2043e770810f9d1e043e011810f8d4e043e72d810f97d6043e235810f84a6043e338810f9de2043e27d810f8a3e043e297810f8042043e156810f8a12043e0e6810f9d06043e152810f9dda043e279810f8a22043e3f1810f9f56043e298810f8b86043e2a5810f819e043e248810f8ac2043e253810f9672043e59b810f829a043e33a810f9fc6043e5fc810f8706043e835810f82ba043e11d810f8486043e119810f98ca043e115810f8eea043e2c7810f91ba043e46f810f821e047e13c811f8f96047e14b811f89de047e774811f8faa047e73f811f9cca047e726811f8536047e012811f8022047e3d1811f8c8e047e0ea8342821f2fac087cfcd021f3f2c087c5c1021f17ec087c5a3021f258c087c2e7021f1374087c569021f21f42a9409397da024e436809391ae024e1278093915a024e0e080938dea163a043c37d0e7d00660288019978e00660118019980600665f680198d7e0066043801997d600663f08019847200665fc8019812600662ad80198b0e00660c28019823e00665f78019853a006643980198eea006651280198032043e33e810f8eba043e07a810f821e0486090812b86e204ae08c812b8a3604ae0f4812b83861e12090cbf902432894090c67d02431d74090cbeb024308e4090cbf7024304fc090c9150243177c090c1b70335043e14e810f97f2043e315810f901a043e29e810f8a9e043e1bb851a80330a7400cc07b0033300c00ccbeb003308e400cc7c900332f9c00cc0850033203400cc3d90033051c00cc4390033146c00cc4bd003314dc00cc1bd00330dd400cc10f0033103c00cc3ff0033101c00ccc05003313c400c411f90da2fb2049c02301272fac049c7e1012708e4049cbc70127300c049c34501272dfc049c093023f2fbc08fc0d9023f2f9c08fc11f024301a4090c53702430484095c14702571524095c4b1035d0486090812b8256062e32f818b8d92062e1898bf68277009c09dcef1027713ec09dc51f027712fc09dce8302770a9409dceed027713cc09dc5110277085409dc0210277140409dc00b02771f8c09dcfab027714c409dc22d0277399409dce7f0277)) (q (ReplayFast.packedGroup 6 0x32407bcbf701ef03d407bcbff01ef005407bcbed01ef1afc07bc78301ef2f4c07bc5ef01ef164407bcc0301ef236c07bcbef01ef03cc2ad40f5802a03d601180f597fe03d624a80f58c7e03d65fc80f58f0e03d6188866681772ffc05dc60b017503ce14e80f397da03ce1cf80f3835203ce27480f38ebe03ce5a980f38622091205dcbff0177008c05dc0f3017703b405dcbeb0177125c05dc0bb01eb2fe407ac36b05c502ee07980bb81da02ee5f580bb819e02ee06c80bb97ee02ee5ff80bb804602ee24b80bb868a02ee3d780bb82f602ea076c01501db008c076cbed01db2ffc076c6bf01db1e0c076c0c901db2fdc076c49501db18fc076cbf901db285c076c0cf01db2cdc076c34501db0264076c7af01db0dc4076c56101db0464076c4a701db1b2c076c05101db2fbc076c80d01db2f9c076c2cb01db191c076ca6301db21743c540c993de19e205dcbff0177008c05dc49701770d1405dc01501771e0c05dcbd301770ed405dc7af01770dc405dc2eb0177164405dc6ff0177186405dc561017702ec064c0c901db238c076cbef01db300c076c5c501db03b407ac1c301eb16cc07ac11708a103665f680d997fe036601180d9892e036600a80d9942e036659c80d9868a03663c180d98d7e03665e980d993de03663a280d990ce03662e880d985aa03663a480d9835a03665f380d985da03660d580d981b211c2079cbff01e70354079c25d17d503565f680d58d7e035600a80d58f0603561a280d58122035638480d597fe035632b80d597ee035624a80d5876a123a067c015019f1e0c067cbd3019f0a74067c591019f235c5f7409197fe02460d8809193de021e330848e802b0054043c60b17fd005600a8087810e02465f58091892e2ffa043cbff010f021c048cbed01230f9c00a408797fe021e5f68087802a021e04380918916024623f80918122033e06380cf819e03565f380d581aa03ce35f855a819f11fc067c48b019f031c067c14d019f19d4067cbf9019f1254067cbf7019f125c067cbed019f11a4067c64d019f159c067c23b019f1afc067c5a5019d03ae04287c081ab0a7406ac49501ab2fdc06ac48b01ab11fc06ac49701ab2fb406ac08501ab203406ac7c101ab16f406ac23b01ab002431c40cf853a033e5f680cf8f820ea2063c29d018f2fb4063c39f018f1e8c063c319097102465f68091810e024604880c797de031e35f80c7818e033e4368586818f2fb4063cbef018f1afc063cb39018f2dbc063c25f018f235c063c24f018f031c067c58f019f1f4c067c1990c75031e5f680c788e21cfa048c08701232fbc048c6fd01232fbc048c25f0123144c048c8d70229021e0678087802a021e24a808797ee021e5f680878cae021e35f80878d46021e043809197f2024626280918122031e06a80c7818e2fba06ac49501ab2fdc06acbed01ab195c06ac6bf01ab1a8c06ac48b01ab11fc06ac29d01ab0b6406ac0d501d7086407540c797da031e35f80c7818e03ce4368586818f008c063c495018f2fdc063cbed018f1afc063c657018f2fe4063c669018f1a8c063c48b018f2cdc063c125018f031c079c52901d708ec16f4091804602465fc80918cd202463bc80918ee602462948091853a024637e8bee810f0054043c495010f2fdc043cbed010f195c043c6bf010f1a8c043c48b010f11fc043c497010f11a4043c091010f021c075cbef01d70a74075c4b901d70e7c075c2df01d711d4075c56501d723fc075c89510cd021e048808797da021e00a8087819e021e35f8087810e03ae4368586810f2fb4043c495010f2fdc043c657010f1afc043c6a3010f122c043c47f010f021c075c29d01d712e4075c39f1081021e5f680878916021e24a808797ee021e2b780878d7e021e04380eb9082031e5b780c797da031e32b80c78d7e031e35180c7873e031e2bd8438810f2fb4043c495010f2fdc043c6bf010f021c063c8670ee9024e3e58092810f2fb4043c6bf010f2104043c125010f2fb4043c87d010f2dbc043c495010f2fdc043c56f010f195c043c6bf010f021c063c709018f031c075c23b0d8d031e5f680c7892a031e5fb80c796de031e24580c78cae031e35f80c78d46031e5f680c790fa031e1cf80c7825a031e32180c7888a031e2c680c78a0a074a043c8f9010d024600a8091892a02465fb809197da024632b80918d7e024635180918916024623f809188d2024604880c78ab6031e2c380c78d8a031e3c780c7873e031e06380eb97de03ae14e84b8818f2fdc063c877018f2d7c063c411018f0774063c70d018f065c0f74091802a0246245809197da024624a809197ee024632b80918d7e0246351809188fe024604880c797de031e14e80c78972031e1cf80c785be031e11d80c78f820ea2048c0cf01230054048c49501232fdc048cbed0123195c048c6bf01231a8c048c48b012311fc048c091018f0a74063c2d9018f12e4063c483018f0e7c063c2df018f11d4063c23b018f231c063c8bb018f0354063c419018f0c440df4091802a02465f68091892a02465fb80918d7e024604880c790ce1dd2060c4ad018309dc060c46b054d02465f680918d7e024607b8091802a024624a809188d2024604880c18de61bf2048cbed01230244060cb3901832fdc060c65701831afc060c70901830424060c1ef0183) (ReplayFast.packedGroup 6 0x19e24b806788d2019e033806f913e1592033c48b00cf11fc033c0c700cf235c5f74063802a018e031806784761832031c06300cf2fb4033c6bf00cf1004033c06300cf2fb4033c6bf00cf156c033c01500cf2f4c033c78300cf2fb4033c59100cf1afc033c06700df0d2c037c1d100df06a40d24067802a019e3c1806797da019e35f8067800a019e50a806680c70054031c06300df08ec3064063802a018e5e980638782018e031806f868a01be00a806f8f0601be002806f97a601be2c8806f91ae01be5f7806f8c3201be601806f853a01be5f6806f8d7e01be623806f88ea01be2b0806f912201be29b806f8e2601be32b806f8c8e01be5fb806f97ce01be07780ea80cf2834033ca1700cf10f4033cbf900cf09543894063802a018e3c1806397a6018e2c8806397da018e3d1806397ce018e0428063873e018e00a80638046018e471806391ae018e5f78063853a018e07980638fea018e0a38063816e10ba002cbff000b0054002c00500c717bc031c61918050016011800580c600160028067802a019e5e9806797da019e033806f8ee601be35f810880c70054031c02300c72fb4031c6bf00c71e0c031c0c900c72fdc031c49500c70014031cbd300c7019c031c77300c718fc031cbf900c71e1c031c3110ccd001600a800580ce0016221800580f600160118005802a00161a2800597da0016002806397a6018e5f5806380ce018e0838063892e018e4f7806397ee018e0d880638c32018e601806387de018e3c180638b22018e2b080638eca018e3b980638d7e018e031806f88ea01be448806f8c4601be02f806f97da01be5f7806f90e601be5fb806f97d601be24b806f85d601be333806f80de01ce2d9882080c70054031c06300e72f4c039c78300e720a416040638046018e00a8063868a018e5f68063800a018e5e9806380f6018e5f5806380ce018e083806397de018e4f7806397ee018e0d880638c32018e601806387de018e24b80638ac2018e3b280638ee6018e35f8063853a018e039806388ea018e43980638152018e0a380638216018a039c02300e70054039c00500e70d14039c07b00e72fac039c61900e72f4c039c06700e71dcc039c49700e7041c039cbef00e727bc039cbf700e706c4039cc0300e70fbc039c29d00e71584039c76500e70e7c039c14700e7042c031c7af00c70bac031c5b30105001600a800580ce0016221800580f600165f58005892e00165f68005802a00165e980058d7e00163c1800580ce00163b980058e1e001636d800585aa00161a980058176001659c80058e920016002806380c601ce16080738b2201ce448807388ea01ce3d58073904e01ce412807397ce01ce03980cf8862033e5fc80cf8356033e0da80cf887e033e22080cf8e8a033e2c080cf864a033e17f8bf68177005405dcbd301772fb405dc06701771dcc05dcbeb0177033c05dc6bf01771e0c05dc70f01771b6c05dc2d501770d4c05dcb3901771d2405dc54101771c2405dc11b0177018c05dc02301770b0405dc5910177056405dc12f017716b405dc891017721a405dc4750177038c05dc33b01771d7c05dcbf90177036405dc31501772fdc05dc65d01770dc405dc6270177189405dc1190b0101ee00a807b97a601ee1e0807b802a01ee033807b888601ee00a807b97a601ee033807b8ee601ee06a80ec80cf0054033c06700f708ec306406797fe019e033807b802a01ee2f7807b8c32300a033cbff00cf03dc033cbeb00cf02ec033c01500cf2fb4033cbd300cf0f9c033c06700f70d0403dcbf900f701ec06fc1b101bf27bc06fc0bf01bf0b0c5f3407b97da01ee35f807b802a01ee3c1807b8e1e01ee5e9807b858201ee2c8807b85aa01ee36d807b912201ee261807b904e2232033c02300cf2fb4033c0bb00cf0f9c033c0f700cf0054033c06700f72fe403dc07b01bf27bc06fc63f17ed02fe5fb80bf80ba02fe17a85da80f72fb403dc01500f71afc03dc78300f72ce403dcbeb00f71c3c03dc06300f71d2403dc00500f7005403dc78300f72fb403dc6bf00f72f4c03dc59100f7224403dc07300f71eac23a4073804601ce5f6807387ce01ce1858073802a01ce30c8073980601ce268807389b201ce5e98073967201ce1a2807397d601ce5f3807382fa01ce03d8073837201ce0ef807380fe01ce1c88073817e01ce2788073859e01ce172806880cf2fb4033c01500cf2f4c033c78300cf03dc033c0bb00cf0f9c033c34500cf2fac033c80700cf0ee4033c10f00cf06c4033c9ef00cf2fdc033c2c100cf1644033c6ff00cf1864033c3a300cf238c033cc0300cf0fbc033406f861e01be5fb806f86e201be175806f864a01be06f806f83be01be039806f80de06e2033cbef00cf0d14033cbed00cf1afc033c0cf00cf20a4033c067022711d4089c87302271ca4089c291022707dc089c5d305b1043e05d810f97da043e00a810f97a6043e35f810f8f06043e387810f8582043e2c8810f9122043e414847481ef02ec07bc01501ef2f4c1e040bb81ee02ee05d810f802a043e5f6810f8d7e043e011810f97fe04265f58109892e04263c1810997a604263f5810997f2042650b81098f0e04263c7810986220426333810997ee04264f781098d8a04263a2810983561d2207bc0bb01ef005407bc78301ef2fb407bc6bf01ef))))) (q (q (q (ReplayFast.packedGroup 6 0x7ce17a81f3811207ce1ee81f38482076a0f8c31103e32b5c0f8c59917f1021627a80859dd202162358085810a1f520f7c4950cfd030611680c1907603020f5c1cb0005078660181e18b2607862bf81e18a6e1caa097c4c5025d038e0718bf082930ed437140f3829203ca0ecc1d903c32ffc0f0c1e103d702a40f5c77503d707440f5c35f03d730040f5cbd103d71d840f5c16517f1078635f8bec83b3182c5ff41d589f215fa0e9c4b303a7082c0e9c6311e4107460e881d39096074e3538bea82ab3ec40aac02102ab14040aac50902ab12fc0aac7b502ab3bc40aac4fb02ab147c0aac52f02ab165c0aace8302ab0a940aaceed02ab13cc0aac51102ab1f8c0aac0ed02ab09440aac1e102ab1abc0aac155035507460e881d383a6075605481d58eea07561b881d586d607565fb81d597f207565f681d5996207564f381d593da075634181d58d7e0756310871083a72fb40e9c77503a702a40e9c6bf03a71c3c0e9c1d103a71b6c0e9c6d103a7074c0eac36b17f1074e341874683a3212c0e8cbeb03a3214c0e8c1d103a72ffc0e9c49703a70b8c0e9c60b17fd07460e881d397f2074e5128c0083a302a40e8cbf903a31a0c0e8c10d17d9061e0c38dc6839f2fe40e7cad1101d064e23581939cb6064a0e5cdc7039717f46e241c586060716062802a83830e2c0e0c235038339340e0ce65038339fc0e0c47b038307340e0c3cf038320145f741bf8a2206fe15481bf9e3e06fe27781bf839a205a0dec253037b0e2c0dec235037b39340dece65037b3a140dec27f037b3bc40dec4fb037b09f40deceed037b13cc0dec2ab037b14bc0dec7d5037b3ba40dec4ef037b0aa40dec0ad0f7d06d65fc81b587ba06d61b381b585e20d1a0d9cc5f043906c63bc83f0835f19f43824173842605ca0d6c7790b1d06ae5fb81ab9f6206ae35b87208353113c0d4cc430891069e5f781a79e42069e0e6877e834b0dac183419b8966066e15087ee83330d6c34d419789b2065e2408842820b072c082c1c3020b10f4082cbeb020b1c44082c749020b219c082c05f020b0e64082cbf7020b0d9c082c489020b06e4082c333020b0c94082c105032f0bcc16c41238bee048a0c9c38b032708d40c9c4bf03273a0c0c9c2a503273bb40c9c4f3032714440c9c7e3032739340c9ce65032739fc0c9c7d503273ba40c9c4ef03270a5c0c9c7cb03273e9c0c9c02703273bc40c9c4fb0327147c0c9c52f032700840c9c527032714240c9cfab032714c40c9c0ed032709440c9c31d032708940c9c6910b35063e0b0874a83171d840c5ca250317183c21c41878c0e37120c2c3110839038e42c80e282fb2f4460041698e8605a6388816982d21c220bac0a902eb1dd40bac5e702eb19ec0bac6bd02eb191c0bac68502eb1d6c0bac71102d305b40b4c177034d03260648348815b0a5c056c795015b3c84056c805079d025e5128718812b025404bc097015b100c056c3d30159059624b87e082bb022c0aec6830971056e2cf829482a7022c0a9c73b02a71d440a9c605089d05465fc8151944a1d420a6ca23029b1b043a8414b8eea08fa0a3c379028f286c0a3ca25028f04ac5fc413f8c16148a097c36b0a4904b63fd83f28257182c2a3412982ae04a60a48c04824b19f42f24123898e1d52090c165024305a4090c6b30d15047e2588788823b064c08ec7c517d5046e51184de822f152c08bc235022f1e9c08bc7b5022f3bc408bce83022f393408bc003022f0f3c08bce67022f39fc08bc27d022f3bb408bc4fd022f147c08bc52f022f008408bc2ad022f142408bc7d5022f3ba408bc4f5022f144408bc7e3022f3eac08bc531022f03b408bc299022f09dc08bc4ad022f0a5c08bc7cb022f3e9c08bc225022f12cc08bc281022f08a408bcef9022f097472d4115980604566e281158c620456348811597de045620381158a720456136811584e20b22089c4c5053d043e2f7839682172454085c91704cd042642b81098caa04264ce81098cee155a083cc01020f2f4438040f786ca03de270851c81eb320407ac36101e7103c22540d9888e036620780d881db3eac3b840eb8eea1b1a071cbd10581037e5f680df8f4a133206ecbeb01bb216430b40d986c2036660280d9881a111a06ac08901ab2f9c06ac7750ec5033e1ef80cf98be0a2a064c0e5019319bc28e40c78a1217aa05dc1750177063c38740ab8c8e02ae0308be68153001460040918fe60b02042ce7f010b0f3c733407b91c6163a039c7cb0c6900165ff80058c16001200ac8931df1001600a800597d60016132800480a7014c055406f839e01be0e285bc80cf0ee4218406383121f02011c6ab0ad1005600a80238046018e11d860c8047008c031c01500c7018c033c9ef00cf2fdc07a40238046019e00a806780c6019e4f7806797ee019e24a8067800a019e38380678df2019e0d880678f06019e5f680678d7e019e5e98067868a019e06d80678122019e2b0806781ba019e16080678b22019e1e08067894e019e46b806791c6019e36c806780ce01be23a806f80de01ce231807386e20c92037c49500df2fbc037c29d00df2fb4037c06f00e7070c3d7406f843601be369872880cf21f4033c7d31155018e5f68063802a018e3c180638d7e018e0318067892a019e5fb80678cae019e389806787ce019e5e980678b22) (q (ReplayFast.packedGroup 6 0x4165fc810680bf216402fcbeb00bf2fb402fc6bf00bf161c02fc39b00bf074402fc23b00bf1dd402fcbd100bf001402fc46d00bf074c02fca1300bf288c02fc59100bf041402fc75b00bf022c02fc66b00bf0b6c02fcbff00bf22e402fc26500bd041645b810597de04165f5810597da041635f8105820a07b61328bfe83a72fb40e9c6bf03a721640e9cbeb03a70e6c0e9c23b03a71dd40e9cbd103a7135c0e9c66b0b0906e635f81b9840a06e63ba81b9821a06e63ab81b9811606e61a581b98b0a06e646181b986220a120c9c19317d506d673281b59cce06d672e81b588d60f3a0cdc0270337152c0cdc2350337000c0cdc22d033708c40cdce8303370a940cdcef30337089c0cdce67033739fc0cdc7d503373bbc0cdc4fd0337147c0cdc52f033713040cdc527033714240cdc4a9033709dc0cdceeb033713d40cdc51103371f8c0cdcfab033714c40cdc0ed033703040cdc19b030711ac1144169846e05a61e78169895205a613b81698502074a0a6c709029b1e5c38840e3892a2ffa054cbed01532fac054c00501531b34054c3430153025c054c88f01532fe403ecbeb00fb199c03ecbf700fb154403ec64d00fb11a42b2404d97da01363bc804d815201363b2804d980201362c8804d84c60136026807d873e01f61af807d8ee601f635f807d88ea01f603e80e381c60536512814d883a053604b814d878a0536086814d92f605365f3814d916e0536045814d835e05360fc814d97de05365f5814d80c60536104814d892220b2071c77901c71dcc071c76501c70134071cc0101c70e7c071c6bf01c72ffc071c47501c702a4071c59101c701b4071cbf901c70534071c0e317d505362c8814d82f605360c1814d8dee0536448814d98060536433814d8bde05361bf814d83de2fda071c77901c73004071c59101c701b4071cbff01c7038c0a6c39f029b1afc0a6c475029b199c0a6cbf7029b2244433407d873e01f6137807d967201f635f807d88ea01f6439807d97fe01f6054807d80da01f65bc807d877201f645c807d821a01f63ab807d819e01f65f7807d811601f60dd807d8c0e01f62fe807d8e9201f64f3807d97ee01f6333807d836a01f642c807d835e2faa036c39f00db081c036c4c500db07b4036cbf900db0614036c3b900db2fb4036c6bf00db0f14036c47500db22f4394404d81520136131804d8ef201362c8804d980201363b2804d8ee60136026806d80da01f6110807d879201f610b807d97f201f625e807d896201f60c2807d877201f603e814d878a053645e814d97de05360e1814d97fe053637b80b480fb1afc5f6406d84c601b62c8806d80da01f635f8bec80db02a4036c08b00db0534036c73b00db1d44036c75b00db2894036ca1300db05a4036cbf900db1314036c46d00db17a4036c8d700bf04145f7404d815201363bc804d980201363b2804d8ee601365f6804d8d7e013605d804d81160136107804d809a017e39d805f8ea2017e10f805f829a017e3ad805f944a017e509805f82d2017e5fc805f8bd2017e044805f86d6017e03e805f97d6017e5f3805f80be01b6324806d97ee01b624d806d837201b637b806d8e9201b6601806d873201b62fa806d889e01b6192806d8bc601b61b1806d80da0a461798291831a0dfa05dc5910177098c05dcbed01771afc05dd0db0177300405dc061017701dc05dc21d0177317c05dc8d717dd01de6008077862201de26280778c021612030c59100c302a4030c26300c32fb4030cb3900c33b84030c28d00c3235c030cbef00c3317c030c21d00c30c44030c4c500c312f4030c4b100c32fe4030c09700c32894030c3c500c3019c030cbe700c302a4030c26300c32fbc030c1cd00c33c84030c0bb00c34174030c6df00c3059c030d0cb00c32ffc030ce8f00c30d7c030cf5700c3377c030cdad00c30864030c74900c310f4030c6f700c30e64030c9e700c32794030c71100c3300c030c47300c302d4030cbf700c341ac030c5ef00c30d44030c01d00c31254030c06100ef0dc403bc32500ef0bec03bc11500ef181c03bc11700ef033c03bc6a900ef01dc148c8590a190a36054828d84c60a365f6828d97fe0a361af828d851a0a465f7829198be0a4610e8291898a0a4625e829189620a465fc8291878a0a460c282918bfa0a461dc829183760a46067829183ba0a46439829182660a4623a82918e220a4643382918fca0a465fb829197d60a4624a829184ba0a462d4829183420a4603b82918d5a02d2146c8d70b210a1e1e48287842e0a1e5fc8287878a0a1e0c2828782660fb2142c21d050b317c5f7420182360802137cbed04df1afc2ad426d8d7e210202ecbeb00bb0174136c49b0371099e4278bec84c707441af424f849e2fb210dc161043507ce00281f394360b420decc01037b0ee413740f5838206f206cc0f501b1053e1e981f280c7018c0a740b5816a300a0f8cad903e107160e28be684c3097c5ff409987760262046c08d17d9092e3638bf082131dec084424591c61d9a067c0cf17dd056e0ad8bee82d31cf40b4424185761162075c0eb17e108fe59c86c4812302445f8421f800a1ae210dc16703950866235821985de2faa105c4bf0417128c3d34205873e156a100c6ef04031bd43ab41f797f207de7f181f78b4606f20f5c38b03d70a6c0f541f397ce) (ReplayFast.packedGroup 6 0x2a206ec00501bb300406ec15101bb2ffc06ecb3701bb1afc06ec77501bb01b406ec09701bb2fe406ec17701bb002406ec4b701bb04bc06ecbeb01bb1e8c06ec0dd02db0b9c03e40dd80da03765f580dd8c8e03763d180dc825f0014097cc01025f1afc097c775025f01b4097c097025f2fe4097c159025f2ffc097c177025f2384097cc03025f125c097c4d1025d05663058bfe82a32ffc0a8c00502a330040a8c05f02a301dc0a8c6bf02a31dd40a8c06d02a3025c0a8cbf902a305dc0a8c29f02a30e545f5406d8eea01b60368590811f0014047c6bf011f1dd4047c1d9011f2fac047c7a1011f1d84047cbf9011f0744047cbff011f0f9c047c66d03ad01b65f3806d80da023e5fb808f9f62023a074c00501d3161c074c55b01d31354074c82f0175023e04780e991ae2fba05fc005017f022c05fc08902a102ee04581b2811f235c047c229011f0014047cbff011f07b4047ce8f011f0734047c027011f27b4047c9e7011f072c047c54b011f08d4047c8e3011f023c05dc0bb017f396c05fc4bf017f3a0c05fc2a5017f3bcc05fc4c1017f0d7c05fcbeb017f215c05fc159017f3d5c05fc9ef017f182c05fd06b017f432c05fc399017f436c05fcc01017f1afc05fc775017f3c8405fc527017f142405fc0bf01d3097c074c0db01d33be4074c60301d33b84074c8e101d3237c074c46b01d313ec074c10d01d31d5c074ceed01d3300c074c47301d33934074c51f01d3049c074c4f301d30e0c074c35101d33994074c52f01d31284074c51101d339fc074c59701d33ea4074c7e301d31f54074cfc301d33ba4074c25101d313bc074c7cd0e4102fe00280bf980202fe5ff80bf83da02fe30580bf996202fe1cc80bf82ee02fe35f80bf8eea02fe43380bf82da02fe02680bf811602fe30180bf8eae02fe32c80bf862202fe0d980bf912211d205dc005017707b405dc9ed0177279c05dccb1017705dc05dc6bf01771dd405dc1810177099405dc867017705b405dc08b017702ec143408f800a023e5ff808f9802023e0bb808f8d7e023e3ba808f8e3e023e5f5808f84ca023e433808f91ae023e448808f8236023e5f7808f88ea023e3ab808f83e21962036c06d011f235c5f7406d80da023e5f3808f9802023e02f808f868a023e5ff808f91c6023e1cc808f892a023e077808f811e02fe05f80e981d205c62f7817191c2300a074c6bf01d30e34074cc0101d3017c074c16f01d30d14074cbff01d3238c074c39901d305dc074c77501d31584074c1ed01d31c7c074c8e101d32fac074cc0301d30604074c26501d314dc074c28d097102fe60080bf80be02fe1a280bf81de02fe5ff80bf892a02fe47180bf82ee02fe35f80bf8eea02fe1b880bf8c1602fe2b080bf86be02fe38f80bf91c202fe5f580bf980602fe0c080bf84ca02fe29b80bf809a02fe16c80bf888a02fe39d80bf817612aa047c005011f3004047c05f011f0d14047c0ef011f2ffc047c495011f0e64047c177011f1afc047c775011f2794047c9e7011f0dc4047c60b011f0afc047c561011f03c4047c71f011f0b64047cbeb011f0604047c0bf011f0994047cbf9011f0134047c18b011f1114047c73b017501b6002806d97ce01b65ff806d91c601b61cc806d980201b60bb806d8d7e01b63ba806d892a01b6047806d93ca01b64f3806d8cce01b61b8806d8c1601b63f5806d85d601b603b806d897a01b603680e9857e03a65fc80e9868a03a60748171878a05c63b08171944a05c60c28171821a05c645e8171811605c65f7817191c205c625c8171980605c605d817181b6197a047cbe7011f2ffc047c495011f05dc047c6bf011f1dd4047c08f02e32fbc0b8c8db02e30a140b8cc0302e305bc0b8c5ef02e301dc332408f800a023e5f3808f8d7e023e3ba808f811e05c645f8171918205c614281718eae05c60b88246811f0014047c8e3011f0e64047cc01011f1afc047c775011f0a44047c077011f1314047c06d011f05bc047cbf9011f0f14047c761011f2894047c185011f17f4047c10d011f0ee4047c08b011f033c047c345011f2ffc047c495011f2f9c047cc01011f05dc047c6bf011f1dd4047c371011f182c047c561011f039c047c7f5011f023c14ac28d052b035c2ca429197fe0a460bb866683670e7c0d9c1b30af90a16002872e85030e64140c6bf05030ce4140c3ef0a9105de11d835e82db00140b6c71102db05dc0b6c62102db05b43a842778e521622131cbd1180108a60028dde840f19c4103c4c1040f3bc4103c4fb040f1404103c51f040f1424103c52f040f0a94103c597040f3bb4103c4f3040f1f9c10340a7814e2faa032cbe700cb04d40324005800a3002110c47717d9085e35f821790da161a002c00517e1083e35f874c84133c8417b420797f2081e7f182078b46081e13c82078f96081e14b820789de081e77482078faa081e0e68e7e83df1ec413e40078996001e179800788ea001e1cf8006828f0eec0a341ed84c62fc20e9c2a503a709f40e9ce8f03a70ac473f405f80be074e5e8835e8373196c5f641078be20362082c1b3042d017e42c805f97d6017e02f810584ca2ffa02fcbff00bf2fb402fc6bf00bf161c02fc1d100bf08ec02fc77500bf2f4402fc00500bf105402fc89100bf1c3c02fc39900bf017c082c1b9020b01340a3405f80be))) (q (q (ReplayFast.packedGroup 6 0x300c13dc39504f72f9c13dc2f504f7022413dcbff04f71aec13dc49504f7053c13dc47904f7161c13dc03104f7007c13dc32f04f70cac13dc89104f70efc4334111809a04463bc811084eb013413acbd1180105f65e88c00829f1b0c0a7c6cd029f2f9c0a7c4790be50446072811198020446262811186e204462fc8111978e04465e9811197a204465ff8111980604460a481118d42044635d8111874204461da811183ee04461a28111872a04465f381118096044623c814e81cb0394088c04d02233004088cbd30223116c5ff40e581ca04463058bfe81cb1de4072c4c501cb0dc4072c28101cb2f9c072c2f501cb0224072c34d01cb05f4072c77301cb1c7c072c0e50223198c088c6650223044413ac48d04eb09ec0ef417d97ce05f6262817d86e205f6044817d85ea05f61a6817d84ea05f65ff817d97ce05f6044817d809605f617a817d898a05f61b8817d892a05f6197817d863e05f600f817d806205f609a817d822205f60be86ba850309d4140c77905031314140c37105030e54140c34505030a04143cbff050f098c143c3b1050f1aec143c667050f113c142c23b050b07dc142c09118050a063bc8281898a0a063b982818e3e0a061d08bfe84f704d434f4275876a2ffa063c185018d096644c8ef880c311ec03041c1876e070212ac2931e41091e04582478cf6091e341824797ce091e5fc824786d60f5211ac87308e908b6208883e81331afc04c42298d9e181a087c5bd021d00163ba80058d7e00160028229823608a63918730844f0764113c25917d5087e5f7821f8476087e46b821f8b1e08065f6820197de080623882018e72099a0fbc4ff100507ce242844683e31df40f8cbd30369075e3e5872083830dc400c41b584760b020d9c36b095d06761dc8c0082d308a40b4419b8452066a0c1c2290305064e1148192831f08a40da40c184520302042c2290109048611481f6800b00140904125800a049204bc005012d054e0028152822f08a408b4123800a048a07ac22901e902b611480ac831708a40e0413b845204ea0c2c229079d0606114822c82ef08a411a4171800a1d820b6c0050f190436002810c82bf001438d4159800a1a2a0a8c0050bb105361148226828f00141e54131800a0f12097c0050261046e0028756823300140af40f1800a0fd2071c0050ea90376002875081b710f438840ab8cae0532054c00501533004054c167031d023e002808f9802023e08d808f8db61a2a036c34503d1019e002864e80c31f54030c27b00c33a3c030c2b10951017e03c805f80de0872026c04d17d9016e5f6804d800a01363ba804d8d7e01360bb804d98020136026805b80da016e02f805b9672016e047805b80b601865f580618d4e0186387806191ae01863a4806182360186448806197de0186086806180ce1d5a02dc06100b71dd402dc6bf00b7013402dc05b01531c4c054c0050153023c054cc010153017c054cbff01532ce4054c06d015305dc054c6bf0153036c054c1470153235c054c43d01532244054c20101530434054cbef00cf06ec033c47500cf10c4033c3110175016e002805b8eea016e38f805b86be016e600805b80be016e5ff805b8c16016e35f805b8132016e030805b9672016e1a2805b80da016e471805b82ee016e323805b80b6019e32b806784aa019e3f2806797ce019e5fb806797f2019e1b88067892a019e1e28067944a019e2b08067864a019e08c806788ea019e46b806781ce019e17d806780ce02a643980a997de02a60e1879080c3023c030cc0100c3017c030cbff00c30d14030c06d00c3238c030c04d00c3436c030c17700c31afc030c77500c31c24030c68500c3195c030c09900c3182c030cbe700c32fdc030c0bf00c302ac030c37100c31254030c66d00c31584030c32700c3235c030c0f100c32fbc030c06300c307e4030408f9802023e5ff808f80da023e35f808f8eea023e0ec808f811e02a604c8bea80bf001402fc06d00bf05dc02fc6bf00bf1dd402fc07700bf017c054c10d01531d5c054c58501530d2c054c833015322f4054cbef015302ec2ad405f80be02a63058bfe80bf300402fca2500bf2fe402fc05f01530dac054c07701530134054c17701531afc054c77501531464054c0e301532ffc054cbf70153125c054cbeb0153195c054c11b0e2501b63ba8590809b1dd4026c591009b0014026c0a9009b0374026c159009b3004026c151009b2ffc026c345009b1afc026c775009b01b4026c097009b2fe4026c399009b05dc026c8e1009b235c026cc03009b2fbc026c12f009b2fdc026c16d009b1584026c1ed009b1c7c026cbeb009b0a04026c265009b01340b8c00502e305440b8c16f02e31afc0b8c77502e330040b8c06d02e3025c0b8cbf902e305dc0b8c9e502e3087c0b8c1f302e317fc0b8c10502e30c440b8c6d502e306ec0b8c37b02e318940ce416d88d205b624e816d892609d2097c005025f3004097c151025f2384097cc03025f02a4097c159025f2ffc097c6bf025f1dd4097c06d025f025c097cbf9025f0e64097c177025f27bc097c4e5025f01a4026cbff009b1314026c36b009b1a9c026c497009b1494026c04d025f171418640a9800a02a660080a997fe02a635f80a98eea02a603680a9812e02a65fc80a982ee02a626280a9853e02a65f580a98f46) (ReplayFast.packedGroup 6 0x12634c8712807300c401ccbeb007308e401ccbff0073044c01ccbf90073038401ccc010073289401ccbeb007300c401cc04d00732f1c01ccc03007317e401ccbff0073125c01cc11f007308e401ccbed0073001c01ccbf70073010c01cc03f007300e4024c03700931dd4024c1d900931afc024c23f00930494024c10d0093219c024cbe70093022c024c1af00930124077c50d01df0654077c4bd01df023c071c10517dd03861328bea81a30134068cbd31801020e1c5808382ee020e72680839cca020e742808384fe020e0c5808384fa020e77980839dda020e27e80838faa020e774808389ea020e15580838a5e020e7d480839f86020e12880838096020e27780838fc6020e05681d6809f3914027ce43009f11ac027c19f17d5012e1c5804b82ee012e726804b8316012e732804b9d0a012e0df804b84fa1eb2018c04d00632f446004007800e00c66018031809a00be5e38c00800f2ffc003c5ef000f3004003c007005f2f440264007800e00be5fc802f97da00be3ba802f980200be512802f82be00be5f3802f97fe00be24a802f806200be1d5802f81de00be027802f876a00be1b8802f891e00be2b0802f908600be77c802f894e00be1bf802f88f200be017804b91ae012e149804b8b1e012e08e804b8476012e02e804b8fa609b2017c007005f2fe4017cbed005f1dd4017cf57005f2ffc017cee1005f010c017c03f005f0104017c037005f2894017c15f005f0044017c283005f05dc017c20b005f1254017c371005f210c017c37f005f071c017c7b5005f3bc4017c021005f13ec017c2ad005f1424017ce83005f1344017c219005f3934017d0db005f432c017c5c9005f0adc017cbe7005f003c017c479005f171c017c5b3005f1714017c3b5005f0e0c017c04b005f00e4017c31b005f3c84017c51f005f14bc017cfa9005f14c4017c0d1005f41ac017c149005f113c017c0e1005f0094017c185005f063c017ce7f005f038c017ce8f005f05c4017c6c3005f00bc041c03501070bec041c2110105038e79080e39eae038e7f180e38086038e01f80e38072038e01b80e3854a038e77680e389e6038e28880e38fc6038e07680e39f4a038e12880e38faa038e77480e389de038e14b80e38f96038e19180e384f2038e04a80e3834e038e7e580e384d2038e72d80e3859a038e13280e382c60462070cbe701c33714070c69101c30fac07140d197a60132027cbff009f0ed41f7403197fe00c624a803181a200c6018804f809e03861b8819680632ffc018c55d00632fb4018c7750063001c018cbf900633004018ca250063057c018cbe70063012c018c18900630384018c115006302fc018c0310223007c088411581c204565f681158eea0456003811597f204566008115944a04560af811597ce04560c4811597fe04562ae8115809604563618115805e045600f811186e20cba068cbff01a30d14068c00701a32fe4068cbed01a31dd4068c6bf01a33004068ca2501a304c4068c58701a322dc068c8c301a3163c068c1e901a308ec068c3110ccd013e5ff804f868a013e5f6804f8eea013e003804f97f2013e600804f944a013e0af804f97ce013e24a804f97de013e16c804f809e034635f80d1841e03462c380d1873e034643980d186e2034642180d186fe03460d187f6809f2fb4027c6bf009f2fbc027c2d9009f0734027cf21009f0d14027c007009f2fe4027cbed009f1dd4027cc01009f2894027c15f009f2f9c027c131009f02fc027c171009f0374027c74d009f161c027c39f009f21cc027c4b9009f0344027c1b5009f013c2c840d18eea034600380d197f203460b880d19d1e03465f680d1944a03460af80d197ce034605f80d19df203467ab80d18086034601f80d18082034601b80d18022034614180d182ee03465ff80d1892a034677080d1a1b6034686580d19fc6034601c80d1978e03465e980d1856e034683580d1870603461b880d1908603461bf80d1801e034634f80d182f2034617d80d1831a034608a80d197d6034672d80d1804a034606f813a819b034406640e385f600ba041cbef01070dfc041c15d0107020c071c0e3022308a406e40e58706300a03bc38300ef16dc601404f80ee013e3c7804f8ab6013e45e804f81762fba003cbed000f0a04003c239000f2fac003c23b000f0444003c58f000f001c027c04f01cb012c072cbe701cb0d0c072c8910c95001e13a8007898a001e02680078bf2001e14080078472001e5f5800797fe001e35d80078476001e08880078122001e601800784f6001e1a28007829e001e07280078686001e23a8007800e0a1e5f38287873e0a1e1bf828785ea0a1e044869e81cb09d4072c4c501cb0134072c5f901cb0a04072c23901cb2fac072cbff01cb1aec072c23b01cb0444072c09101cb300c072c14f01cb09ec072c58f01cb21cc072c8d701cb09d4072c28101cb08e4072cbeb01cb0134072c5f901cb08ec072c11101cb0244072cc0301cb0d14072cbff01cb1254072c3ab01cb1314072c6bb01cb1da4072cbef01cb3004072cb8101cb0ed4072c0e5050f046c143c561050f0f74143c0ff050f16cc067428184ea0a062628281809a0a062fc828187422ffa13dc04d04f709d413dc36904f7131413dc5f904f708ec13dc23904f72fac13dc11104f7163c13dc09104f7)) (q (ReplayFast.packedGroup 6 0x2f1c006cc03001b0e0c006cbff001b3b84006c021001b17e4006c175001b0e54006c343001b025c006ce8f001b2e04006c137001b2fe4006cfe5001b19c4006c005001b046c006c731001b0594006cef1001b2fbc006cf21001b06dc006ce5b001b0734006c527001b3f34006ce83001b0304006c2a5001b0a5c006ceed001b13f4006c085001b147c006c511001b002c006c215001b084c006c597001b18d4006c7cb1ead00260268009980200265e38009980600265ff800980720026068800997da00262fc800980620026003800997ee00261dd8009801e002611d800984720026632800980120036366800d8f4600361ca800d86860036053800d90c200362b6800d97020036234800d8ac20036011800d911e00361b5800d835a0062004c00f001308e4004c23b00130134004cc0100132ffc004c3bb00132f1c004cc03001300e4004cbed001317e4004c00700132fdc004cbe700130034004cbf9001315bc004c08300130e7c004c17f00131874004c009011b16f4046c135011b14dc046c20f0ac1020e041808d84c23be2041c00f010708e4041ce5b0107010c041c03f01070104041c03701070044041c283010705dc041c4bf01070034041c04f01073934041ce650107020c046ce85011b001c046cbf7011b0134046cbed011b00e4046c23b011b00c4046c239011b3004046cbf9011b15bc046ca25011b007c046ce8f011b3d5c046cbc7011b300c046c383011b432c046d0db011b0adc046c0d1011b41ac046cee1011b3ec4046c775011b1afc046c657011b085c046c68d011b0a24046c58f011b2fbc046cf21011b2244046c2070145020e00380838062020e00780839eae020e02680839dc2020e11c80839cb6020e0218083807e020e0208083806e020e00880838506020e0bb808397ee020e5f680838072020e11d8083801a020e600808397f2020e2b78083944a020e00f80839d1e020e06b80838212020e5f38083a1b6020e8658083978e020e239808386a2020e60180838706020e0688083a0d6020e0f1808396fe020e3ba80838d7e020e086808381d6020e2c78083817e020e248808397de020e790808391be020e46e80838216020e0e68083898e020e0aa8083932a1c2a023ce5b008f03d4023c083008f17ec023c6b7008f185431c401f97f2007e31e801f8f42007e34181ce801b003c006c239001b08ec006cc01001b007c006cbe7001b0224006c04d001b2f1c006cc03001b2ffc006c3bb001b00c4006c36b001b0344006c5f9001b1024006cbed001b001c006cbf7001b2cdc006c08d001b0034023c39f008f05fc023c479008f1874023c7f9108500365f3800d808e00360e2800d87220036066800c811b0eec046c499011b034c186401f97ce007e044801f809a007e600801f978e007e601801f97fe007e1dd801f86d6007e068801f8bf2007e204801f808e007e046801f838a007e066801f801a007e01a801f8932007e069830c801b003400fc01f011f0d740ed408d873e1ee2007c04d001f3004007cbc7001f300c007cbff001f00e4007c0d1001f17e4007c031001f0234007c379001f2894007cb81001f2fe4007c395001f1314007c36b001f1a4c007cbe7001f1474007c1a9001f011c007c479001f0324007c499001f003c1c8408d98020236353808d9cb60236026808d978e0236601808d87060236865808da1b60236018808d856e02365ff808d80720236068808da0d60236770808d804202365f6808d800e02367d8808d97ee0236047808d8d9a0236326808d8f4602361ca808d8686023606f808d9672023612f808d9df20236027808d8d1e0236438808d811a031e12980c797de031e79080c78d2e031e0e680c78a02031e00480c79d06031e3da80c79eae031e77880c789f6031e28f80c78046031e26280c78fd6031e34980c780fa031e08780c7912a031e3ba80c787ce031e06a80c782be031e08d80c78e26031e74780c7820a031e7f280c793ce031e20880c7854a031e0bf80c780e2031e0e580c7836e031e77680c784e6031e2a580c7804a031e7e680c789e6031e0bb80c78302031e0c780c680470e54011cb7f00472fb4011c6cd0047037c011c7a300471934011cbf900470424011c097004719f4011c91500471db4011c8ff0047008c2c0408f809a023e600808f97fe023e1dd808f978e023e601808f8062023e068808f8bf2023e5f3808f808e023e04780e1898a03861b580e18d26038628e80e186fe038623c80e1801e03861c880e189320386069830c811f010c047c03f011f0104047c037011f0044047c04d011f3004047c039011f001c047c6a7011f396c047c283011f05dc047cbc7011f300c047c383011f00c4047c0d1011f41ac047c261011f3be4047c04f011f3934047ce65011f3b84047c4bf011f3a14047c27f011f3bc4047c021011f13ec047c2ad011f2fb4047cc01011f2fdc047cbf9011f15bc047cfe3011f436c047d0cb011f2f1c047c473011f0d44047c2b7011f300c047cfb1011f1dd4047c6bf011f195c047c23f011f04c4047c491011f05c4047ce8f011f0a94047ceed011f13cc047c2ab011f06fc047c00b011f0854047c597011f0124047cbef011f3c84047c1cd011f39fc047c7d5011f3ba4047c4ef011f0a5c047c213011f3d5c047c155011f1f2c41b4049811e) (ReplayFast.packedGroup 6 0x10e5f6804383e2010e11d80438d86010e021804790c2011e023806180c2020e2348083892a020e0538bf680c32f44030c60300c32f1c030cc0300c31584030c03300c30704030c02317ed011e5f8804797da011e3618047807e011e021804790c2011e3d180478072011e11d8047808e018616f848e80871b0c021cbf1008700e4021c23b00872f9c021c04300c31dd4030c58f00c3011c027c893009f228c027c68d009f219c027c345010d011e5f880478072011e5f6804783e2011e020804797a2011e30180478d86011e3ba80478236011e11d80478b1e011e08680479b5a011e11c80479cb6011e5e38047a1b6011e8658047856e011e239804786a2011e63280479806011e1c18047807e011e83580479dc2011e01080479eae011e77c804791ae011e235804788de011e5f780479e42011e12980478316011e0e680478a02011e3da80479d06011e13e80478a12011e77880479dda011e27d804789e6011e28f80478a22011e29780478fc6011e07680479f56011e2988047809e011e59c8047808e01863038061830e01860018061830a018629580619dd201862778061852e01863e580619f4e01861128061834e018674780618c6e01860ff806184420186439815a808f396c023c46b008f094c023c383008f41ac023cee1008f2fb4023cf57008f027c023c247008f04ac023c45b008f3a3c023cbf9008f3f8c023cbf7008f3ec4023404f97e2013e46b804f97de013e0e6804f9e42013e237804f9df2013e3ba804f9b5a013e361804fa0d6013e770804f9eae013e346804f84ae013e448804f9d1e013e433804f97ee013e0c9804f813e116a021cbf100870104021cbc70087300c021c039008707c4021c031008702f4021c0c500870ff4021c49900870664021c5390087140c021c50f00871584021c593008715e4021c34500870674021cc75043d01060268bf0807f08e45f5403980722fb2018cbf1006300c401fcbff007f2fb401cc239007300dc5f54031806200e60578039816600e65f88039836200e611d8039812200e62c78039980600e62b9803991ae2fba018cc0100632fc4018c23b006300c401cc3ff0073300c01ccbc7107100c65f8803197da00c611c803197d600c6018803997fe00de3ba8098806300fc018cbf100633004018c03900632f44018cbc70063436c018d0cb00630adc018cbff0063300c018c36f0063152c018c177006308e4018ce5b006312fc018cbeb00633b84018c021006300dc018d06b00633d5c018c23b00631de4018c2450063163c018c2c9006315fc018c8d7006314ec018c50300632fbc018cf2100633be4018c44f00630734018c501006311ac018c0b100631ed4018ce8300631424018ce4d00633bc4018ce65006313ec018c1ef006339fc018c51f00633bb4018c52f006313cc018c51100631f8c018cfab006314c4018c09500631f2c018c297006313bc018cee900631f54018ce8f006318dc018403f97e200fe600803f807200fe5e3803f806e00fe0f9803f8eea1da201cc04d17e100de600803783e22fc2019c36b0067131400c403183fe0a3a007c7dd001f1f5c007cbf1001f1dd4007c58f001f2fb4007c88f001f1afc23a400d812e2fe2005cfb100173b84005c02100173c7c005c50100171424005cbef001718c4005c54b001705dc005c7a7001719c4005cef1001713ec005c51f001714bc005c59700173934005c0250017063c005ce850017074c005ceed001713cc005c51100171f8c005c0ed00170944005cfab00170614005cbed00170184005cee9001713bc005c29700171f2c005c1ab00170ad4005c7a504d900263538e5a800f00e4003c0d1000f41ac003c04d000f3b84003cbed000f00c4003c00700133ec4004cbf70013010c004c03f001300dc004c04100133004004d0db00132f1c004d0cb0013300c004c47300130adc004c38300130d44004c009001736b4005c77500171afc005c6570017219c005c70900171b74005c9e7001727b4005cd93001707ac005c1cb0017000c005c00d00170044005c00500172fbc005cf2100170734005c00f0017396c005c00b006708ec019c58f00673d5c019c19b00673a3c019c7a10065003e003800f97ee003e3ba800f97da003e35f800f90ce003e36e800f9b26003e6d6800f97fe003e770800f83b2003e7ab800f9d1e003e027811680173c84005cbef00172fdc005cdad00171dd4005cbed00171afc005c65700171c24005c9ed0017279c005c1cb0017219c005cbc70017300c005c38300172ffc005cee10017002c007cb7f001f2e04007c11b001f04cc007c731001f003c041c3e701071fac2f0400f97de003e0e6800f9e42003e747800f83363d5a005cfb100173b84005cbf7001727b4005c9e7001707ac005c1cb0017000c005c181001708c4005c14d0017399c005ce85001709fc005cef100170084005c47b001709f4005ceed001713f4005c2ad0017147c005c00b001f14ac007cee9001f13d4007c511001f0854007c597001f0734007cbed001f1afc007c22f001f161c007c0e9001f3a3c007c137001f1314007c183001f0304007cbf9001f3f8c007c2a1001f08340b9400597da001635f80058eea00166008005800a003e054800f9702003e0dc8730801b0604006c231001b1dd4006cbed001b1afc006c867001b)))) (q (q (q (ReplayFast.packedGroup 6 0x614011c0c100470a5c011c7cb00473e9c011c2250047069c011cef900471754011c261004736b40cd401f81da007e128801f8a96007e0bb801f9cb6007e5f8801f97da007e770801f800e007e7ab801f88d2007e24a801f97ee007e7d8801f814e007e008801f804a007e060801f852e007e3e5801f87e6007e390801f8212128200dc8d700372fbc00dcbed0037090c00dc007003708cc00dc6eb0037072400dcc65003700e400dc1ff00371e8400dc01b003f0f9c09f401b97da006e0fb801b8b76006e1a2827680332fc400cc3e717d9004e6e380139b8a004e318801382022fba005cbf1001708ec005cbed0017002c009c7750027163c009c6bf00270104009c23900273194009c03f002700e4009c1f10027004c00cc01900372fdc00dc8670037195c00dc8910037136c00dc68d003711a43cc401984760066075801997de00665f88019807200665f6801983e20066020801997a2006630180198d7e00663ba8019823600661198019848600666328019978e00666018019800e00661b88019892a00660a480198a460066375801982020182009cbd100272f1c009cc030027004c00ccbf700330dc400cc4950031004e5e880138c06004e5f680138d7e004e3ba80138236004e5e380139806004e43380138cae004e05580139122004e384801389b6004e0db80138d1a004e4a7801388d2004e4a3801396fe004e019857480172fc4005c00b00271dd43b4400b8082002e5f8800b8072002e01f800b978e002e5e8800b88e6002e86d800ba196002e1a8800b9806002e01a800b84c2002e009800b97da002e0f8800b881e002e0a4800b8486002e003800b8466002e01d800b820e002e5fc800b8476002e301800b8472002e5fb800b8ade002e00f800b9d1e002e018800ba0d6002e1c1800b856e002e72d800b9df2002e079800b888e002e281800b8046002e00d800b8ac2002e253800b8086002e5b7800b8a72002e00580478136011e0fd80478a6e011e632804783e6011e023805197de0146238805191ae01464368051849a014639280518dce0512023cbed008f2fdc023cbf9008f0ea4023cc03008f0734023c571008f04d4023c381008f077c023c01d008f1afc023404397ee010e5f680438ade010e5f8804383e2010e6018043881e010e30180438472010e11d80438bda010e021805183e601460ce805183d2014656680518a9a014617380518cae15aa021cbed00871da4021c2bd00872fbc021c0510401002e00581da8037300c00dc09d003703c400dc3f700370fe400dc23d003714cc00dc26b003702e400dc00b0037076c00dc539003715e400dc59300370af40de400b88d6002e7ab800b8196002e00d800b8016010e15e804381f20512009cbf100270104009cbd100272f1c009cc03002707c4009cc65002700d4009c22b0027010c009c2330027090c009c03f002700e4009c0310027001c009cc05002701bc009c37100270704009c45b00271a84009c52300271584009c34500270274009c3950027076c009cbe70027004c03ac07900eb11e42ca406f97e201be020806f97a201be119806f978e01be601806f97da01be0f8806f98ca01be01a806f845601be121806f800e01be602806f807201be130806f9df201be301806f847201be01f806f847601be3ba806f8d7e01be125806f823601be5f7806f820201be037807586d601d6186807580c2148a037cbf100df1dd4037c24b00df2fbc037c1cd00df2fb4037c6bf00df2fdc037d0cb00df2f44037cbc700df008c037c011008d01865f8806197da01863ba80618ed2018611d8061849601862dd8061850a01860678061868a0186439868c806b010c01acbf1006b00e401ac1f1006b010401acbd1006b180c01ac233006b090c01ad0cb006b2f1c01acc03006b00fc01ac007006b11a401ac50f006b125401ac44d006b111c01ac6a1006b103c01ac40d006b1bac01ac06f006b097c01acbf1006b39d401ac239006b2fb401ac23b006b2fdc01ac0a7006b08cc01ac243006b004401ad0db006b0adc01ac473006b0d4401ac1f1006b300c01acef9006b00d4030c6bf008f2fdc023cbf1008f2fe4023c109008f3f8c023cfb1008f3d5c023cee1008f396c023c283008f05dc023c4bf008f1ed4023cef1008f0084023c4fb008f0ab4023c509008f3a0c023c46b008f3934023ce65008f39fc023c27d008f3bb4023c4f3008f0aac023c52f008f165c023cbed008f037c023c01f008f3a3c023c7d5008f06fc023cee9008f1f8c023c4ef008d015e790813a808f2fc4023d0db008f3d5c023c775008f092c023c58f008f3c84023c8dd008f237c023c297012500d6235803597e200d65f68035847600d611c803597ee00d6053803597ce00d603c80359cb600d61198035848600d61c18035a0d600d60038035834a00d61ee8035866200d600980358d2200d60128035830a00d602380359d1e00d60fe80358f4200d602b8034808f3ec4023cf57008f3b84023ce75008f0a0c023c177008f12fc023c7b5008f3bc4023c021008f3be4023c4fb008f0ab4023c509008f3a0c023c46b008f3934023ce65008f39fc023c27d008f3bb4023c4f3008f0aac023c52f008f165c023c00b008f1ef4023c0fd008f3f94023c33d00e9010e5f880438082010e11c804398ca010e01f80438072) (ReplayFast.packedGroup 6 0xee0868bf08073059c01cc683007305ac01cc3370219003e2b4800f801e127a01bce651d0900c60188bfe806b1afc098403397fe00c601b8bf080530414014c1f900c5007e044801f86d6007e1698104803701345f840198a6200662cb80198e6a3ea2008c11b0023230c2c3400180022ffa005cbff00033004000cbf100033b84000c02100032fb4000d0db0003001c000cf57000308ec000c1f1000341ac000c039000300fc000c04100032f1c000cbd10003300c000c4730003432c000c38300033194000c243000308e4000c23300030d44000c2b70003396c000c00b00031de4000c2450003163c000c46b0003235c000c8dd0003237c000c25300032fbc000cf2100030734000c7b500033a0c000cef10003149c000c5090003006c000c01100030064000ce8f00030a94000ceed000313f4000c51f000314bc000c01f00030114000c00100531384014c22b00530d94014c593005315fc014c4690053122c014c4950053113c014c53b00530674014c1e100532fdc014cfb100530de4014cef9005307d4014c0a70053165c014c4f300530074014c51100530a0c014c7e3005305dc014c0ed00533934014c25100533994014ce7f00531f54014cee9005313bc014c29700531f2c014cfa7005306ac014c2b300531c84014c3f3005320b4014cf9900533e5c014c109005307a4014c9370053048c014c4c7025d007e7ab801f97e2007e46b801f9e42007e770801f88d6007e129801f97de007e0e6801f8f6a007e778801f9d06007e152801f9dda007e27e801f8a3e007e297801f8042007e293801f8a12007e3bc801f97da007e003801f8252007e602801f9b5a007e035801f8d7e007e237801f9b8a007e027801f8716007e001801f9df2007e0bb801f830a007e060801f834e007e3ca801f8096117a00cc01100332fc400cc23b00332fb400cc00b00331de400cc58f0033235c00cc04100332f4400cc2330033090c00ccc6500332f1c00ccc03003300fc00cc007003307fc00cc1e700331e8400cc019003f08ac00fcc05003f01ac00fc6bf003f08d40ad401997e200661f38bec8023006c008cf5700232fc4008c23b0023002c008c7790023163c008c8d700233c84008cee100230084008c04100232f44008c2390023396c008c03f002311ac008c25300232fbc008c1cd00231ed4008cef10023149c008c50900233a0c008c8df00232374008c24500232f1c008d0db0023432c008c2b7002311cc008c351002308cc008c243002307c4008cc0300230e0c008c039002341ac008c03b002300f4008c1e50023004c008c54b002305dc008ce4d00233994008c1ef00233bb4008c4fd0023147c008c52f0023004400cc495003313fc00ccfb10033164c00cc597003314ec00ccef9003313cc00cc51100331f8c00cc01f0033006474740119eae00465f88011847600465f680118ef200462c7801191ae004679080119dc2004611c80119cb60046235801184a600465f78011839a00463da80119de200467418011802600462a5801182ee004672680119cca00460f780119dda004627e80118a3e004629780119cfe00460e48011807a004601d801184660046121801183e200465e38011980600461c18011a0d6004600a80119d1e00460ff8011840600460fe80118f4200460118011802200a60128029830a00a629580299dd200a627a80298a2200a63f18029806200a612b80298b1200a6361802990e600a6447802982b600a62b6802980521ffa018cf5700633b84018c0210063094c018c7b500633bc4018c52700631424018cfab006314c4018c77900632fb4018cbf10063001c018c3450063123c018cef9006313bc018c29700631f2c018c3f300631afc0b8402397da008e1ca80239702019a00acf57002b2fc400ac8d7002b3c8400acee1002b11ac00ac253002b2fbc00ac1cd002b1ed400acef1002b3a0c00ac013002b152c00ac177002b393400ace65002b07bc00aceed002b13f400ac51f002b14bc00ace7f002b00f400ac03b002b008400ac527002b142400acbed002b001c00ac7d5002b3ba400ac4f5002b144400ac7e3002b3eac00ac531002b008c00ac011002b1b3400ac343002b025c00ac0150259008e7ab80239e42008e235802384a6008e5f78023839a008e3da80239de2008e74180238a96008e0bb80239c9a008e732802383de008e776802389fa008e28f80238a5e008e01080238a4e008e28480239cfe008e3ea80239dd2008e27a80238a22008e3f180239f56008e298802381da008a00dcf5700372fc400dc23b0037002c00dc7790037163c00dc8d700373c8400dcee10037008400dc04100372f4400dc2390037396c00dc03f003711ac00dc25300372fbc00dc1cd00371ed400dcef10037149c00dc50900373a0c00dc8df0037237400dc24500372f1c00dd0db0037432c00dc2b7003711cc00dc351003708cc00dc2430037319400dc1f10037300c00dc383003700e400dd06b0037001c00dc40f0037103400dc6eb003710b400dc1e50037004c00dc54b003705dc00dce4d0037399400dce7f003707bc00dceed003713f400dc51f003714bc00dc01b00633a3c018c7d500633ba4018c4f500631444018c7e3006303b4018cfab006314c4018c01f0063148c018c1f700630d14018c39500630044011c0250047)) (q (ReplayFast.packedGroup 6 0x2fbc00dcf210037073440c401797ee005e5f3801780ca005e02c8017907a0662008c05b0023004400bd06b002f2f4c600401197d600465ff80118022005e1a280178c16005e35380179b5a005e12e801788de005e1c5801782ee005e77c801783b2005e747801797da005e35f801780b6005e3ba80179eae005e8658017a1b6005e24b80179dc2005e11c80179cba005e00b801b97ee006e1da801b86e2006e2b0801b894e006e00d802f82ca00be2d0802f805e00ee073803b97f200ee7f1803b980200ee258803b897a00ee006803b980600ee15b803b838e00ee0bd803b803a00ee59b803b97ce00ee1c1803b846e00ee02e803b827600ee0d0825480372f44600401797fe005e5f5801797da005e00880178c16005e35380178d7e005e02d801783b2005e3ba80178472005e43380178db6005e0b68017802e006e0b7801b803600ee01d804797f2011e0b282628077022c01dc151007706bc071401b97d6006e5ff801b9eae006e008801b9dc2006e353801b83b2006e747801b9cba006e6d6801b84ba006e237801b8716006e0bb801b897e006e338801b9de2006e010801b9df2006e27d801b855a006e284801b8eea006e5f6801b8d7e006e433801b8db6006e00b801b82de006e0e5801b8006006e0c0801b831e006e742801b854a006e776801b89e6006e155801b8a5e006e00c801b8da2006e03b801b8822006e02d801ba1b6006e258801b897a006e262801b85de006e600801b803600f200bc011002f2ffc00bcbed002f2fac00bc6a7002f1afc00bc775002f219c00bc25d002f1b6c00bc16d002f022c00bc6d1002f3d5c00bcee1002f076400bce8f002f397400bcdad002f11bc00bc38b002f05dc00bc4bf002f19c400bcef1002f008400bcef9002f13ec00bc2ad002f142400bc05b002f436c00bc239002f1a0400bc01700772fbc01dcf210077041401dc51f007712c401dc4bd0077131401dc52f0077300401dc019007700f401dcb3900771d2401dc07700770bbc00dc18b0241005e5ff801797d6005e00880178c16005e35380178eea005e5f680178d7e005e43380178db6005e02d801782fa005e0b2801797f2005e0a8801796723002008cbeb002308e4008c00700233974008c047002336b4008c1d900231dd4008c05b00233a3c008c5f900232fb4008cee100231afc008c0210023161c008cbff0023125c008d0db00233d5c008cc010023006c008cbd3002300f4008cbd10023300c008d06b00230594008c11f00230e0c008c7c900232fe4008c0350023025c008ca250023150c008cbe7002300ec008c311002312f4008c1e900231674008c2ef00230674008c011002f3be400bc253002f2fbc00bc46f002f140400bc671002f012c00bc1cd002f062c00bc509002f3bc400bc7e3002f1f5400bc4fb002f3ba400bc51f002f13bc00bc52f002f02b400bc019002f03b400bc7cb002f3e9c00bc225002f05a400bc01d002f151400bc385002f02d400bc51b002f005c027c2bb009f0af4376403b980200ee5ff803b80b600ee2fc803b97d600ee5e8803b82ca00ee5fc803b944a00ee5f6803b8d7e00ee0ec803b847200ee01d804f909e2fba023cbff008f09945f5400d898a00360068c00806f12fc01bc671006f3bc401bc4fd006f3bb401bc46b006f0a9401bce4d006d010e2a5804382ee010e0e38043803a010e01280c08037300400dcbc7003501061ba80418102014a01fc37f0365002e01f800b97da002e005804197f2010660080418082010e5f7804397fe010e5f880438086011e2fc804797a2011e5e380478002011e60180478226011e2628047803e011e5f5804797ce011e3d1804780fa011e44c8342808701345f840418082010e3ba8bf080832fb4020c6bf015100fe5ff803f807e01060208042808b11a4022c0a717cd010e5f8804397da010e005804397f2010e60080439426010e0218045898a01161f3855080873004021cbd100872b6421840418c16000201fcc01007f2d5401fcc03007f2fb401fcbf1007f17c401fc001007f002c01fcbf9007f07b401fcbd1007f0f9c3f5400b801600fe5f8803f980200fe86d803f809a00f65e8803d978e0642019c10d17d9002e5f6800b801600ce3918033806a2fc2005c0330017002c01ecc03007b2fc401ec04d007b2f1c600400b97de002e0b3800b82d6002e19b800b97e2002e086800b809a002e341800b8cfa002e2fc800b97ce002e131800b898a002e005801e8073058401cc16702b100ce5f68033806600e65f880358eea00d2019cbf1006700e4019c167006705ac019c33700671c8c019c1bb00672fbc019c03d006717e4019c001006700cc01fc345007f07a401fc31100772fb401dc10d007702ec137403397e200ce6008033807a00ce5e98033a0d600ce2fc803397da00ce77080338e4600ce790803397de00ce01c8033807600ce0b3803382d600ce19b80338eea00ce0868033824a00ce045803397ce00ce5ff803384be00ce6d68033800200ce0e680339eae00ce0b5803382c200ce03b8033843600ce3ed803397d600ce019803f891e00fe245803f88fe00fe235803f805200fe258803f83be00fe00e803f88de045a01ec04d17e100e65f8803980722fb2007cbeb001f1e84007c1d1001d00ee0b3803b82d600ee19b803b9d1e00ee341803b97da) (ReplayFast.packedGroup 6 0xc004c04d001300a4004c4bd00130044004c0df001318bc004c00500132fe4004c8ff0013002c004cef900133f8c004d0db001300f4004cbd300132f1c004cc0300130e0c004d06b001300bc004cf5700130744004ce8f00133b84004c21b001300e4004c54b00133c84004c1770013002409d400d800a00365fc800d809a003647f800d82620036014800d897a0036258800d862200365f6800d80220036018800d978e0036601800d97fe0036017800d801a004e2fc8013802600ce10d8033837600ce012803383d200ce00e8033868a005e2de884c8027000c009c00d00272f9c009c04d002723fc009c0bf00270014009cbf9002704c4009ccbf002700a4009c4b100272fb4009c01100272f4c009c03100272f1c009cc0300272ffc009c5f900270004009c007002700d4009c02500273714009c36f0027004c00bc71d002f00cc00bcbf7002f125400bc371002f0bac00bc197002f1f2400bc4e3002f04a400b4033800a00ce5fc8033809a00ce008803391fe00ce0198bec806b001401acbf9006b013401ac8ff006b04c401accbf006b00a401ac4bd006b2f1c01acc03006b2ffc01ac00d006b004401acbed006b17e401ac001006b007401ac385006b0dfc01ac139006b0bac01acbf7006708fc019c6570459000e2378003809a000e65f80038052000e25e8003978e000e601800397fe000e00680038022000e47f80038bf2000e00080039b5a000e0198003846e000e0018035803a00d610d803586fe00d6055803585d62fda019c04d00673d5c019cee100670744019ce8f006700a4019c4bd00670044019c0df006718bc019c02700673bc4019c0210067002c019cef9006713ec019c2ad00671424019c46f006736b4019c38b006705dc019c20b00673a0c019c2a500673bb4019c4f300670aac019c52f00670064019c46b00673934019c00500672fe4019c8ff006704c4019cfe30067436c019c03d00672f4c019cbc70067300c019c383006741ac019c02f00672114019c8570067063c019c1bf00671f8c019c033006b1c4401ac141006b1b5c01ac249006b09e401ac03500771f2c01dc039003500d602680359eae00d6770803583a200d67478035805200d625e8035802200d606f80358c5e00d601380359de200d60108035801600d677c803589f600d615680358a1200d600c8035896200d600280359fc600d686d8035807a00d65e98035978e00d66018035870600d6835803591fe00d6055803581b600d60a5803582de00d6133820880670134019c029006712f4019c0110067037c019c62f0067002c019cef900670014019cfe300672fe4019d0db006700f4019cbd300672f1c019cc0300670e0c019d06b00673d5c019c1d100673a3c019cee100671fc4019c7e50067396c019c24f00ad002e026800b97da002e008800b8062002e5ff800b91fe002e2fc800b801600ce12f80338d7e00ce055803397ee00ce24a8033891e00ce1a28033841e00ce2c380338fca00ce44e871080530134014c03500530744014cbef005317e4014c00100532ffc014ccbf00530014014c02f00530034014cbe7005300ec014c521005311fc014c0290067022c019403b809a00ee01a803b97de00ee002803b8bf200ee000803b978e00ee601803b805e00ee006803b97ce00ee0e8803b89b200ee014803b811600ca01ac04d006b17e401ac001006b2ffc01accbf006b199c01acbf7006b013401acbed006b004401ac005006b2fe401ac8ff006b1afc01ac23f006b195c01ac04900690016026800597da001665f8005802200165e98005806200165e38005980600165ff8005801a00165f3800583a200162fc8005800200160038005898a00161d080058fd600161b58005803e001607b800597ee001628e800597de0016002803b89c600ee23c803b80be00ee094803b80820362017c00d005f2f9c017c04d005f32fc017c1d1005f17e4017c001005f0de4017c02f0077131401dc089007700ec023cbef008f0414023c189008f05fc023c36b008f0324023ca25180100ee026803b805e00ee262803b801a00ee5f3803b91ea00ee0e8803b97da00ee2fc803b800200ee436803b980200ee5c0803b865a00ee133803b8b321a72017cbf9005f2894600400d809a0036008800d872a0036006802f97023002006c03b001b41ac006c02f001b3ec4006cbf7001b0134006ccbf001b0044006cbff001b436c006c8ff001b2fb4006c6cd001b0034023d0cb008f0e54023c343008f1e8c023c845008f215c023cf57008f0744023ce8f008f3b84023c021008f17e4023c001008f057c023c147008f0374023cbf9008f04f4023c127008f150c023c08b008f0594023c693008f396c023c07d008f0964023c501008f1424023c04700972fbc025c1cd00973004025c1050097009c025cbc700972ce4025cef1009711ac025cc03009711cc025c077009713ec025c2530097007c025c03f00970d44025c51f00973a0c025c071009714bc025c2a5009709cc025c01900973bb4025c283009713cc025c17700971444025ce4d00971f8c025ce65009703b4025c01b00970944025c7cb00973e9c025c2b300971c84025c1dd00971c5c25040478d1e004201dc04d076100be026802f997e00be47f802f97da00be366802f801a00be5ff802f8bf200be00086668037))) (q (q (ReplayFast.packedGroup 6 0x162c780059eae00165f680058022001601880058bf2001600c800582a6001686d8005801a00168658005856e00165ff800597de0016601800580f600160e680059e4200168358005801200167708005800200162358005800a001e0fa8007803a001e00580078cbe001e175800786e2001e24a800789c2001e2718007889e001e1d18007802e001e59c8007800e00566d6801588de005608b80159b8a00561b78015843600561f5801584b6036a003c04d000f2f44003c011000f000c003c58f000f436c003c00d000f432c003c2b7000f0024003c007002b1a9c00ac129002b055c00ace5b0029002e026800b9dc2002e5f7800b839a002e141800b82ee002e3d3800b9d06002e152800b9dda002e726800b8006002e2c7800b9eae002e600800b97a2002e008800b81be002e86d800b801a002e865800b856e002e239800b86a2002e5ff800b9806002e790800b8012002e5fb800b803e002e279800b8a22002e3f1800b8016008672d80218d4e00866d680218156008623780218436045a00fcef9003f228c00fc25f10cd006e001801b809a006e5f6801b8bf2006e000801b898a006e1d0801b8fd6006e0b2801b803e006e0228bf6801f0044007cbff001f2fb4007c1d9001f003c00dc17100371ac45fc4019809a0066600801997a200665ff8019801a0066601801997de0066001801997da00662fc80198002006600c801b898a006e1d0801b8fd6006e0b2801b97ee006e234801b814e006e5f3801b87ce007a00cc00d0033300c00cc4070033013400ccc0100332f4400cc0110033037c00ccbed003300c400cd0db0033432c00cc2b7003311cc00cc35100332ffc00cc00300332fbc00cc07b003341ac00cc5f90033000400cc00700332fe400ccfe3003305c400cca250033025c00cc13100333a3c00cc0dd00332f9c00cc08b003319dc00cc0290033317c00cc1f900333d5c00cc58f0033087400cc14300330c4400cc4b1003312f400cc025003302d400cc1f50033007400cc01900370d1400dc0130037161c00dc8730037033c00dc101003703fc00dc0a50037028400dc02b003700b400dc07f0037090400dc6eb00370dd400dc0550889006602680199dc200665f78019839a0066008801988d60066141801982ee00663d380199d06006615280199dda0066726801997da00660188019980600662fc80198032006e27b88028033013400ccee10033008400ccf2100332fbc00cc1cd0033009c00ccef10033149c00cc509003313f400cc51f003314bc00cc01900370a0c00dc17700372ffc00dcc030037002400dc5f90037000400dc2eb00370ae400dcef90037237400dc4f30037144400dc7e30037002c00dc5a70037396c00dc7cb00371a9c00dc01b005f36b4017c18f005f11bc11b4025809a00965e880258022009623580259dc2009601080259e4200965f78025839a009601380259de2009629380259eae00962848025944a00965f68025806200965ff8025801200962fc8025800200960ce80258b6a00962dd802584e200960f4802585d600966e28025868a009603480258a96009600280259cb600960bb8025803a00961298025806e009602180259c9a0096012802f9d0600be28f802f852e00be152802f8a5e00be3e5802f9dda00be00c802f810a00be288802f8fc600be46e85a680532ffc014cc0300530134014c5f900530004014c06300531fd4014c0b70053030c014c10f005302d4014c00500530c44014c19d00d9005e5f78017809a005e2fc8017897a005e25880179806005e5f680178622005e26280178026005e00280178386005e5f3801782fe005e5ff8017800e005e2c3801783d2005e4398017833a005e14580178afe005e16480178202005e07d801789f2005e270801789c6005e29c8017888e005e602801787d6005e07f801780aa005e04d802a80272fbc009cbed00270d14009c09d002709ac009c587002707a4009c535002721cc009c19d00270fec009c0cf0027040c078400d809a00365e38c0080173b84005c02100173c84005cbef00170734005c02700173bc4005c52700171424005c4fb0017147c005c52f00170064005cbf700170024005c15500173994005c5fb0017006c0394009980200260268009978e0392001cc0100072fb4001c6bf0005001600b8bfe80070134001c029000712f4001c0110007037c001c62f0007002c001cef900070014001cfe300072fe4001d0db000700f4001cbd300072f1c001cc0300070e0c001d06b00073d5c001c1d100073a3c001cee100070034001c009000700d4001c283000705dc001c0030027099c009c26f00273c84009c7e90027396c09d4003809a000e7ab80039dc2000e0e880039d1e000e0148003897a000e008800381be000e3178003804e000e77880038042000e00580039df2000e27d8003855a000e28480038012000e01a80038506000e0bb80038416000e7418003854a000e776800389e6000e15580038a5e000e00c8003801a000e23580039c9a000e0c78003830a000e0018013800a004e5fc801391fe004e09880139fc6004e86d8013807a004e5e98013978e004e60180138706004e835801390ae004e47a801397da004e59c80138d4e004e21e80139cb6004e09d80138f7a004e79080139f9a004e38a80138d561a92004c00d0013) (ReplayFast.packedGroup 3 0x1e04b800780522f9a002c04d000b2fb4002cc01000b2f44002c011000b00c4002c5f9000b0064002c153000b2ffc002c003000b2fbc002c00d000b300c002c07b000b0004002c005000f0d14003c227000f0814003c01b000f0414003cbf9000f0c44003c4bd000f2894003c131000f004c003c1e9000f113c003c19d03a900165f78005809a00165f68005980200165e880058022001601880058bf2001600c800582a600165ff8005801a001660180058002001600780059d1e001600d800597f200167f1800583f200160828005897a00160268005980200165e88005896200160988005812e001651280058006)) (q (ReplayFast.packedGroup 2 0x34002cc03000b3004002cbd1000b2ffc002c011000b00c4002c019000b054c002c005000f001c004c1710013008c004cbf900132f9c004c4c500131a4c004c223007d001e026800797da001e5e880078022001e018800797fe001e0018007801a001e03d80078bf2001e00080078a52001e5fc8007944a) (ReplayFast.packedGroup 1 0x2fc4000c04d00030004001cbd3180100060008003800600163ba824a80032fb4000c6bf00031dd4000cbef00030134000cbed000317e4000c001000b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000000000000118000002200000010020002000000010210200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000000000000118000002200000010020002000000010210200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000000000000118000002200000010020002000000010210200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 64, 97, 113, 124, 153, 157, 183, 184, 188, 248] 0x100000000000000118000002200000010020002000000010210200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
