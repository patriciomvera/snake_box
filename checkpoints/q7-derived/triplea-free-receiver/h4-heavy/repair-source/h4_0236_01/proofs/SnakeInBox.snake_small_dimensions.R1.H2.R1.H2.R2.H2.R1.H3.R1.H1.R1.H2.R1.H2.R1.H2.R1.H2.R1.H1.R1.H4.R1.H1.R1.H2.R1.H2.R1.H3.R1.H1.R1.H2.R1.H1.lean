import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4266f881099bae042608581099a8604266aa8109821206166b281859aea36220c0ce0b030338240c0cc451b5904260b8810982ea04260a5810982e6042670481099bae04266ec81099b8a04266dc81099b46042608581099a8604266aa81099aca04266ba81099b0a04266be810982122fa2085cdc502173824085cd3b0217042c5f4402582fa00960128e0682fb37e40bec14f1bf50096012817d9bea37820bcc1791b7900360bb800d801a36320bbc17702fb05cc6bb417782ee05f60a58d6682ef05d40bbc1771aad00960b8802482eb05c40bac1751a8905c60b8817d829234c20b8c17102fb050c0bec16d02fb346c0becd1d02fb34440becd1302fb340c0beccef02fb33a40becc1919d50096012817d82ea05f60bb817d801a05f60b9817d829605f66ee817d82f205f66de817d9bb605f66e2817d9a8a05f66ab817d9ace05f66bb817d9b1a05f66d3817d9b0e05f66c4817d9afa05f66ba817d9aca05f66aa817d9a8605f669d817d821e2fa20bcc00d02f305c40bcc14902f305d40bcc17702f3052c0bcc17302f3019c0bccd7f02f305bc0bccd8b02f3346c0bccda502f334c40bccdbf02f335140bccda102f3355c0bccd8702f3359c6bb400d801a05e60b98d78801b00340bcc14b1ad100360bb800d801a35620bbc17502ef05dc6a4417582ea05e60a48d3282eb05c40bac1751a4105c60a1817182e234120a1ccfd0287050c67f416f82de36b2012c02502f305cc0bcc14b02f300340bcc17702f305240bcc17502f337040bccdc302f336b40bcc06702f336940bccd7f02f3362c0bccd7902f335a40bccd5902f335240bccd3302f3347c0b7cd1102df308c68940679b5a019e6c98067987a3652012c02500cf05dc033c00d00cf05cc033c14b00cf0524033cda900cf36ac033cd9500cf019c0b7cd3302df35240b7cd5902df35a40b7cd7902df362c6bf406782ea019e0b880679a3e019e69080679a26019e682806780ce33fa012c16f004b05cc012c14b004b0034012c177004b0524012c175004b05c4012c16d004b363c012cd91004b35f4012cd79004b35a4012cd59004b351c012cd49004b34ec012cd33004b347c012cd21004b3444012cd07004b00940bccce919dd05de0a4817782f234d20a4cd2902930524695416f82e605be0b78d7a82e735b40b9c0031add05be0a5816f82de35aa0a5cd5d0297052c6af416f801a05be0b78d5a801b0604006c179001b352c006cd4d001b34ec006cd35001b34a4006c00d1a5505be0b781738302353a0b7c17302df05bc69c417382ee05ce0b98d2682ef05f40bbc1771a1d05f60c2817d82fa33ea0c2d103030b4404673418182de06060bc8d3682df05cc0b7c16f1a4905ce0bb817382e634320bbc17d02ef05dc67c417da20205f687f8ce482f305bc0bcc1751a4505be0b9816f82de342a0b9c17702e705cc67b4177a1fe05de87e8ce282eb05bc0bac1711a1105be0b9816f82de33d20b9d0fd02e743ec670417182de05c60b68cf282df43ec0b7d0f919bd05b687c816da1ee33720b5d0b902d72fec85a400b80163df20b4c00b1ef5059e0058f7882cb002c7bb41639eea002e5f98f7080130024005cc97001505860048161992a002a003c009000f324c0054005800a001e646800682bf00140afcc8b000d056e002815b9912001a0acc00902b3314c0054003800a000e61b800680030004001cc330005055e00081579862000a0a7c001029f30bc001414b8002052e6168002829300040a4cc250005050e00081439842000a0a0cbfd02832fd4607413f97f604fe5f98c0c827b2fd409ecbfd181504b65f9812d97f63022095cac500150496561800a82472b040054121957e002a08fcabd0015047655d800a82372ae40054119956a002a08bcab30015045654c800a82072a5c0054101952a002a07fca93001503f6543800a81f72a1400540f9801603e653a800881e3282400340ef940e001a074ca05000d039e501800681cb280400340df93fe001a06cc9fd000d03564fd800681a727e400340d193ee001a066c9df000d03264ee8006818b276c00340bd93b2001a05cc9cf000d02de4e38006816b270c00340b3937a001a058c9b9000d02be00380af936e0012056c007015b26d400240ab800e02ae4d980048153001c054c9ad0009029e4c48002814b20f400140a3906e000a050c7990015027e3cb800a813b1e4c005409b8f22002a04cc78f0015025e3c6800a812b1d8c00140938ec2000a048c75f0005022e357800681071aa400340818d4e001a03fc6a5000d01f634e800280f71a6c00140798d26000a03bc00300ef1a4400040758cde000a039c66b000501c6332800280df198c001406d8c7e000a035c63d000501a631c800280cf18d4001406589560022031c4a90011017e252800880bb128c004405b893e002202bc47500110156239800880a711bc004405188c20022027c009009f116c005404d8012013622c800a80970024025c45500150126004804988a6002a023c3d1000901161e7800480870f3400240418786001201fc39d000900f61cd800480770e540024039871e001201bc385000900ce0b580088063059c004402f82ca0022014c1430001009e05b8004804702d400240218162001200fc0af000900560568004802701c4000400f80de0002006c06b0001) (q (ReplayFast.packedGroup 6 0xdc41c4c38908890e46600839187ce0e4626085a8871f1b441c7c6db02790dce08d8373824a0dce535837394c20dce1b9837a870b0e141bc438d84320e3663282208717023c1c5c08d06f10e261d28389875a0d621c3cbbf18050906120838790b62fc21c2c38317cd091612283858982086a1b9c78306e50e0e5fc8383995a261a1c0c8b511150dfe407837f839a2fba1b9cbf106e70a941b9c23f06e50df6601837d97720df66618bbe86f72e4c600437397e20dce301837394d20dce530837398a20dce52d837394d60dce08d837382420dce0958373824a0dce177837386e60dee5f7837b90020dee407837b89820dee10d837b811e0dee1bc837b811a2fa21bcc98117f10dce158837385660db65dc8c0286c72e546004361983a086a1afc3ff06bf101c096435d810a0d760bf821685e317ac1784237892a08de11b8bf686b71e141adc3e702690d66075835981e604b21abc8d7115d009e5f78027851e009e013829286ab2fc41aac78512110d4e4b0835392d6301a1a8c3e706590ade15b835191c62fc21a7c08d025d0d364f3834d93da04f21a5cbef06970a741484347868e2fe21a4c19117d90d165f48345810a0d161f3812e8687149c1a1c2fd04fd0d0619f83418aea300a19fcb59067f2da419fcc01067f15bc5f7402397ce008e00a8023804600b209cc13917d1064e00a81938046064a19ec9a517f10cee1488bee8673191c3f94337854e0cde1f385a4866b14ac5ff433397d20cce099833384ee086a198cbf906630d9c197c2f5068d0cb60978be88187131410b40bb818602ee05d812c865721b4195c8eb115d0c961928bf686532bcc194caeb02810c8e2958882863f2bfc18fcb010281091e3dd8246863b2fc418ecbd5063b214c483431b922a18b218ccc01063317b418cc29b0633159c18cc5ad063332142d5431798ce16aa18ac3690a310c4e11f831389820c4e302851886230adc188c2b106230b04188c86d17dd082610488ae861f0a94187c23f061f130410b430d858a148a182c5af18010be617c903086070be4819430185f240d2179c2f321110be681582f982be40b2179d08305e7058484242f187fe0bc61ea844a85c30ad4170c2b105c30adc170cbef05c321b44564287850e412216ec28720950b6e143904c859b416c166c41120b90b2e85182cb89ca4292164c00708d90b1e26085a4858b1364162c4d1027d0b0e46d890a8583233c5f742bf82b60afe294839280bf300c02fc5db00bf017c15fc4d9027d0aee2d28c0085731cac15cc73302790ab646b890a8557238448542a18b563002145c0070517132c2364289941a0a2650a813c850f410c143c00520890a0e3c1890685032cec5f6420f9012083a13fc48f08d9017e2ed805f80be177a13acae5171d09ce51e813c84e32eec601426f97da09be436888884db02145f3426b86e2111212bcc0304af2edc12bc0e51779092e24a824a84ab2b9c12ac4c717f1094e02e825380c614820a9c15317d1094605e813c849f28dc09e424d95d6093657f824b86e2146a124c13d049321c4124c6d11159082610482478f86050211ec2390a3108ee3188be6846f125c11bc499046b195c3f94231972e3002117c3e5089108b60c58216845715a4115cb69180508a610f82278386089e0e5813e821f043c113c277044108965f7822596be089639988ce84472fa4111ca1d0447285c111c133042702345fc42118bc2300a107c80f041f071c107c141041f058409f420d875e08361d3812c8417177c60142098f76082643788ae840f2fb4103c7a3110508060a8820182aa07fe4838bf083fb05445f841f9865a2fda0fad0f3220905de0bb900483db05dc80141eb82ee40020f4c1771ffd055e0ab8eb483bf055c75941dd82ae3ac20edc1571d5d07660ab8eac83af055c7554025804a3902084c1091c5907560848e2a83a3042471441cf8212389a0e4c1091c4905f60be8e04838b05f470141c182fa38020dfc17d1bfd06ee0be8dfc801b00346f8417582ea37520dcc1751ba505c60b88d9e836f05c46ce41b59afe360a0d8cd7f1b0105ce0b98d72835b05cc6b8414b8296358a0d5c14b1ac105660ac8d528217042c6a041a9821634fa0a4c1491a5d069e0a48d2c8287050c68141a5828634020b6c16d19e1068e0b68cee834343dc66d419f97fa2d020cecbf50c31066e5fd857683332f9c0ccc02b03333044016419789f2065e2e2844e832b242c5f841938c8e064e32c8035806a2f9a0c7c495031d06463d08882831f0dc40c7c4c1031f08fc28c403b888a00ee01d8448831b2fdc0c6c9a1031b26ac0c6cbf9030f0bd4192418596ae2e4a0bcc4d702f3137c09f41779ff205de0008ffa82af3a9c0abc1571d5100360ba800d9bb20036006817882eb05c40bac17702e900360bb800d801a369a0b8cd7f02e305c46c2417782e205de0bb8d8882eb368c0bacdb902eb36ec0bac0671b3905c60b8817582e635d20b8c17102eb052c6b2417182b205c60ba8d5482b3042c0acc1711a85042e69d810b9a7a023e0478be8804b0424012c0251c5d0426710810982b2388a012c02502130034084c17702133874084c18102130424085cdbd0217369c085cd871afd04260be8109804a04260b8810982ea04260a5810982ee04260b981099c3a04260c081099c3e042670281099bc2) (ReplayFast.packedGroup 6 0xe1c035c06b00f7044403dc2a300f72fc403dcc0100f708c403dc28100f70dac03dcbf900f7287c03dca0f00f70dc403dcbf700f70ddc03dc12b00f723cc03dc07b01730fd45f7407b97da01ee093807b854601ee5f8807b990e01ee090807b824a01ee004807b900201ee407807b853a01ee42d807b80f602e609e80b990ee02e616080b9911602e603f80b98f4e02e610e80b98a0a02e62b080b987be02e663688ac80f70dac03dcbf900f7321c03dc37100f70ddc03dc07b0173158405cc3df017331b405cc86d01730e3c456407b81722fda035cbe900d702f4035c15500d7062c035cc8700d70dcc035c12500d7046c035c37b00d70fa4035c44b00d70e1c035c2a300d72fc4035cc0100d708c4035c28100d70dac035cbf900d7287c035ca0f00d70dc4035cbf700d70d94035c37700d70484035c12b00d70024035c3fb00d704dc035cc4900d72fbc035c80100d7203c035c80b00d72014035cbed00d70ab4035c07b00d723cc035c85b00d70fc4035c13d00d701ac05cc3c9017311fc05cc48b0173141405cc13f0173087405cc17f01732f9c05cc9150173193405cc959017302e44a9406b80d615821f8cbef07e31cac1f8c877058101ae5f7806b875a01ae1ef806b98da01ae208806b90da01ae1ee806b915e01ae456806b812201ae395806b80d60fc61f8813c882b19345f342ad855a2fc21fdcbe907f7046c1fdc37107f72fdc1fdc37707f704ac1cc438797d20e1e08d838786e20e1e5fb838786ee0e1e095838787320e1e095838782360e1e1bb838786d60e1e1b8838797ee0e1e5f48387824a0e1e1bd838787d20e1e1cb8387808a0e1e600838797f20e1e50f8387941e0e1e643838782420e1e1968387986a0e1e1fd8387882a0e1e5f38387818e0e1e096838786be0e1e205838798060e1e1c3841799860db220acbf9082b245420ac68113050fee08d83fb824a0fee1bf83fb871a0fee20983fb98020fee11883fb85020fee5f683fb8f4e0fea209c5050827143c10d43fb97da0fee2b083fb807e0fee06b83fb825a0fee44583fb818e0fee43883fb871e0fee5f383fb869a0fee324870c87032fb41c0c23f070308e41c0cbf10703195c1c0c90b0703222c1c0c88f0ff5062e5f4818b86e2062e5fb818b86d6062e5fc818b990e062e1bb818b8236062e095818b87ce062e154818b83160e065f3838186f20e0648a838193060e0604783818d020e061bf838189820e061c683818f520e065f68381840e0e06191830b971a16920c5c12b0317046c0c5c37703170dac0c5c37103172fdc0c5cbe903170f9c0c5c15503170aa40c5c397031702f40c5cc8703170dcc0c5c44b03170c2c0c5c41303172fbc0c5c8010317203c0c5c3fb03170fe40c5c39903172fc40c5c85b03170e340c5cbed0317242c0c5c18b0701104e5f484138242104e092841381d6104e1ac841386be104e20584139806104e1c3841399860db2185cbe906172fe4185c15b061714a4185c0c706170e4c185c32d06170c2c209c08f130510361778bf088032fa4200c08f08031a04200c32d080303045f343dd97de0f7646b83dc87f30dfc1fc40bd817a1006200840d97de10364368bec880310ec200cbe908030ebc200c43108030e9c200c37108032fdc200c3770803046c200c12b08030d641fa43fd819204f205ec0bd07fb0ff42004409a186102629e90c488032fc4200cbe9080310ec200c43108030dc4200cbf708030dac200c3770803046c200c12b08031004204c29d0813235c5f7440582fe10160c482c488032fa4200c3af08030e9c200c39708030d64200c8d717dd0ff605e83fd97d20ff621d83fd875e0ff621883fd874e0ff61b883fd97ee0ff664383fd86d60ff61bb83fd82360ff609583fd85460ff647d83fd872e0ff61ac83fd97de0ff611f83fd91d60bba1fdc2a507f70dfc1fdc23f07f313041b040bd875e02f621d80bd886202f61d380bd86e202f65fb80bd86ee02f609280bd97d202f605e83f985820fe61ac83f8872f2fa41cbcbf9072f04cc1cbc135072f023c1cbcc1b072d0fe609583f982360fd21fbc88b17d90fd65f483f5853a0fd61cc8132877b439c87540bd97d202f61dd80bd887602f61de80bd886202f61b880bd97ee02f61b580bd97f202f61b280bd86ee02f608d80bd825602f61f580bd873202f603980bd812202f65f480bd823602f609080bd825602f609280bd826602f615180bd97e202f65f680bd8f0202f648580bd910e02f605180bd855202f660080bd86f602f659c80bd941e02f632b80bd8e1a02f603f80bd827a02f605e83f58db20fc606483f19326301a1f5c0ed07d703dc10643df8a7a0eb21eec86d05810f6685d83d9866a42f21eac86d06ad0a4e1498bee86df09845f8433d86de0cf21cec5ff07390f4611f83d18982087a1e7cd93079f1b746ca40538a3a014e0298518879b390c1e6c7c51c890f2e3e08c0686c30d8410f4399811a0e621e4c49917fd0f1e60d8132878b2fe41e2c981078b331c4bf43c387ae0f0e1f0812c876718b45f343ad98060eb65a483a0874b2e6460041f9864e07e660b81f88747052408543a1977a300a1cfc60b073b0ed4222439b9efe0e6e48f8f8087332fe41ccc08f073302141cbc983072f24545f34395874a111a1c1c449070711141c1c3ad06bd0de61c183788713))) (q (q (ReplayFast.packedGroup 6 0x6364d3818c884b023c343418f8c02063a03dc07b17fd0cfe19f8424852b0a545f7428f851e2fba274c8d317dd139e4848bf089cb24345f844e391922fba26fc8cd17dd0c9e1938bf689bb2edc60144db976a300a016c02d17cd135e4688bee89ab22145f644d391122fb2268c88717d9133e5c78c00800300044c944c7800a282a25cc009158d053e4ab8bf6828b053c0a244b58bba300a146c28d17dd12ce2f18c02895f261c5fc44ad800e2a2a255cb91180112a62b08bfe894f16b460044a58c662f9a099c13317d10e4e4418bec826b04d45f44137826e2fa20adc15b072504c60988be8805700ac5f344a392b62fda250c95517ed083e4a98bf6813b048404e41d383a6083a24fc23f093f12f410b40518436014610b8051839601460e1805180a204fa24dc60309330dac28c449392fa2fe2115c341045708ac5f743bf95520efe5518140830f056c4e5405997ee01661df805986d2016602c8186813b040404e4453848e1fe2156c45305590f8e1f1849186d611120a1c1431a3112260a18d168813102475d448788123af2241c4091d7d12067888f1488fb3c4478b447b9e223c4a23ccf391e7911de79c8f3e85670acc7a6447585663d3a1fdc3fb20490f7e1ef905488e71024760447188123b0a237cf111e3111b67888f1a88d73c4478e44699e723d02233cf391e85119679c8f4488c70acc7a8446185663d4a22fc3fb204d11761fd902888b70f7c82b445987be41621ecc3d921010e1e1c3909086e70dcc84c445788123b1222ac2b31ea90bbe17790d8801b003471f42c7858e430214fc29f219100960128e5888a714f45ff444195b6110656b84418426085a148c359052110fe3d1843f8f4210fe5f3843f810a08b221ecbed087b04d421ec133087b306c21ec88b087b1e8c5f344398f4e10e63d1843984da0c3a21bc26317fd10ae42c87f286731e8c19c43438fea0d0e44f8710866305840a0409d813a0502189cad717f109be5ff826f84de0c4e24a831386e20c4a135c15104d50ae65f682b990e2222a137cbff04df098c137c43904df27ac137c9e504df32e4137cbcf04df10ac137cbed04df164c137cca304df1654137cbe904df09bc15ccc0305730ae4198cb8b06632cdc198c43706630df4198ca55066328dc198c38f066304f4198c711066321c4198c43d111508663d182198f4208663d3821997ce0866042821885732f3c15ccb9b0573081c15cc331057302145f3426f97fe09be215826f887209be4f5826f93ca09be5e7826f8b2609be651826f8b2a09be2cb826f8ac609be2b3826f97de09be1a1826f973609be13782b995a60ae21a1cbed06872fbc1a1c86d068727ac1a1c9e506872cdc1a1c2b911150b8e12387fa85732fb415ccbef057321b415ccbe905731e8c15cc7a105731e9c15ccbe705730d0c15cc085057308b415cc21905730b8c15cc20f057304cc15cc2b9119510f63f5843d8fca2cd2198cad706632e2c198c20706630cc45f3443997fe10e61e0843997d210e62c584398b2a10e60a8843986e2111221bcbed086f0ca421bc417086b21bc4454433980610ce2b38bee832306445f6442b97fe10ae2c5842b878210ae2c9842b8b2a10ae2cb842b82aa10ae213842b885210ae5f4842b82a210ae1b8844488532794144442797da109e4388886884b2d24212c5b9177d108e03f842381060b0220ec86d111510665fc841981120cc220bc7a5082f1e6c19441fd8c5e2f9a0d1c26117fd06061308bfe82fb285c0becbc506f505be5e881fc82db11340b6cc870895052603f813c81ef03dc096410b848e22ba084c16d1b690096012800d82120036006810b82e2042e0da810b82e6042e0a5810b82b2042e0858149829205be0a1816f9a2e05be689816f8cb23442006c16f001b05d4006c00d02fb38640bec1811b6905be006816f9c3605be0e2816f9bc237b20b6c16d02df019c0b7c1b71b6d05b60b7816d828605b668b816d829205b6085816d82b205b60a5816d82e605b60da816d80ce36620a1c14302db05b40bec1a102fb33640beccd702fb068c0becce902fb3054675400d82fa00360068de088133adc204c2411d710ace20482b397de0ace20b82b397e20ace7a482b385663d1a204c4090833300c20ccf49083323b47a344179e92105e4718f4688133d24204c2b71e8d0fee80f83fb82b640821efcbe907bf41441efc3e9209d0f6683d83d9800e41f21c3d08d070f0f248454373a1260dce004909485df0bbc1b9cbef06e70dcc1c3cc01070f43541c3c22b21a50dce8698373a1aa0dce177830b96c22fba177d0d505df0d0486942c7a1760b1e1ec82c798020b1e14090bc853f430c14fd0c5053f0a7c156cb4918050a7e2048bfe83170f9c0c5c3e906f50576162821082ab0cd4185412f97d204be099812f825e055661a803b888a00ee224803b8076055601b8155808a04b2035c06b17fd049e7bf8127922e3e0208dcf9702373e6408dc937023724ac603411197e204460ae82ee817b0a7c163406b990e01ae1b9806b823601ae092806b817a01ae5f4806b82aa01ae0c5806b86f601ae1f4806b889601ae1c3806b854601ae0358111853a04461568bee81731e8411b407b98da1582035c12500d7062c035c11b00d72fa4035c0bd00d70554035cc8700d70dcc035c37b00d70fa4035c44b00d7) (ReplayFast.packedGroup 6 0x1e14009c78300272fa4009c3e700272ffc009c5ff00271e8c009cbe700270d14009c0bf00270384009c0470027031c009c45b0027300c009c46900270834009c44b002700fc009c02900270304009c22b002710fc009c219002714cc009c0650027004c082cbef020b066c082c8db020b161c082c583020b0fc4082c107020b09a4082c10504cf1ccc133cbe904cf1e8c133cbe704cf0214133c3e704cf17fc133c12f04cf0e7c133c43904cf08e4133c50f04cf2fdc133c4a904cf195c133c34d04cf0cd4133c2670a931c342a4c89d08810afe2ff82bf87ce0afe07582bf8a920afe10682bf818e0afa2a5c44b0a9716d4254454981d615261ac8549841a115e2258457807e12a21e3c37108890d6e17e82c881c32fa4070c3e701c31e14070c3c706b500a601480e181c2115a2a3c929180d151617d812c8a87291409e454197de15060e984d68a7b3f3429ec9691f9514d67d585359f4e14d627d8534890f074c24345359f8614d67df85359fb614d67eb84fd88f213f623b84fda02213f680784fd89fa14d62418535a0de11f2109c21317d110ce46b843391c210ca19ec3291805084e19e82139336084e109812e8a67078c299c285026514c61b5812e890f21b426b439f86e20e7a234c0bf08d3031c096445b86be115e106844a87830f045ff421f84a6087e258821e88ab3e147ce41659f0a3e8a0acc15902c9058e234816288133b9422d41b59dca06d20d3c1a71d9906a60d48ed2839f073c73d43879cc239ea1b9ce611d010c0e71b8e48834b38dc727417382e606920acc1590603115c180c45505b710240d4c1a905b70e1c0e7c373037f0c0c0dfc30102e3073c0b8c171037d050e0a1848682970b6c0a541b785b606da084c2db021114be16d848682b30b6c0ac445785b6115a22ac2db08a9102616d840883530b6c0d4438785b60e1a1b9c2db06e50c0e16d830286030b6c18041cf85b6073a0dfc2db037d0b7616d82dc85e70b6c179417185b605c2295c8f117c9147e4788a528a072c1c34544ff969e187220dcb6d1685041e20d810684d3152c134417596d6293a084c10902e9121e0848dce836f06dc24342dd85ba372a179c2f31b95052e0a58dca890f052c6e84171829605c2177c2ef21c105ae854816a85670acc850447d88fa4282143c287090d13f6143906682ef3f840bb447b9fc211ea27dcfdf08f513e67d78fc689ef3eb47e344f59f5e3f22005c00b1f2911d60058f9288cf11d47c941db88ce076a236c46708d91196232846c89e73b7c77a44f19dba3bd2277cedd1ded055e746815687f73a341fd4025804a39ca0e2c0251ce105d60ba81c4837306e40e242dd85ba36c20a5c14b1b610bce0a582f28913439487541a199d20682240cceb03410a7e675829e83bf077c240448783be41a2241c1df20c507760ee905e89030774832414b82963662084c14b02110b760a582dc85df433c177416ba16205aa159d075056511f683982b2850f405414341779fee05da23dcff502ed07b67f981ec88f33fc40f641eb9fde07aa23bcfed03d507a67f481e880173dbc00544759eda002a0b4cf6b02d111ce7b4816882cf3d9c0b344719eca059a0b2cf6302c911be7b0816482c73d740b141db9e6e076a236cf3503b5076679981d888d73cc40ec41d79e5e075a0e4cf2d03ad06ee79481c882b305640dd44699e4a06ea0acc1591e4d119e787846a88cb3c3423544639e1611b2230cf0908d9117e783846e88bb3c14237445b9e0611f222ccf0108f9115e22b8480836b3bf4240415982b206d222bceff02b3056477144559dce05660ac8eca8813056476741579d46055a1fdcea502ad06c675081b087bf3a7c0d841ad9d3a06b21ecce9b035906ae74c81aa87473a5c0d541a9874606a20d3ce93035105660ac81a687473a540acc1591cf10e1e73e815982b2397a1b9ce6302b3056472343039c9605660ac8e348603056471c41d59c2a07520e8ce1303a1073e18081ce834b383c0e7415982b20692180c1591c2107166f681c4838337ac0e042f99bd207020dfc2f9037d05ce6f281be82b305640b942f99bce05660ac8dc882e305646e6410982e204220dbc1b7021105660ac8dae85e736cc0acc1591b2d0b760ac8d9a8287050c1d142db89120e8a0fad0ef03e90b1e87881f48343335c0d0429f99b206820b5c29f02d705ac16342b386e60ace1c382b385e60ace83c83d8850f0a1c22c41df83be116a0eec1dd07bd0a1e15982da83bf077c16e41dd83ba0a1a159c2b32081077e0ef903e83bb077481e42b385660c020efc1df060507760ee82f88567407422e41dfa036117a0eed01907f5076e232845483b3119c23041d788d2118a0e4c47708e906ee23c82b2836b3bec23d415782ae115a0d8c1df08e106b60ee84728357076c24141a983b2121a0d3c409034f3a440eb41a59c1a07220b9cde30375052e0a581b482b305640d8414b829605ca0acc1a50359052e0ac814a834b06ac0d2cd51034b06a40d2cd15034d06860d281a1834233b2185c34106150ee61dc84ed93e22fda275c335180111064438bec887b10f45f4403b802a00ea1a2c78506890d463c2835086b70d6c5f4410f9892043a0cbcc9b032d02f605e8c0088731e8421c435595b211020bec17d18010cde19b8c0084ff05441aa4007800e09fa141c28317e1)) (q (ReplayFast.packedGroup 6 0x15ce4d48573933615ce2b984448ba701fc2e9c0d90279014e02985188ba32b642e8c5b7042d172e15b85cb91c2300a2e4c3350b932dec2e4c22b0541171e0a885c793de171e5ff85c78c1a16ba2e1c99b0b87267c28c45c19786300a2a9c9670aa7257c603448d8f4208b20cccfcd033325b47e5400f805a003e0cc800f801e30121adc48d06b5083e32387088307245c107417b82f6060e0c1813e830f24440c3432f96be0dea0e2c553065d00960068025838a009672d8025804a170672185c198ae3912084c58d021304246f045959fc616562ca8fe48b7f40dc2dfc3b9207116f684e85bd84aa426a006c00d0b7738c42ddc5431c651636689858d9a221962012ce5500490bde17b858d8b1a2fda2ccc0d5027915a632b870889870eec24842b386aa0ace2ab82b38a861fda0efc55103bf16645f741dd83be077615981dda0de077683881dda0d607762b481dc8427269c10944a79802129e11584a684ab130c12ac25518010bfe7bf82ff85fe3e02299cbf70a671964299c6470a6714cc2ddc2f517cd0a461488bee87df30041f7c3ef057505760ae8c028b6f130c2dbcadb18010d9e1b385b787ca11122d7c3b909230f9424845ad892a16ae1b885188b5312545fb45a79b8e169e3958dc48107300c041c0830ac916961c7870c8ac70adc2b144b7896e16960e5821a8b2321bc2c8458397de160e5ab84868a3b2ddc2c840638b061fe2029c05300c71474031c48b00c5015628c80558a36015625e8055896201522d1c86d04110da61b485a3898a146218ac4950629167e804859f86ee401a02ccbf700b3125402c455b966e1612195c32b0ab516767cc859d98f23e5a183cf7f060f0c1c7c0458b97da162a2cdc79b07ed166673b859983a639d22cbc1c3027d0b8e3d182e28b2b3f342cacc7f1f9516466018591828216461948591968a0e822c7caeb075916367bf858d92323e020c2c1851801162e229858b87ee162e43785899542162655381408447088c2c4c2890b13057c1ac4587811e161e2ba832c8b0b114c2c2c2470b0732cc3fd458186b204e2031c063027d15fe3fd857f99761fda2bbcee90aed0d3e2ba834f942e0d3e1a78bf88afb2d742becb530ab915ee1588c028af3266c2b9456f9dd215ba2bbc459037515d6513857597d215ce1f28bf88adf11642b6c1bb08dd15ae3d58be68ad3416c2b4ca3f20b9159612782708ac723bc60142518fa2158a073c0e704a1158e3e681408ac32454249455d9806156e1588bee8a9f153c5f845579592155e56982468aa713145fc40839152020e04188ae85ef3dfc17bc2f71f01154673b8551839a39d22a7c23f0a9f17dc20643cb8f7e0f2a0bec17d17f115365f4854d86b204d22a4c80f0a9320240a045438f4e2fb20fcc1f917ed0cbe5fc832f86d20cba299cbf70a670da419242eb85d607fa27ecec709fb21cc76444a5a14a12960bc90a288af3f3422bcfcb08af0d1422bc963180d0fc65f383f1811e0fc604683f187660fc648f8bf8849f28ec127405580aa04fa197cbf9065f022419743819b8e0e0607a8dc4868b3f341a2c96f1f950c867cc832186423e5a197c32f17f1004e0098bec8133026c04cc09909ad0c6e04d831b812e22ba128c07f04a107f65f381fd83fa0c6e65684a485b7091c3fa428588fe04fa021c44500871124021c0430419055621981948027130400940e1874e115a023c10704e1004e0238013802603865f480e1848203860aa80e197ce03860708285810a0a16142884a82ab011c0aacbff02ab004c0aac78502ab1e0c0aacbe902ab0f9c0aac24102ab0e7c0aacbf702ab17fc0aac64902ab05c40aac13302ab04bc0aac37702ab0dac0aacbf902ab24540aac28502ab20ac0aac82d02ab124c0aac15507250a1610d8285850a0b6e1fb82db90da2fba134c47f04d3122c09f4047808e09a65f4826987ce09a65ff82698bfe09a60098269864609a615d826997a209a613482db83460b6e219819484d31e0c134cbe904d30f9c134c78504d3099c134c39f17ed099e5558234837f2b2c0a041b9a0b606e6083905c835342940d4c31f2145011e3c180478f0a011e5f4804787ce011e5ff8047873e011e5fb80478026011e02381a9810a06a65f381a98c9205c2023c783008f2fa4023c3e7008f2ffc023c5ff008f004c023c785008f0c8c023c2bb008f0e7c023cbf7008f08dc023c22b008f0d44023c133008f0054023c047035308340d4c54b035312a40d4cc0303532f1c0d4c43303530e4c0d4c3f703530e040d4c3ad03532cdc0d4c86f03530c7c2904171811e05c60468171810a05c20cdcbf90287050c5f34171876605c648a8bf88287192418d4107948e150a082c1bf020b050c082c2f9020b0744082ce3b020b05c4082c1a5020b3994082c373020b0e8c082c1b9020b0754082ce3d020b3944082ce6b020b0034082c1c5020b395c082ce6d020b055c082ce87020b0f7c082c4f3020b0b6c082ce83020b0f64082cedb020b3b5c082c1a9020b3bc4082ceed020b3ba4082c46d020b118c082c45f020b1024082c467020b11ac082c1c9020b06ec082c4f7020b11cc082c471020b11bc082cf8f020b3e2c082cf89020b3ea4082cfa5020b3e84082cfc3020b3efc082cfbb020b11ec082cfdd020b3f6427e4029825a00a610680298816112a009c4c10027) (ReplayFast.packedGroup 6 0x2ce406fc86f01bf21b406fc89101bf225406fc89b01bf0e3c06fcbef01bf0a6406fc40d01bf0dbc06fc2b101bf1fdc06fcc0301bf0f2406fcaab01bf0efc06fcb5501bf146c06fcaff01bf0e8406fc4db01bf2e0406fca4101bf291406fc0df030b08bc0c2c3c5030b12e40c2c0710309084e32b8708830b0f2c0c2cc07030b028c3fd40758cae01d64f7807594d21c2202dc37b00b7133c02dc57d00b72cdc123404186ee01065f68041854e01061f380418c1201060a880418082080a013cc01004f182401340418cae01064f7804194d21c22013cc01004f0f9c013c2a7004f009c020c3350083130415d402797da009e600802788720e4a010c37700430104010c15300431e0c010cbe900430084013cc01004f1824013c2a7004f0f9c013c20317d900865ff8021808200865f480218f0600863b780218f020086482802182a60086480802186ee008630780218042009e601802785be009e013805b80b601d611f807580ea061610981858a8606165f68185887e061610181858f4606163d281858f36061621c81858962061625e81858aea06160c5818597ce06160c2821596a60856042821597de08560a08215844208560b0859684270ddc109cbe90427183c109c027042701d4109cbed0427183c109cbe90427195c109c2030427062c109c5d504272d4c109cb370427091c109420397d2080e32b8203825e160203ac23f00eb095403acbed00eb146403ac43f046d016e307805b97d2016e1bb805b80b601d6572807597f201d61f28075811a04ba02dc60f00b7009c02dcbe900b70ddc02dc05b00eb08dc03ac20300eb04bc03ac57500eb0f9403acbf900eb265403ac075042b0f2c10ac657042501d65fc80758cea01d641a807580ea0f12109c2610ff5080e1018213842a146202dc7a117d9009e0138be880430b7c010c0410043183c010cbe90043054c010c021004f15e410940218042009e1bb80278082009e3c180278c1e009e0a980278bc6009e5f48027920a009e48080278cae009e5f680278f42009e11b802787ee009e2c08027825e009e1f280278786009e5fc802795ca009e0c580278616009e11f80278a32009e16a802783ee009e436802680430104010c7830043183c010c153004323ec010c90500432404010c23f00430ddc010c5e300432fa4010c65700432fb4010c58100430ecc010c12f00430f94010c3d700430f0c010c11300432fe4010c4690043008402dccc700b72f9c02dc05300b71e8c02dc18b00b708dc02dc3f700b70c2c02dc51b00b7146402dc86d00b70a3402dc05b07d313641f4c4bd07d3165c5f743b38cae0ece5f483b38b020ece1bb83b38bc60ece19683b387ca0ece5fc83b3998e0ece02983b382720ece1f483b385ca1c32029c97700a72b9c029c053076710fc1d94581810a16065f385818f4605c21f4c3e107d317541f4c35907d32ce41f4c581071d0b964f882e58bca0b9622282e5815e0b961f085ae80830104172c90305cb0b941f4cbd307d32f1c1f4cbff07d3300c1f4c2df07d32fa41f445e593e217961a685e5888a179600183c287d308fc1f4cbed07d1177e2ef81388bc70e9c2f0c407088d16be4f885af869a16be22385af880e16be1ac858197de1606436822487d318341f4c15107d30ddc1f4c65707d31c441f4c70907d31b441f4c6d307d327c41f4c94f07d3171c1f4c34d07d3111c1f4cbf907d310441f4c99d07d326541f4c26107d32fe41f4ca0f07d31fcc1f4c7f507d31e941f4c43f07d30f2c1f4c24707d309541f4c96707d32d6c1f4c3c507d301bc263435d88fe146a1a1c6d3180d0b9660082e585ca0d0e0a88be885cb0ddc172c65705cb1c24172cbff05cb27c4172ccc905cb1804172c44505cb0f9c5f4404197da0106173804186ee010632b804185be0106172804185d201061a18041908a010642b80418e220106384804197fe01065f4804193e201066648041929e01064f680418b5e01061308041888e0106222804197f20106020835d87c20d761f4835d87ce0d764ca835d98020d761ae858184aa1606566858195be160621f849b848e1fda1aec38f06bb2fe41aec6d306bb1b5c1aecc0706bb259c1aecc0106bb0dec1aec49b06bb0f141aecb5f06bb2d541aecbe706bb023c1aecbef06bb300c1aec40706bb11a42c0405386ba014e029821a8687195c1a1c70906872ffc1a1c94f068709841a1c343121d177e1f083588bbb297422245bf91c2300a2dec53b180512ee28d84bb8a3212ee25d82c481e3279c078c9ed01e301fc078c5d301e30d34078c0f106f516ee0448be68b1b030c2c6c21b0b1b00c4029453584aa146224dcbf909371b5c24dc6d309370e3c24dcc070937283c24dc6710937259c1e24317897e126a182cc01060b0c5c18243fb87fe112a0eec5bf03bb16f40ee43018b7a0c062df8534820b16ec082c5bf020b1634082c5bd0209055e2dd81578b1a0c02012c02502ad0bce01283fa829716340a541b78b1a06da16ec58d05b907562c682f2834b16ec0d2410982120752297c58d0a5d05662dd81598b1a0562143c5bf050d0c0e2dd830288fb16f423e44838b7e120a0e7c58d039f16ec0e745db8b7638ea2ecc5bb1c7900360068e568a27003472a431387ca0c4e18985d48a0f144c283c507045915ce4d385728bab0fa42eac3e7099d)))) (q (q (ReplayFast.packedGroup 6 0x2e005802193e200862b98021847e0086151802186ee008603a8021888a00861f2802197f200864a28021804e00865f680218cae00862c080218042010657280528043195c010cbed00431604010cee100430544010ce0900430424010c5d900430034010c00b004327c4010c573004308fc010c02100830a8c020c36f0083396c020ce6d0083096c020c3cd00833944020ce6900833a24020c2f3008336b4020c3cf008306dc020cde100830be4020c1d10083176c020ce4d00833994020ce85008306c4020c4f300833be4020c40d0083158c020c377008301d4020c44500830f94020cbf900830f5c020c027008315d4020c95100833ec4020c94500833e04020c94300833e64020c4470083253c020c04100bb3d6402ec07100bb0f1402ec0a300bb3a3c02ec3d900bb3b6c02ecef100bb118402ec1db00bb119c02ec4f700bb03c402ec54300bb1e8c02ec7a500bb1e6c02ec1e900bb0e3402ec49f00bb2f9c02ec1df00bb39fc02ec3a300bb3b5c02eceed00bb117402ec1d900bb11cc02ecf8f00bb3ea402ec28500bb3b2402eced100bb3ba402ec45900bb075c02ec47100bb3e2c02ec05d0407300c101c5e3040711a4101c2e5027101762b1805d847e0176865805d83ea017686d805d8bae01762c1805d8912017613d805d838601760e6805d85de0176790805d8ada0172078cbed01e3195c078c7f701e30a9c078c24701e32594078c2b90699028e5f680a38cae028e3d080a38fee028e15c80a3854e028e1a680a392ca091a038c00b00e30084038c36f00e3253c038cbed00e3195c038c07101471e84051c82b0fe501c61bb807180ea01c60a88071801601c64f88071888a01c61f2807197f201c64b980718cae01c65f680718b0201c615180718ae601c6010807184b601c611f8071881a01c62b1807186de01c64ca8071933a01c601380718aea01c62238071928a01c64a78071808201c603880a380de028e04880a38796028e3fb80a38a86028e3d180a38f4a028e0f480a3850a028e1c680a3893e028e21280a38962028e45880a3915e028e26880a38d1e028e07880a3855a028e59d80a38a56028e25480a397b6028e23f80a38b2e160a048c6d30123024438840718cae01c65f680718b0201c603880a380b6028e0518203912a080e4388203912e080e1428203869a080e17082038726080e15382039806080e5b78203848e080e52282148147158c051c23f01470a8c051cbed01470fdc051c4d10147150c051c7a5014707a4051cb6f01470e34051c49f0147091c051c4b101470b04051c31101470dfc051c1c30147300c051c4b9014704fc051caff06b901c632b807197da01c62c080718ac601c611f8071854601c64f880718fee01c63fa80718a8601c60f48071871a01c624f8071896201c61428071916201c610180718dae01c6051807180e20d0a142c87d050b21b4142c871050b12ac142cbef050b0d34142cb550af5080e5f68203915e080e268820389d2080e15682039676080e0e18203850a12a20eec7f703bb22541fb407d8f7e01f63e0807d86a6091a005c23f001701d4005c02700172fb4005c02100170ddc005c6570017002c03ec07d03bb09540eec51903bb0f240eec49703bb07a40eec1dd0fed07a6151843e83bb05440eec55f03bb12440eecbf903bb2b340eecadf048d01f6590807d8b6e01f6151807d887e01f61b78266801707d4005c07500170544005ce0900170424005c5d900170034005c0410017436c005c02700172fb4005cee100170084005cf5900170ddc005cdad001701f4005c54300171e84005c7a300171e94005c79b00173a3c005cbe700170a8c005c08500171234005c40d00170dbc005c2210017096c005c5630017396c005cef9001739b4005c3cd00170f3c005c02500173944005c1b7001739a4005ce8900170f7c005c4f300170b7c005c381001713f4005c27b00171544005c2b10017070c005c1cd0017052c005ced900173c84005ce830017432c005cc0300171224005c1c100173bc4005c46500170f64005c2ef00170744005c46100173b54005c5db001711ac005ceed00173934005c47300171174005ce650017002c0eec1c903bb39fc0eec47103bb0e8c0eecf9103bb3b440eecee903bb11640eec1bb03bb11bc0eecf8d03bb3eac0eec4f503bb01740eec579040501760d4805d85460176042805d8442017602e81dd86ee077680381dda15a077626281dd893e07760b581dd97f207767f181dd827e077609381dd82c2077623f81dd9f1207760a081dd8a36077602a81dd9f4e07762be81dd863e077602b81dd9f8a077625c81dd9f2e077623d81dd92e207764b681dd9f4207767e581dd9f8207767ed81dd9fae077623c81dd88ee077680881dda01e077614381dd83ba07a680681e983d20cd67e983359f760cd67d88335876a0cd62548335967612aa16fc2a305bf009c16fcbed05bf2fbc16fc86d05bf127c16fc1d305bf135c16fcb5d05bf2d7c16fc24705bf061416fc38f05bf2ce42684213a15a084e165816a80fb008403ec02700fb01d403ec21300fb01f416fc6570e190a9e55482a7966e12b2146cf99051b24c47cb4215941e08564b284c6830b21b445840df855a136a03ec09300fb01f406fc37701bf1b5c06fc15101bf2fb406fc65701bf0e4c06fc3f701bf) (q (ReplayFast.packedGroup 6 0x8e32b802398e2008e59b80239672008e2ab8023848e008e1c7802396b6008e0a88023859e008e5fc802392ca008e1bc80238716008e2578023878a008e48b8023804605d60ee817580ee05d621c837a80ef01e403bcbd100ef2f0c03bcbcf00ef300c03bc78700ef1e2c03bc78900ef140c03bc17500ef109403bc077062301bc188c21506231044526402397ce008e32b802397d2008e0a8802397da008e59b8023848e008e59c8023871e008e5ad8023800a008e2ab80238bb2008e1518023913e008e44a80238502008e55580238622008e0c580239786008e384802397ce008e5f480238546008e1dc802383ba008e2a180238bca008e23480238786008e01181388bcb300c2f2c5390bcb141c2544311800a0c465f483118cae0c4621e8311865a0c463848311844a0c4607a8311818e0c4605f831193de0c460148214859f0004167c261059f2aac167c657059f0b3c188c7d303b90b3e5f482cf97da0b3e13082cf8bb20b3e04682cf85460b3e55582cf846a0b3e2a185ac80030984000caab0003195c000cc7100031fd4000c24100032164000c001059f158c167c0ef17d1000613080018cae000655580018fea000642c800184820006638800180020b3e5f480ef854603be0a8840c8003096c000cbed00030984000c2630003195c000caab00031fdc000c87d000322bc000c5d900030b3c000c2d300030004077cc0101df2fb4077c7a301df2f9c077c54301df2fa4077c085061d00065f680018cae000655580018fee00063d1800197ce000643e80018f4a00062a180018fea000642e8001908e000612080018dae000636980018db600062ec8001967200061c7800197d20006005800183d2000604280018566000611080018aba00062f28001978600065898001980600061588001862200065f7800189ae000607380018e5a000607780018a9200066038001820600022aecb5f0abb2d542ae45e5844217962f085e5858217962a085e58ba61796264837a8bc308842f0c2770bc310f42f0c30f0bc30f4c1bd45db8fee176e43e88b086730ce42edc2a317d10ce6130833997da0ce62ec833995560ce619c85db97ce176e04485db846a176e2a185ac8997132c11345d99556176642785d98f4208d22ebd0090baf0ddc80345cb97e2172e46b84e48af715ec2064119899e046608c83628b9330042e4c3630b93333411845bd9f4216f623b85bd9f823f5a195c2b5065513ae60084eb97a6133a1d4c853121d0a0614084ea845708ac1d4c5670581071e0e3813e806b0ea4224402d806a00b660b802c8b6f171429143b786e20ede1db85b78c0616de1f3844485d7054c175c24105d511262f58449880e112a16cc60307210ade15b82d991de300a13ac27518010b5e16b82d984820b662e58194829f054c0a7c2d909cd051e5e98147942e0dea0a2c14f17ed038e0718145828e05121d8c14d07630ec4224c3c308930ea42f043b188920ec622283b187620d7a061c08d018516be1da85af8cae2fda25dc4bb0b5f0b142d7cc830a4111460a884508b5b08fc061459f9806167e138859f99a6136a2cbc3930b2f0c8c2cbc28118010f4e1e98be88b070e3c387457597a607fa2b6cfb30adb16747d844bf980212fe25f83ee8ad709542b5cb77094d14ce60085338b9214ce64284a684132d74104cb57041316f4104453186160cea295c32904ad04ae09583c48a27158c206433798020cde304833689e73004279c01309e73004279cbe909e71824279c3e705410afe15f8bfe80b7016c600400d801a39ba1f9c5131cd9042608485d887a715d41e9c3f31801054e3c2815382a62fc207ec0fd07a503860708bfe898f10745f644ad8cae14ca1f8c08507e10a9e3d282a6842b2d6c10a449990e60a4a157c2af081912365f7848d856212362b38292890722542bf41bf95aa06fa0f6cfbb03db3ef40f6c1ed1f65011e023844a88fb098c5ff40cd91ae033643680cc88ab182c2d6444d889a2fc2153cadf054f244c1534273947209ca226c85903fd102e3058498824f0174093c12717f1088e5f48223853a088a201cbf10807235c27343fd97e20ff647084e687d3022410e434397da0d0e06083438ad60e4a143c28717d107b67d881ed8b3a11520f5cfd903d707b40f5c1eb06850f4e0a083d3812e0f4e04d88b087670d7c10542858bc60a161e18285850a0ece22483b387fe08320a2c40f0289020604083fc86df0e3c455414f829e0dbe66384a086bb2fa41aec08d0a610d0e10983438b3e0d0e8078052866b300419acae501ef283c1bd40ed81da03da197c1ed065f014c197d00f03d711dc0f5c1eb065f16547e9430786e2111a17bc8d705cb0e3c45842df98020b7e507832e850f04dc143cc4906590a16226828599221112128cc61106908f6205823d880608f6083823d800604b2101c4c5047907461b881d1876e111204bc0fd012f025c0a040cd915e033606688b081e32fa4078c32d01e304e4078c3ed06b1006e5f3801b8902006e00d829e814707442ed40759cee01d64018e7480a74044029c28700a7120c02940598c8e016632b805980b22f9a038c3d300e30ffc224405d860e017617b8be680a741bc23e40419c8a01061288e42804f3b54013c471004f3bb4013c45d0391008618f84da8017002c010c60f17fd002e5ff800b82a2) (ReplayFast.packedGroup 6 0x1604048c091012b150c04ac79b012b10e404ac38d012b127c04ac4d1012b21b404acbef012b12ac04ac227012b2d6c198409197f202465f6809189aa02464378091912a02463fb8077928e01de1df806f92ca12ba014cbed00533004014c4390725008e5f6802384aa008e00a80238726008e12a80238502008e5bf8336802b08fc0f4400197d20006000801584c20056131801597da00566388015802a008e0118029980200a621c839280470f4c011c20700472f9c011c42700472fb4011c5d900472aac011c65700472fa4011c2a30047002c011c08500470544011c0290047008c037c13300df0cb4037c44100df0e4c037c0c700df21b4037c54300df2fbc037c22300df01bc03bcc0300ef105c03bcb3500ef08fc03bc85900ef043c0774029978600a66018029979e00a61e98029840e00a65f38029854600a60a8806e802b000400ac261002b098c00ac207002b2f9c00ac427002b2fb400acaab002b195c00acc71002b2fa400ac2a3002b01dc00ac091002b054400ac023002b0054014cbd100532f3c014c06f00530f94014c3e700532fe4014c4ab00530a9c014c029012b0d3404ac187012b0e3c386406f97d201be042806f812a2fb200ac657002b2aac00acbe9002b0a8c00ac023002b054400ac06f002b081c00acbe7002b021400acb9b002b133c00ac30b002b027400ac2b1002b0f9c00ac32d002b04cc00ac01502eb031c096c0f3025b0d7c096c12d01ab14e410540919802024613080918002024603b809180de0246103809197ce0246048809d97da02765f4809d97de0276436809d8872134a048cc010123159c048c2b101232fa4048c08501230a8c048cc7101230544048c3e701230cb4048c13301230c14048c0150123031c048c555076501be5f4806f812201be0378c00812b0cb404ac133012b110404ac015012b031c04ac86d012b116c04ac0f317dd024615180919556024632b809080ef2fa403bc2a300ef2aac03bc65700ef300c03bc07701232f0c048c06f0123133c011c5570047008c159407797d201de600806f97da01be21c839280532d6c014c55d0053091c014c40d004709043fa400180460006140800198e200065f48001854600060008029813a3002000c2610003098c000cbed00031764000c023000331c4000c00100532cdc014cb39005300a4037c65700df2fa4037c15100df2fb4037c2a300df099c037c57f00df0ae4037c24100df2164037c24700df1034037c56300df15f4037c70d00df0fdc037c3b900df27bc037c89700df0b84037c3e500df300c037c59f00df041c225402997d200a60468029854600a62a185ac80470984011c2630047096c011cc7100472fb4011c0010047008c014caab0053195c014cbf90053266c014c02900df2cdc037cad700df2fa4037c15100df01bc03bc23500ef1fd403bc54300ef21f403bc24700ef160403bc077012308fc048c2a301232aac048c40d012307a4048cbd101231304048cb35012304741bd407797da01de13080778bb201de5f48077854601de16880778ac601de2be8077844201de1bf807789ae01de15880778b821782037c65700df2fa4037c15100df2fb4037c5d900df0a8c037cb3700df2fe4037caab00df0904037c85900df2174037c40d00df158c037c5db00df1f4c037c24700df0ae4037c06f00ef1c4403bc70d00ef024403bc09500ef08541a6406f97da01be59b806f848e01be3dd806f8cae01be5fc806f95ae01be4cd806f80fa01be1bc806f878a01be15c806f8ac601be5f4806f82a201be5f6806f8e2201be386806f87ee01be4f3806f869a01be44b806f80ee01be170806f867a095a014c28100533004014c2a5005300a4037c4c1057500a6600802987ce2fa2011c263004731c4011c0010047008c014c3d30053195c014c71100531c34014c15300530ee4014c9ef00530dac222402397d2008e5fc802387a6008e5f680238cae008e151802382a2008e2c080238e1a008e1dc802393de008e19680238266008e2258023802a008e0118029808a00a6507802996f200a65c08029869a00a615c80298f4600a65f38029818e00a6014806f88b601be601806f882e0df2011c3d300470a8c011c28100473004011c4c105750006140800198e2000636d80018002008e4528023912a008e44f8023804601be1e9806f816a01be2e9806f871e01be06a806f81a201be2cf806f80de05d65fc8175941e05d6600817584560c12037c26100df0004037caab00df195c037c33900df1f4c0ee402384c2008e131802397d2008e005802397da008e15180238002008e140802398e2008e011806f980201be037809d899a0fba037cbe900df1f0c037c7bb00df2fe4037c1bf00df3004037c5d900df0a8c037c89f00df2254037c6d700df1b4c037c28100df10e4037c26700df0904037c85900df2174037c0ef00df0274037c07d00df01bc1c2409d97f20276369809d81f6027659e809d895e02761c7809d92ce02764af83ca80df1f0c037c7bb00df2fe4037c1bf00df1efc037c24700df01f4037c09d00df01bc1e2409d98020276260809d87f2027625384b880df0274037c32900df2bb4037c11d00df300c037cc0700df0ac4037c06f09c5008e130802384c6008e5f480238016008e00080238da6008e36d802397da008e2ec80239556))) (q (q (ReplayFast.packedGroup 6 0x2d615c80b5815602d614080b58cae02d65f680b587a602d605a819f87ee067e087819f90da067e507819f817a2fba055cbed015702ac0cfcbf9033f01e41c940ab884e02ae32b80ab97da02ae1c980ab887202ae00a80ab980202ae12a80ab899e02ae50780ab943e043a054c0a9015702ac0874191980206462b1819180b606462ae82e482f305040bccb45180503ee18b80fb879203ee2af80fb83ba03ee1f180fb82a61c42007c00f17d102765f6809d8f3610d2048c4c501230dac2c6401d8902007600e829e80f3131400a40298e662fba013c15d004f14dc60140238a7212a2010c3bf0935003e11f800f8046003e131800f84c2003e0a8800f8016003e000800f97da003e12d800f98e2003e014800f920a003e007802190da00865f780218532008620680218042009e60080278872009e1c980279802009e5f6802790da009e5f7802790de009e43880278cae009e1408027897e009e5fc8027804e01e60598079816e01e605a80798e1a01e62498079895e01e636980798dae01e644a807983ba01e6047807980f202463fd8091877e02461a9809190820246122809184f20e42013c281004f12fc013c657004f043c013c02701230f4c048c0d301230a84048c27d072d009e1408027897e009e600802794d6009e1f3802797b2009e150802797be009e13e80278836009e0cf802781f6009e2498027811e04ca010c2610043098c010c25b004331c4010c0010043008c010c02900432414010cf590043049c010cef900432fb4010c4fd00433b84010ce5b00430f34010c3f30043195c010c15100433824010c10900433944010ce6900433a24010c2f3004313c4010c00f004321b4010cf2100431194010c467004336b4010c3cf004306dc010cbef00430e04010c14b00430704010c0a300433934010ce6500433a14010c1b100433b64010cef100431184010c46b004311cc010cf8f004305e4010ced500433bb4010c45d00430724010c47100433e2c010cfab004313d4010c175004307d4010c29900431034010c2b100431224010cc0300430244010c86f004321c4010c00b004342b4010cbc500433354010d0cb004341ac010c09d00430e4c010cb3700432ce4010cb8100432e0c010c1a9004306e4010d0db00430bbc010c16b0043043c010c0270043171c010c36b00431244010c70d004308bc010c55f00430ebc010c89b004308f4010c0210a35009e2eb802797f2009e7f180278a7a009e01381919fae064623b8191a01e064623d81919fb6064623c805282f306b40bcc5511cfd05d67d581759f8605d67e281759f6205d62ce8fa4804f2fe4013ce5b004f0f34013c109004f3944013ce69004f36b4013c3cf004f06dc013c1c1004f028c013ce4d004f3994013ce85004f2fb4013c4fd004f195c013cee1004f049c013c175004f1fdc013c1dd004f091c013c70d004f2594013c4af004f2524013c93f004d05d65fc8175821205d672881759cd205d67428175824e05d61df817592ca05d62578175928205d64a580279bc2009e7cc80279f62009e0b980279f7e009e18180279f4a009e1b980279f16009e0d68026821f0d342d240ef87ca0d7204ec86d013b2fbc04ec299013b195c04ec151013b150c04ec7a1013b10e404ec87d013b12ac04ec581013b0f4c04ac221012b09dc099400f8052003e482800f9eb2003e5f6800f89fa003e770800f9cb6003e1e6800f87e6003e32b800f82a2003e704800f8212003e728800f9cd2003e744800f85e6003e278800f8016003e856800f9b5a003e1e7800f836e003e0fa800f9df2003e093800f89a2003e1fb800f8502003e2a1800f8f4a003e3d0800f83d2003e21c800fa196003e747800f897a003e600800fa1b6003e151800f8b02003e077800f87be003e0ef800f96de003e048800f8442003e76c800f9d06003e2a0800f844e003e0e1800f9de2003e1ec800f8702003e158800f84f6003e23f800f894a003e230800f9daa003e0a5800f9806003e244800f9e42003e0ed800f9dda003e0e0800f85de003e235800f88ce003e22e800f8146003e0b5800f88e6003e0e4800f9c9a003e7c7800f88e2003e732800f9f16003e73f800f9f56003e1d1800f89ea003e768800f9dd2003e22c800f8376003e237800f9f12003e00780958e1a02564568095877201de15684a8801f175c007c439001f3004007cbc5001f41ac007c1e9001f1314007cfe3001f2fe4007cb39001f1b44007c38f001f06e4007c53d001f003c03bc30100ef0ed47d840298cae00a60a88029801600a638880298e1200a63688029877200a62e38029869a00a60148077850201de03b809598020256260833680ef2fe403bcbed00ef2e0403bc00f00ef0fdc03bc1dd00ef21bc03b400f96de003e5c0800f966e003e140800f800a003e5fc800f8a86003e3d1800f8f36003e3d0800f83d2003e43e800f97ce003e25e800f810a003e151800f871a003e048800f8a82003e113800f839a003e0b0800f8282003e4b2800f8972003e257800f922e003a048c8fd0a25003e151800f97ce003e042800f837a003e0e1800f844e003e0bc800f88fe003e28d800f8952003e1b2800f86ea003e29b800f8a7e003e601800f88d2003e5e3800f855e003a014cbf900532fb4014c02901230644048c2a70123283c048c2a30123) (ReplayFast.packedGroup 6 0xc066008301978e0c065ab85c885ff300417fc3d305ff175417fccd5095505760ae82ff8a6e04fa17ec46f04890bce63a84b28173212c05c4131826204e2172c22705cb0b84172c17f071904c6626813085c3089c170c13f05c312c410d42cf80523712159c387034d00b60168be6855f0954157cae5055f1484157c405055f021410b41ed97fe07b63068bf081a32d540684157848e1ff2068c13d01a30e3c068cb471159017602e80d081f701740f640a381f6028a082c0fb020b0174082c5d7020902f605e815781f6055a0b9c0fb02e50a8602e847482b302f40acc0fb02b1059602e8164839f03ec0e7427d80ba119a0d3c0bd034d0096012827d817a13c213dc0bd04f700942774279817a3b42122c05d1f1100360068e86821304247294235801a3a22117c0bd1da908ae05e8ed8844701747c5421380ba3e3a105c1091ca1008e1d580228053371c014c381005107ae29b81eb890a12a20eec52703bb123c0eec2fd03bb13240eec1890591073612382f6825b300c096c0eb0259071e2ef832c82ab05545f840538bae014e7d580539f4e014e7e280539fb6014e23c805382ee014e02981c78602071e80781c78ada16f20e2c257027906e67d081b99f76049e2eb8126833f0ed40cfc3b90941064e1bb819387a617720c8c109032303ec0c8c0bd032301740c8c5d7032339440c8ce6903233a0c0c8c3d903233b540c8ceed032311740c8c1b703230be40c8c0a3032339340c8ce65032339fc0c8c3a303233b440c8cee9032311640c8c1d7032311c40c8cf8b03232fbc0c8cf2103230e040c8c1bb0323052c0c8c46f032305cc0c8cf8903230c0c0c8cfa703230e1c0c8cfbf0323069c0c8cfdd032306d40c8c1770323058c0c8c16503233eec093cfd9065d048e52d870880eb01d4091c3c3070501d62038394804b0034012c123004b049c012cbef004b009403ac0751d1d049e00681278aa2048a006c109001b0034093ce51079902f627e8bec80bb049c02ecbf700bb017405ec0bd17f1048e74382f2823f2f4408fc8590401045e0a8811797e2045e4258200821f150c087c3e9021f0224087cc5f0459042608480fb9c1603ee0a98e0880570184015c1930057151401540d18bae03467d980d19f5603467e180d197ee03465f680d189fa034677080d189f6034618080d19f1203467ed80d188de034623c80d18376034602980d188b2034680780d19dd2034623b80d19da203467eb80d1874603467df80d19cfe03467d280d19cee034673a80d18642071a05ec39b017b0bfc5f34083847e020e04180bd8b2602f65f680bd97d202f621f8392816f191c05bc4830e19020e1c980839802020e1858083810602de5fb80b797da02de3d180b797ce02de05b80bd8b9202f611880bd86c602f612a80bd87a6106205bc083016f2ffc05bcc01016f0c2c05bc23f016f300405bcbf7016f02dc05ec4ab017b095405eccd108a902de5fb80b7999e02de1da80b787a602de1358be881570f4c055ca170389020e0008bfe80c7054420640279f7e009e7d080279fba009e7dd802782ee07aa007c21305dd00060008be880171254005c24b00170dc4005c4a9001717142234001854600065f6800197d20006005800197f2000603c80018002003e5f7800f90da0fda000c2610003098c000cc710003096c000c001001f003c013cbe9004f02ac013cbed004f0a04013c00b004f2fe4013c4bf004f2ce4013cb37004f01e4013c2b9004f171c013c657004f0544013c09d004f0fdc013c70d004f1c24013c10f004f0084013c89b004f2254013c891004f2d6c013c063004f0904013c901004f1034013c2b1004f020c013c271004f095c013c0fb004f0344013c11706f5002e131800b98e2002e12d800b801e002e5f4800b8156002e140800b8cae002e0a8800b97da002e00580278a86009e3d180278f36009e3d280278f42009e11f80278872009e00a802790fa009e5f380279802009e12a8027897a009e2c080279672009e1c68027816e009e0e18027844e009e0b0802788fe009e0a08027817a009e1bd80278682009e0c8802796a6009a05ec3d3017b285c05ec287017b038405ec43d017b031c1ac40b7980202de5f780b7816a02de16f80b78a8202de1c780b796ba02de123818480172fb4005c00b016f2fbc05bc86d07ed02d62b180b591ae1032059cc0101672d741bd400b84c2002e131800b98e2002e007800b97d2002e05a800b8156002e140800b8cae002e00580b382a202ce5f680b3813a02ce1fb80b3817a02ce05980b7967202de05b811f967a047e386811f8e12047e25f811f8042047e44d811f912a047e448811f89e6047e031811f8482047e206811f8562047e08f8123895e048e2b58123822e0e8208fc123023f047c1d040bd84c602f613080bd8cae02f615c80bd821e02f604e80bd801e02f65f480bd815602f65f680bd817a067e1f3819f9802067e59b819f8042067e566816d96b6062a05ec263017b098405ec657017b0ae405ec10f017b027405ecc71017b003c05ecbe9017b02d405ec0ab017b0a0405ec00b017b054405ecbed017b02f40b6cb3702db00840b6cacd02db25940b6cb5b02db0dec0b6c4c102db16c40b6c56702db300c0b6c3f502db00140b6c15102db03ac0b6c0f502db08540b6c10702db093c0b6c20d02d9)) (q (ReplayFast.packedGroup 6 0x11ce5e8847397fe11ce42c84738cae11ce2c08473800211ce09c8473865a11ce210847387c211ce1858471874611c62188471832a11c64718471825a2fba237c70f08df32c4388434f90e60fda07fc0ff0281061e50f818681d303a41bc41d187a607461a781d088cf22e4268442f90da134220ac085082b1054217cbed0b0110ae266837a884b2fe4212c6810ac1103e46b84e4825304a4207c40f03150df65ff837d858a0df61be813e85572f1c155442187ca10865fc842197a2108656b818a868b2aac21542298b6e113a02acbff00ab0ed402ac37100ab015425441b9959a06e656f802082ef2fdc0bbc17502ef05dc0dccfb103733e9c0dcc05303733efc0dcc34503733f740dc404d809a08a21f7c2550a410f7e096833a8057191c015cbe700570214015c02b02750f661618c0283db004c2d8400f801e07b21dec3bd03d90e9624481ec858b146c162c2c50a3108a62588228858f2d5c163c8db04e10b1625e82c483eb30040fac3d303eb10840fac3a503eb0c2c25941ed83ea07b60f682c683633a0c0d841099c9a04221e0c42517cd0be66f082f8868f145c1a3c50d068d09e63c18278801f003c60142f38a720bce2dc829085b7021416dc2bd0445008e0118bfe856f162416d42458562091615b82458afa09162c78c02846b300c11acc01046b0b1411ac4bb046b146c11ac521046b2fe411ac255046b051c11ac30b046b10bc25a405f9806017e162805f85e6017a117cbf1045f212c141422b878213b2111c227071906c611a81b0801b00341174213846a08ba084c1091cd5082e0848e68834b082c734417382e606920acc159048905a60b4821282cf059c11141b1836208aa117c3df045506b60d6822e83830f6411740a38382028a15fc0f3057d002e0058bfe805700ac5f34209855a082216ec3ef17dd05762f7815c819f2f1416e40cb819e032a218c43117e110f620e8bec88772f3416e43b38766300217fc3e705fd02a605680a883d707ac5ff418793da061a1adc59717d9051e0a38c0085b30aa416c42bd897a0d6a09bc13717d104c60988be881c70af4071414f91c6053a21ac2810a6510c646b8194884b191c3fd4279878a09e6384827993d60e3a0d5c1ab04f1106e1e2841b913e1fea208cbef08232d742a0432f9cca0cba1c5c30b071503de5aa80f6881f095410b440588d6101617c83fb88e6084a1e2c70d078b32e438842dd8f060b72181c30b05210596181816485bb238448740299b8a00a62d3802883ab0e541c3406785ba019e03381d482ef11ec0bbc177078b16547ed432f865e014a0f6c5f903db07b460142ab85562fc21d1c2ab17e105965f781659e3e059619b816583760592197c245065f39fc1974303878a116217cc00d05f30f7c17cc22b05f33bc417cc02505f3118417cc1db05f309f417cc20b05f314bc17cc2f90607028c181ce4d060739ac181ce8306070f64181c22f06073bb4181c45d06070724181c4710607088c181cfab060713d4181ce65060739fc181c3a3060709e4181cee906071164181c1bb060711bc181c24506073e9c181c05306073f14181c0fb0607058c181c1b50607069c181c38706070c0c1fdc17307f7052c1fdcd9307f736541fdc6e307f71b9422b4365801a0d961ef836584560d967788365804a0d96230836583b60d9613e8365879a0d9610583659cd60d96741836587b20d9611783659dda0d9622e836583920d96238836584460d967d5836589ea0d9672d83658ff60d9673283658f820d963df83659cfe0d9622b836587460d961b2805287f32b341fccadf02810fd65f883f5909606521f9c15b0a9904de09a8137984e04da1adc18906b507b630381ed980207b65e381ec87df089c1f7c13f07df15c414942b382e60aca1f4c2f901450f8e60083e395ae0c5a1e5c9150797283c1e5c4af079703a41bd43c586223ba21dfc8e118050db6601836d849e0db21dbcbf1076f238427343b395ca051a1b6cc0306db0db41d9c4dd07672d541d5cb4702790e861eb83fa8737021414f4157877e055a065c14d0197103c065c0cb07370f0c22542b386060ace15981b4872f028c1cbc2f91bc10e560b9830284e7229c77c40d584e603521c8c2410723216420640d5980603562b380d4871709541bd438597e20e163c18385979a0ff218ecbf1063b1e0c18e433186622fc2161cbf105872f1c16140918c1602421c1c5af095905961c3816588de05960d38165848a05960da81659f4e05960b1816486ff154c1e2436584f20d962b78244859709040ff429f82fe0a7e0e1838c82cb3f1407d4127829a0eda00bc4e1002f0d94291401197ce004614f8011890200460088017802e301207dc16501f73f0407dc0fb024f3f74093401d803a2f9a013cbf7004f05d4013d0ad004f0b2c013c16b004f3e9c013c053004f009c1bf412782ee049a014c02902790dfe29e813c86fb14dc1bec43b095104564568115822a061219acc01066b2d5419a400f801e0ef21bac24106eb10c429a4341898a102a19cc4710445080e1b58202866f39dc19bc5491ce906e65fb81b99f6206e608d81b886631e0c2ba432f87460cbe237832f84f215da146c26517fd009e5fb80279f62009e14680268643371c190c0ed1b8906e67df81b8862f300418bca1709d50c461d18278860b2fbc182c8d7090d) (ReplayFast.packedGroup 6 0xa54234403797a200de42c8037806e010e471804385aa065201bc03700872164021cbed008700ec021cb370087162c021c3f70087010c04ac267012b2fdc04acbff012b2fbc04ac873012b0a7404ac09502271084089c3e102270c2c089cb5307bd02561cf8bfe8087182c5ff403797a200de01b804391c6010e0d18043832a216201cc1330073120401ccbe700730f4c01cc42100730f9401cc579007303a41c7403797da00de1fb8037812a00de15c803797de00de439803797fe00de14e8037808600de5fb803788e600de0cd8037822600de01c8037806e04ee1d3813b86b204ca01cc09f00732fbc01cc29d00732fb401cc8730073044c01cc03b00732ffc01cc261007321bc01ccb3900732cdc01cc28100732f4401cc5730073112c01cc2650073317401cc22d007312a401cc0e100730a4c01cc2910073072c01cc0c7007300e409dcbe70277192409dc0a9027704f409dc13b02f706bc0bdcc0302f714dc0bdc17b03cb089c0f2c21703cb0a2c0f2c4c903cb0f2c5fc41af855a06be2e681af91c214aa09dcbef0277070c09dcc5d0277090409dc1af0277079409dc3a302770b2409dcc03027714dc16e404397da010e5f7804387ee010e4398043853a010e01d804397fe010e04a80438502010e1da8043893a010e09d8043824a010e1008042824b2ffc092c3b5024b0a04092c3c3024908b6254822d97a208b6185822d877e08b62a5822d867a0eb209dcbef02770a7409dcbff0277044c1cf40958c162ffa021c29d0087071c021c47700870fcc021cbe70087191c1f8403b97fe00ee08f803b97a200ee189803b97de00ee14e803b840e00ee5f3803b810a00ee305803b8076010e2398043871204ea01dcbed00772f4401dc09f00772fbc01dc29d00770c4c01dc11f00770e4c01dc5430077081c01dcbe70077021401dc0950077182c01dc4d1007721cc01dc0bf00770d1401dc22d007700ec021c517008500ee5f7803b853a00ee19d803b8a2e00ea1a2cbed068b081c1a2cbe7068b2f441a2c09f068b2fbc1a2c29d068b0c4c1a2c11f068b0e4c1a2c543068b02141a2c095068b182c1a2c4d1068b21cc1a2c34507532fbc1d4c29d07530cec1d4c50b0075025616b809486cf02341b3c22106cf132c10b434586160d162c98230813f027c5ff430386ce2fe204fc60b013d044e2108113822614c2100c42104030f84181409f813e08065f682018f420e4a0cdc08f033702340cdc0850335027e5f6809f8f42027e04f843c82730ed409cc5af02730d145fb409f90a6027e5e8809f8402027e5e8809f90a6027e5f6809f8272027e130809f8bb2027e5fb809f813e0ea63c183a987520f1e3d083c785020f1e21b83c7884a0f1e5f383c7878e11e611b83c2884b191c20d43c797de0f1e23c8476813f2fb404fcbd1013f214c04fcad9013f0f1c04fc139013f098404fc7a1013f2fbc04fc281013f11e404fc5d9013f2fdc04fc367013f2fe404fc09f084b20d4212c681084b2f9c212c477084b1094243c3a9090f08dc1e1442597da1096429842584c210962ec842597ee10963d0842591f6109611b812582be04965f6812596720496140812580f60496254812581c204960118125855a04962108125980604965aa8248813f2fb404fc261013f049404fc425013f027c1fb4483852a120e05d81c688ef021418e413997da04e609c87a0863b0a540fb4139878e04e618e8139827211de5fb847786ce11de5fc847790a611de5e8847783fe11de0ca847797de11de140847788f211de56c847787ee11de0f7847788ee120e41a8483811e120e340848397ce120e14a8483890e120e11b83c3804616fa14ac3d7052b03cc09941ef97da07be5f781ef90e607be1b381ef97f207be47181ef893a07be25481ef91c207be60181ef874207be29c81ef83ee07be5f381ef8d0207be12881ef852a07be24c81ef81d607be1e1854a82732fb409cc31d0273214c09ccbd10273065409cc3c702732fbc09cc281027311e409ccad90273176409cc28d0273125c09cc4a90273238409ccc0302730e8409cc539027314dc09cc1f702732f9c09cc7ab0273192409cc171027307bc09cc1390907071c241c113073d07de042848283df2fb40f7c31d03df214c0f7cbd103df06540f7c28103df23840f7cc0303df0e840f7c8e303df07fc0f7cbef03df11e40f7cad903df0fdc0f7c89103df12040f7c70103df121c0f7cbe703df05c40f7c13903df071c0f7c35903df044c0f7c03903df152c0f7c49903df07bc0fbc1f709130b241134487810a120e23481c689030204240c70d0903071c240c64909010f1e42983c797a20f1e10083c797de0f1e1da83c797ee0f1e4f883c788f20f1e56c83c787760f1e1d383c7875e0f1e04083c786b204e21dfc4a9077f16d41df4125824a0f1e0c583c688ef2fb423bc46708ef0fdc23bc09f084b162423b413982721096099842587a610962bc842587ca10961eb8425884a12062348be688f72d4c601447997da11e63d08479853a11e61fb847990da2fba23bcb3708a5119e092846780d608ee0c5844481a7119c5f7408197ee02060478081811a0206042808197f202065f3808195ae02064cd80818c92020648a80818732020638680818926020611d8081894602060698081943e020223acb5f07b911ce5fb847397da))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c04fc4a9013f0fe404fc3b5013f040c0a2409982a602665fc809997da02661518099853a0266015809980f602661dc80998b5e02661d380998e1a026646b809990da02662188099883a02661c780998f4602660028099844a026616f809997ce0266234809986ea04da01dc845007500de1db8c02805700ac01bc393006f026401bcbed006f2f4401bc44d006f10e401bcbed006f2f4401bc44d006f00ac01bc037013f0f8c04fc07917f102663c18036812f0a7404bc08d012f12dc04bc06b024900ae08f802b806e00ae015809797fe025e130809797a2025e3c1844c8103085c040c4bd044501ae0bf806b831204fa021c87d0087223c3fc40398faa22aa015c859005700e4015cbef00570a74015cbed00572ffc015cb3900572cdc015c281005700dc015cbd100571e0c015c2830057243c015c26300570004015c2e900572fdc015c43b0057300c015c3b5005707ac015c49500570f0c015c02b00872794021c04300d70fdc035c58b00d71094035c2b900d721cc035cac900d72f9c035c42900d704f4035cb5b00d70dec035c48d00d70774113404397da010e04f80438072010e5f78043853a010e14080438a86010e3d1804385b62f9a015cbed00572f44015c03700572ce4015cbff005700e4015c78300572164015c90f00570ed4015cbef00570a74015c20f00571c3c015c7090057160c015cbe700572244015c00500572834015c06100570634015c3f7005711a4015ca6d0057150c015c0e500571084015403b91b2065201cc859007300dc01ccbd100731e0c01cc8d7121d00de5e88037806e00e601c803b91ae09fa01ccbff007300dc01ccbed007310bc01cc03b00730ed401ccbf700732fb401cc03700732f4401ccb37007300e4021c13900872164021c5af00872aac021c79b0087010c035c42100d715e4035cb7700d72d74035c19f00d703fc59a40438072010e42c8043806e010e5e880438862010e01d80438776010e1dc804397da010e09c8043876a010e0408043991e010e1518043825e010e285801480732fb401ccb39007300dc01cc03900872d74021cb5f0087010c035c3f700d70974035c2f700d7235c035c38f00d7045404b4043806e010e4368bec807300dc01ccbd10073097401cc261007310c401cc40300732c8c01ccbed007300ec01cc3b900730ed401ccc8f00730eec01cc0370073107401cc86d0073235c01cc42100732ce401ccb370073010c01cc08100732fdc01cc3af00730e9c01ccbd1007300e4035c3dd00d7135c035c09900d70fac035c13300d704dc035c2a900d70dec035c0d900d70e3c035c11500d71c34035c14100d71924035c06b017f2f9c05fc0bf050900e60408038812b0ab404ac53b012b22b404ac6db0491010e01b80439806010e46d80438076010e1da804397ee010a01cc359007300e4143404397a2010e42c80438002065201dc859007700dc01dcbed007700ec021c86d088100ee01b803b8076010e5e8804397da010e1408043966e010e59c804380860256218809590da0256151809587ee02563d1809597ce02560428095808a0256210809596ba02565af81cc808b1114022c44b008b04cc022c32d008b1444022c045012b038423440438502010e01b80438076010e03d80438a22010e22280438842010e5ab80439806010e29d80438616010e5e8804384b6010e0ca804391c6010e28082108077183c01dc5f107b100de08f8037806e00ee56b803b97f200ee1f2803b811a00ee5f7803b8076010e5ff8043853a010e1d38043875e010e1ac8132807700dc01dcad700772fe401dc491007700dc01dcbef00770a7401dc03b0087150c021c51506a900ee01b803b97fe00ee569803b959200ee5e8803b97da00ee2f8803b980600ee470803b872600ee1fb803b96ee164201bc11f006f2fb401bcbff006f2fbc01bc29d006f00dc01dc09500771e8c01dcbe7007700ec021c3b500870e9c021c473008500ee01b803b97da00ee089803b8f4600ee5f3803b8f3600ee42c803b97de00ee14e803b812a00ee01d80d197fe034659b80d197a20346068810197ee040623981018ae6040632b81019556040605f8101818e04063fa8101966a0406080811d882e04760a0811d9806047608e813b874204ee0c5845a81a3027c068c03701a32fb4068c7a301a32f9c068c08501a32fbc068c29d01a3141c068cbef01a300ec068c28101a32fb4068cb3701a300dc068c09501a304ec068c09f01a31e8c068cbe701a30a74068c87d01a3150c068cb3901a312a4068c0d102f7300c0bdc1eb05b504ee04f813b97da04ee3d1813b97ce04ee042813b853a04ee283807a80732fdc01cc29d0073010c01cc2950071049614e836681a30ab4068cbd101a32384068c31b01a322b4068c6d101a30e3c068c0d1024b06bc092c18b0895044e5f78113853a044e04a8113806e044e5f681138076044e5ff81138502044e3d1811397ce044e0428113822604966018125852a04960fb8125874e049629c812598ba12a2089c03702272fb4089c7a302272f9c089c7ed02272164089c09f02272fbc089c29d02270254089c543022700ec089cbff02272f44089c4170227125c089cb35022708e4089c0c302272fe4089c99b02272fdc089c39f02270494089c3d703ed02563058bfe80870a74021c0850087) (q (ReplayFast.packedGroup 6 0x2fb401fcb39007f2cdc01fc281007f023401fcbef007f436c01fc03f00eb045c03ac84b00eb1e8403acae500eb036403ac3f700eb12a403ac07b00eb0ab403ac07500fb300c03ec33500fb238403ec3a300fb0e3c03ec90f00fb08fc03ec00100fb22a403ec78100fb1dbc03ecbf700fb091c03ec07d01cf2d4c073c24d01cf119c25c407597da01d63d08075909601d608b8075853a01d61408075805601d607e8075874201d629c807587ea01d60fb8075911e0f0201fd0cb007f3a3c01fc075007f300c01fc3a5007f0bbc01fc03f01cf238413f403f97de00fe2a8803f853a00fe5f6803f967200fe59b803f850200fe1c0803f9e4200fe770803fa0d600fe015803fa15a00fe06c803f892200fe254803f80f600fe7f1803f855a00fe77c803f91c200fe04e803f835200fe0b5803f81ce00fe07f803f847e00fe000803f85aa00fe5fb803f86e200fe1cf803f80aa00fe125803f888e00fe1f0803f838600fe18f803f807e040e11e810386b2040e19f828e81ff003407fcef101ff118407fc46b01ff396c07fc3cd01ff069407fce8301ff070407fceed01ff117407fc1c901ff05a407fcdad01ff3d5c07fc2ab01ff211407fc85705f1039e82d80e7a0ba039e52280e7948e092206ccbed01b32fbc06cc0b301b32f9c06cc7a301b3039c1fb407597de01d614e807597da01d68658075850201d6015807581d601d607e807580ea036606c80ff85de03fe1fb80ff877a03fe43980ff81ce03fe25480ff8b9e03fe2e680ff85e603fe1f0844a81fb08fc07ec00101fb2fdc07ec3b5001503ae14e80eb850203ae01580eb82a603ae17580eb84fe03ae07580fd87ee03f644880fd88de03f638880fd97ee03f632380fd80aa03f61cd8be681d70a74075cbed01d7150c075c7a301d710fc075c21f01d72f9c075c4bd01d70e6c1be40759e4201d67708075804a01d65f780758aa201d67478075801a01d6778807588da01d67ab807584fa01d616680759cb601d65f68075967201d614080759b5a01d61c080758a5e01d68358075805601d606c807587ee01d6439807581ce01d62488075895201d603d80759fc601d677c8075879a01d64388075879e01d62308075834a01d60a5807588d601d67418075814601d61fd8075838201d672680759dda01d6732807588ba01d673f8075839201d61888075867201d677480759f5601d622c807589ea01d60dd807585fa01d6013807586e201d6005807580ea03ae22380eb85ae03ae07580fd8b6a0d2a073cbed01cf2fbc073c29d01cf2ce4073cb3701cf0ee4073c5af01cf0e9c073c3af01cf0ed4073c0b301cf1c34073c1fd01cf0d64073cbf701cf0284073c58101cf04cc073c02101cf06e4073c16d071d036614e80d997da036614080d98f4603665f380d98166036625480d98742036629c81f681670214059c29d01670e9c18e409990da026659c809996ba02665af8099871e026608a80fc811b2fb4046c08d01331e8421e409387aa024e3e9843c811b2fb4046c099011b0234049c3bb0127097c049c263012700ec049c4030127235c049c86d012710c4049c2410127215c049c0b301270a04049cb3701272ce4049c09301b312a406ccc0301b30ab406cc20901b30eb406cc8ad01b30b1c06cc10b01b3048406cc0e711a902ce5f680b390da1102049cbed012721b4049c8d7012700ac049c14d0127130c049cbf901270eec049c28101272cdc049c0d90127002c049c4a901272fdc049c2ad012714e4049c357012722b4049c10b01271f04049c09301672b34059c353016702cc07fc19301ff0e6424140e197da038621e80e18dea03863e98184811b0264046c02b011b0384046c08d01ff0f9407fc09101cb0bac1ae40e197da038604c80e197f2038607f80e191b603865ab80e18602038659c80e181ca038621e80e181c2040e0ca8103802a040e000810384aa040e5fb81038316040e1da826a81c32fb4070c86d01c30904070c7d301c310fc070c0e105ed03965f680e597f2039607f80e58602039659c80e585020392080cbed0203150c080c87d020310fc080c38d020312f42a040ff97da03fe07f810190da134207fcc0301ff2fe407fcbed01ff026407fc02b01ff0a0407fcb3901ff039407fc8d701ff10f407fc27f01ff03fc080c195020308fc080c00102032fdc080c3b5001503fe5f680ff8f4603fe5f380ff90da03fe01580ff848203fe3e980ff855e03fe16f82f681cb2fe4072cbed01cb0264072c25b01cb01ec072c3b901cb16bc072c70d01cb10c4072c43d01cb0e3c072c24101cb10fc070c25505bd02665f680998546026614e8099813203860a680e18776038626180e184be03865fc80e191ae038643680e18806038626880d997da036643680d98502036659b80d98952036615680d98412036608580d989ae0366566846681330a8c04cc02b0133026406cc4c501b3102c06cc2410861034643a859a817f2fdc05fce75017f077c05fc337017f07c405fc2c9017f2a8c05fc5c3030502665f68099813202fe43684d081332fb404cc2a301330a0404ccb390133026405fc8d709cd027e1dc809f8b5e1c2204ccbf901332fb404cc2a30133026404fc8d7013f21b404fc431013f107404fc09d013f1f9404fc7d3013f1f9c04fc8af013f22c404fc2f7013f0ab404fc6f3013f) (ReplayFast.packedGroup 6 0x160f080059cea001204dc133013704c404dc3d708d101c61f2807186d601c609b807180e211a2049c28101272f1c049cc03012700ac049c15101f9011e21e80479eae011e01580478682011e7f1804797f2011e5f680479672011e59b80478502011e6d680479d1e011e5e380479806011e16680479dc2011e83580478a86011e43e8047808e024e03d80938952024e77c8093855a024e46b8093812a024e1e680938b46024e049809b915e026e167809b81f2026e2e5809b8fb2026e3df809b866e026e0a9809b8f02026e72d809b801a026e03a809b9bc20236778808d9e3e02362308404808f2fb4023c7a3008f2f9c023c085008f150c023c02b008f0d04023cbf9008f2dbc023cb39008f2cdc023c281008f3a3c023cbc7008f300c023c3b9008f0e9c023c3af008f0ed4023c5af008f027c023c07d008f02cc023c321008f23e4023c423008f3c7c023c101008f3784023c0bf000b0094002c00d000b3bc4002c46d000b09f4002c52f000b0fa4002c3b5000b3ec4002cfe3000b2fe4002cdad000b0b34002d06b000b0f3c002c38f000b0f34002c14b000b0014023c395008f0424023ce4d008f0834023ce67008f3a0c023c01b008f39fc023c1c1008f073c023c311008f3bb4023c1a7008f3ba4023c463008f1024023c45f008f11ac023c1d7008f06ec023c3fb008f0ce4023c2fd008f13e40134037806e011e1318047806e011e0a680478986011e5fc8047811a011e86d8047808e026e2e4809b8616026e04d80d995ca036613a80d997de03665f680d98f4203661fa80d9909603661a180d989a6036614e80d991c603662c380d984a21262065c0cb01c5026e06c809b9806026e04d80ff84820aaa04dc0370137053404dc4c301372fe404dd0db0137023404dc0470137172404dc0d90137300c04dcb530137026c5f740e5853a03965f680e58f3603963d180e481b3023406cc03701b3053406cc4c301b32fe406cd0db01b3011c06cc3bb01b1011e5f68047851a011e02380ff8f4203fe1fa80ff909603fe07f81fe82070534081c83502070a74081c08f090503fe38180ff87ee03fe44787fa808f0eec023c281008f2fb4023c4a9008f01ec023cb39008f2cdc023cf21008f011c5f740eb90fa03ae3e988ae808f0ab4023cef9008f0534023c4c3008f2fe4023c3bb008f3b84023cbed008f0274023c0eb008f300c023c3b7008f2384023c6f5008f22b4023c8a9008f21c4023c7c3008f091c023c3f9008f2d4c023c18b008d03ae7ab80eb805603ae14680eb9cb603ae1e680eb834a03ae74780eb842603ae77880eb88c203ae23580eb87f603ae2a880eb853a03ae86580eb829a03ae26180eb9fc603ae5fc80eb870203ae29780eba0d603ae5f680eb859a03ae29c80eb81ce03ae12080eb98ca03ae0ca80eb83fe03ae46f80eb8e0603ae3c080eb9bc203ae24180eb87d203ae0f180eb9c9a03ae10c80eb86ca03ae155800e81cf14e4073cbed01cf0a74073c14d01cf0eec073c00b01cf2fdc073c65701cf1604241409b853a026e5f6809b8726026e268809b8136039e10380e58f4a039621f80e597ce03960a080e5897a039604280e582c20b9206ccbed01b30e4c06cc4d101b3026c06cc87301b3150c06cc20701b31e9406cc0e517cd00de046803797de00de14e803797da00de01b80d98726036626880d98136036643980d98a8603661a480d9840e03663d280d997ce036604280d9873603661c680d98396036605980d981ce03665fc80d98b92036618580d981d6036611f80d9810203660b080d9828203665a980d98afa036606c8c0281d7039c075cbf901d71724075cbef01d70214075c29d01d70394075cc0301d72d4c075c14101d70584075c08101d709041d140e78056039e1a080e785d61242072cbef01cb00ac072c29d01cb0214072c38d01cb072c072c39b01cb1724072c30b01cb0394073c0d901cf053c073c2d701cf09dc073c08101cf0b14073c2af01cf04cc073c53701cf13640fa40d997de036606c833a81cb2d4c072cbb301cb0504072c19501cb0584072c241010103660ae80d9825a036618480d987c2036629680d9818e056a059c09f0167054c059404f97ce013e3d580d8807f0a7401fc085063900de01f8037811a00de5f7803784c200de027803782a600de08b803781d600da027cbed009f00fc027c09d009f0984027c02b009f080c027cbf9009f0234027cbef009f0a74027cb39009f2cdc027c281009f013c072c84b01cb1e84072cae501cb0fd4072c3a301cb0fdc072c89101cb300c072c07d01cb12a4072c1ef01cb0e84072c53901cb2fdc072c1f701cb2f9c06cc681028501f61dc807d8b5e1c32027c25d009f06cc027c261009f00ac027c203009f2fe4027c239009f013c03ec4a900fb0ab403ec07500fb300c03ec2ab00fb238403ec7df00fb22a403ec38f00fb283c03ecb5500fb095c03ec37b00fb0c7c1f74075853a01d65f680758a6e01d60058075810201d65fb80758cae1602027c29d009f2fb4027c3b9009f16bc027c3a7009f0ebc027c3b5009f1564027c70d009f0d64027cbf7009f0e3c027c581009f071c027c133009f085c027c081009f107c027c129009f12f4027c04f00eb2d5402f403f811a00fe5f7803f807e01d65fc807587ca01d60158075853a01d60728340807f))) (q (q (ReplayFast.packedGroup 6 0x1e012800783b6001e13e80078aa2001e74180078382001e776800788ba001e0e480078672001e7d5800789ea001e1c080078a5e001e14e8007829a001e835800797da001e6f080078906001e01f800787d2001e047800783f6001e0f1800797ce001e72680078432001e323800785c6001e73280078286001e1f880078012001e0cc800797ee001e003805c80e32fb4038c86d00e3235c038c41d00e322b4038c0eb00e31bd4272406f834a01be109806f9de201be230806f9d0601be0e0806f9dda01be22e806f83b201be1fd806f804a01be0ed806f84fa01be78f806f839201be19c806f9bc201be7d5806f87d201be27a806f9c9a0cba020c00d00833bc4020c461008311ac020c20b00833a0c020c1c100833bb4020c45d00830724020c16900830094020c46500830a84020c33900833eac020c4f5008305cc020ce65008339fc020c31100833ba4020c459008306ec020c2fd00833e9c020c05300833f14020c0fb00830664020c16300830104159405f853a020200fc653003f1e0438440059b5a00167478005806e00165e38005980600161de8005a1b60016865800585de00160158005801e00167708005800a007e1c9801f89a2007e103801f8a86007e5f3801f810a007e00f805f97de017e790805f853a017e2a8805f871a017e0de805f808e017e11c805f847e017e121805f98ca017e72d805f9eae017e00b805f879e017e1e6805f9bc2017e006805f9de2017e0d2805f9d06017e0e0805f9dda017e231805f88d6017e1fd805f804a017e236805f84fa017e1c0805f8a5e017e0a5805f8146017e726805f9cca017e73f805f8622017e774805f88be017e0e4805f8672017e7d5805f89ea017e166805fa0d6017e1ca805f870e017e0d3805f8812017e0dd805f85fa017e7d3805f9f8a017e07d805f82c6017e0da805f817a017e77c805f8022017e12c80e2808f081c023cbe7008f0214023c393008f150c023c29d008f0e6c023cc03008f0204023c2c5008f0124023c537008f017c023c42d008f0ffc023c40703ed007e4368bec800b2fb4002cdad000b3a3c002cbc7000b300c002c2cd000b3b84002c025000b41ac002c02b000b0a04002cb37000b2ce4002cb7f000b2e04002c093000b3d5c002c005003f2fbc00fcf21003f0e0400fc551003f14bc00fc00d003f3bc400fc46d003f09f400fc003003f01ec00fc4a9003f3be400fc537003f0f3c00fc3cd003f027400fc461003f052c00fc46b003f028c00fc3fb003f042400fce4d003f3a0c00fc1c1003f3bb400fc45d003f072400fc339003f3eac00fc4f5003f007c023c3f7008f011c037c23900df396c037ce6500df39fc037c31100df3ba4037c45900df06ec037c2fd00df3e9c037cfc500df03ec037c16300df06d4037c1a700df0e1c037c3951bc1011e25480478a6e011e03d80479df2011e5f78047853a011e5f680479b5a011e1a0804797f2011e023806f82a601be626806f80d201be5fb806f8cae01be2c0806f88de01be384806f810201be1c7806f912a01be0d9806f8fee01be010806f929e01be4a3806e80d3092c034c19708a9011e79080479d1e011e5f780478aa2011e00680479de2011e230804788d6011e1fd8047804a011e236804784fa011e1e680478702011e2978047879e011e0a580478146011e08480479d06011e0e080479dda011e22e80478392011e19c80479f56011e27a8047859a011e83580478016011e03a804797ee011e7d880478366011e0ba80479cb6011e0c88de0803f3d5c00fcf21003f3a3c00fcbef003f154400fc00d003f3bc400fc461003f11ac00fc3fb003f009400fc46d003f09f400fc3cd003f0e0400fc52f003f36b400fc3cf003f052c00fc0a3003f042400fce83003f070400fceed003f117400fc1c9003f0ce400fcfab003f13d400fc29d003f2fb400fc543003f1e8c00fcbe7003f021400fc2db003f020400fcbf7003f3ec400fc239003f05d400fce5b003f06446f0400397de000e14e800397da000e5e38003874e000e1d78003876a000e2d78003813e000e03e80038166000e1ac800397ee000e0a9800391fe000e3b7800397ce000e2c08003852a000e07780038f46000e0e380038266000e106800397f2000e1fb8003803e000e20f80038006011e0a1804783fa011e33880478142011e0348047833a011e311804789fe011e28f80478e6e011e39a804782ae011e0548047871e011e4b28047842a011e1bc8047814e2932002c093000b3d5c002cbed000b2ce4002cb37000b0a04002cdad000b3a3c002cbc7000b300c002c2cd000b3b84002d06b000b011c002c241000b08e4002ce5b000b0014038c07b00e312a4038cef900e30ab4038c8d700e314e4038c5cb00e321b4038c43d00e30f34038c5a300e322bc038c15300e31e04038c09500e31e8c038c1a500e303e4038c7bf00e31244038cde100e30b3c038cbe700e3084c038c33700e32fe4038cfe300e300fc0464005978e001660180058126001602380059eae00165b780059dc2001604f800591f2001621e800597da001604f80059bc200162d78005876a00165fb80058b0200160a98005874e00161d780058642001603e80059672001674780058056001643e80058f4600165f380058166001678f800585820016211800587d6001603880058136) (ReplayFast.packedGroup 6 0x3400bcef1002f009400bc657002f160400bcdad002f125c00bce5b002f3ec400bc47f002f0f2400bd0db002f2ce400bd0cb002f005c00ccbef00333c8400cc38100330a7400cc46d003314bc00cc2230033150c00cc23700330fdc00cc7f70033090400cc8450033215c00cc2e100330b9400cc0910033014400cc02f003300cc00cc1fd00333f8c00cc2550033390c00cc1a10033378400cc08b0033069400cc06700330fa400cce83003305cc00cc3950033070400cce6500330dcc00cc38700333bb400cc3110033069c00cc46300333ba400cc40900330f3c00cc0a90033225400cc899003311ac00cc45f0033075c00cc1bb003304f400cc46f00333be400cc2a1003305a400cc1670033056400cc0f700331dbc00cc4f90015005e01380178006005e24a801797ee005e5f680178cae005e2c080178916005e23f8017802e006614e8019844e00661118019882600662a18019846e00661fb801984820066463801991760066028801984fe006612a823a802f005c00cc1530033054420140179dc2005e74780178006005e245801797da005e24a801797ee005e153801783be005e00680179de2005e01280179e3e005e23680179672005e01380178cae005e6d68017892e005e72d80179f62005e86d8017802e00666ca801988de00663868019836e00661cb80198f0200663b7801993ce006610580199bc2006601480199d0600660a58019838200660b980199dda0066732801988c6006673f801988d60066188801985420066774801988be00660e4801982d2006627c8019803e00660dd8019800200660158019892200667f1801997da006686580198916006624a801997ee006615380198cae00662c080199eae006601d80198672006617e80198016006616180198482006621e801997da00662a1801990fa006200fc409003f069c00fc3cd03a9006646d801996ae00662a08019843a006612a80198a0a08ea00bcbed002f034400bc003002f125400bcbf7002f000400bc003002f125400bc3c9002f005c00cc6f30805005e5f680178076005e59c801797ee005e32b80178e12005e00f8017828a005e3b78017802e006201bc52f006f0fa401bc141006f002401bc13f006f1f1401bc01d006f390c01bc067006f393401bc395006f399401bc37302c9009e2af8002803311d41c7401780da005e064801780fe005e09e801785be005e39680178a8e0fe2005d06b0017300c005c00f00170b340bb400787762ffa002c8d7000b2d742d1400397fe000e01b8003800a000e00180078692001e5f68007978e001e60180078776001e0158007829a001e261800797f2001e57280078502001e59b80079702001e14680078952001e29c80078f42001e4258007883a001e5f780078206001e5f680078f42001e25480079046001e003800b97ee002e1b8800b8016005e2238017840a16da003c12b0b09000e0028003a1b6000e01b80038692000e5e38003877a000e865800385de000e0158003801e000e5e380039806000e1408003800e000e00180178952005e29c801797de005e5c0801796fe005e5f680179672005e77080178056005e00b801987ee006615c801990e60066013801997f2006600c80478472011e13080478016011e5fb8047809e011e01f804782a6011e23780479122011e36b80478da6011e1c7804789ca011e421804790a2011e415837e803300ac00ccbc70033300c00cc281003312a400cc02700332fb400ccb3900332fbc00cc381003336b400cc3cf0033052c00ccb370033396c00cc0930031009e1f2802786d6009e262822880333d5c00ccf21003301ec00ccef900332fbc00cc55100330e0400cc52f0033028c00cc20b003306c400ccef10033118400cc46b00330fec00cc0250033119400cc27d00333a0c00cc3cd0033393400cce65003339fc00cc1ad00333bb400cc45d0033072400cc33900333eac00cc4f5003300ac00cc019004f0bf4013c1bb004f1164013cee9004f06ac013c387004f0e546f040199fc600665fc801997de006614e801989520066156801980f600661668019a0d600660298019804e00660cc80198a7a00661b88019801600661238019871e0066102801983ce006645480198a46006647180198b660a4a00bcbed0f41002e0058017989a01a2001cb8100072dfc001cbed00072ce4001cb370005004600c830c800f2fb4003c41d0f41001601b8005800a001e0a680078776001e5e380079806001e01580078986001e5fc8007a196001e86d8007801e001e003801180ba00465f7801197da004612f8011872600461c080118a5e004606580118aa2004679080119df200467f180119d1e004616680119dc2004683580118f4600463d28011808e004611c8011847e004612180118466004663280119cb600467ab8011802e0046008807180ce01c605180718082378202ecbed00bb21b42684007978e001e60180078776001e140800784be001e23e80078952001e156800780e2001e5f780079e42001e140800788fa001e7ab800797da001e1dd800784be001e77c80079d1e001e0158007851a001e25480078a72001e59b8007829a001e26180079fc6001e5fc8007859a001e073800798ca001e12080079dc2001e72d8007879a001e0d280078426001e778800788c2001e235800787f6)) (q (ReplayFast.packedGroup 6 0xac006d0db001b432c006c00f001b2fbc006c00d003321b4268400d97da00365f7800d85460036068800d9eae0036613800d879200360a6800d978e0036601800d859a003678f800d9dc20036245800d892a00365fb800d898600365fc800d854e00360ef800d9fc6003624b800d9cb6003623f800d9d1e0036835800d967200365b7800d84be003677c800d91ae003620e800d860a00362a1800d8f460036006801989ca006612080198fa6006610e8019819a00662828019805200661d880198a5e00666f08019803600661f4801980ce0102006cbed001b3784006c8ff001b3c7c006c00d00333bc400ccef90033118400cc46b00330fec00cce5b00330f3400cc1a500333a0c00cc1c100333bb400cc45d0033072400cc33900333eac00ccfb1003309ec00cc46d003309f400cc4f900332fbc00cc86d0033235c00ccbf70033195c00cc019004b1c14012c7f5004b22b4012c115004b0514012c037004b0314014401d97da00765f7801d90da007646b801d81a2007620e801d8a8600763d1801d97ce0076042801d871a00760e9801d8a820076208801d89d200765af801d800a00760a0801d969600760a48114802f002c00bc263002f2fbc00bc403002f2fbc00bc25f002f10c400bc8d701c1002e013800b8056002e001800b892a002e5fb800b97da002e32b800b8b02002e86d800b8016005e5fc8017898a005e8658017802e00765e3801d801e007600f801d803a2fba00fc495003f2fdc00fcbed003f195c00fc581003f122c00fc47f003f0a7400fc227003f014400fc219003d00765f6801d803a009643684d0803b125400ecbf7003b2fb400ec657003b2fe400ec491003b054c00ec709003b279c00ec9ed003b00a400ec46f003b160400ec151003b36b400ec01d1bc1007e1208236803b3b8400ecbc7003b300c00ec2cd003b054c00ed06b003b10f400ecb37003b007400fc241081d005e015801797f2005e248801782a2005e0a9801785d6005e0488017853a005e2018bee8017000c005c49500172fdc005cbed0017195c005c5810017122c005c47f0017125c005c3c90017005c005c00b003f2fbc00fc29d003f088c00fc543003f08dc00fc3f7003f1fdc00fc8ff003f2254237400b802e002e5f6800b8006002e013800ba1b6002e005801f90da1342005cbed00171254005cbf70017195c005c5810017122c005c47f0017002c00fc29d003f088c00fc5430879002e5f6800b8916002e24a800b97ee002e153800b8016007e21e801f96de007e5f6801f8cae007e2c0801f8a86007e182838c80173b84005ce8f001700ac005c48b00172fb4005c49500172fdc005c2a70017077c005c00d00173bc4005c02500173c7c005c46d00172dbc005cb3900172f1c005d0cb0017003c005c657001736b4005c4970017396c005cfb100170f24005c2a300173d5c005c27d001700bc005cd95001711bc005c70d001706dc005c3970017054c005c78100171dbc005c8ff001723e4005c9e70017082c005c49100173784005c23700171fd4005c02900173a0c005cfe3001721f4005c14b00170704005c2c10017135c005c17300173bb4005c0a5001701cc005ce650017118c005c11b001739fc005c46b001713dc005c31100170fec005cee90017117c005c01f00170724005c1bb00170ce4005c2fd001500be770802f887a00be151802f978e00be601802f859a00be5f6802f892a00be5fb802f854e00be32b802f8b0200be6d6802fa0d600be017803382a600ce08680338e1200ce6f080339b8a00ce00e80338482103a00ec495003b3ec400ece8f003b122c00ec1df003b3c7c00ecf57003b125c00ece5b003b21f400ec7a3003b150c00ecb6f003b2fdc00ec47f003b103c00ec8f5003b211400ec857003b1f4c00ec423003b0b0400ec541003b135c00ece45003b0d3400ec729003b087400ec073003b131400ec4b1003b046c00ecfe3003b04fc00ec01d00670f3c082402f97da00be43e802f854600be7ab802f96de00be59c802f978e00be601802f859a00be245802f892a00be5fb802f854e00be0ef802f8cae00be6d6802f892e00be747802f879200be835802f892200be7f1802f803200be384802f805e00ce120840e805f2fb4017cb39005f1254017cbf7005f279c017c029005f1244017cfe3005f2f1c017cc03005f21f4017c7a3005f150c017c2a3005f3d5c017cf1f005f2dbc017c2cd005f122c017c1df005f195c017c581005f125c017ce5b005f3ec4017ce8f005f41ac017cde1005f103c017c8f5005f2114017c857005f1f4c017c423005f0b04017c541005f135c017ce45005f0d34017c729005f0874017c073005f1414017c11b005f0a14017c01b005f0f3c082401997ee006632b80199cb600663c080198ede0066379801991fe006647c8019828a00663fa801989ae0066064801980da00661398019814a0066014801988ae0066297801980de00663e28e42802f000c00bc495002f2fdc00bcbed002f195c00bc581002f122c00bc47f002f0f2400bc01700330e4c00cc4d10033061c00cc5c90033150c00cc019005f2fbc017c29d044500665fb801990ee00665af8019869a006609e80198e1a00660648144802f3b8400bce8f002f00ac00bc003002f122c00bcbed002f125400bcbf7002f0a9c00bc1df002f) (ReplayFast.packedGroup 6 0xf0c010c8d7004316c4010c3ed00430d3c148400b8016008600180218f06008600b802197ee008600e802197fe008600180218f0600865e980218c1a00862f7802189ce0086601802191b600865f7802180320e4a00ec003003b00ac00ecbff003b125400ec369003b2fe400ec317003b095422a400b97fe002e305800a80330a7400ccbed0033150c00cc0e5003310fc00cc0c300332d4c00cc25502f9002e008800580060016015800597da00165ff80058f06001600b800597ee001624a800586d200165fc8005942e00160058005966e00161408005813e001602a800586e2001625480058a6a00161568005828e0016002801997de00661cd801997ce006610780198c8e0066531801981d209e200bc9ef0ad1004600180118f060046140801180120046384801197fe004632b801197ee004624a8011876a01ea005c00300171e0c005cbd300170a8c005c29d0017139c005c8d717dd00265ff8009845600264f780098b5201ea001cbff00070024001c00b0007000c008cb83069100260018009801600265e380099806002600b80098012004600880198a5200660a6801987760066178801987ce006601a8019817600665ba801997da006609a801981da00661ac83dc80230534008c3e70023180c008c3bb00231114008c12700231304008c5b10023152c008c50f003900260018009805600262608009802e00260058009978e00266018009970600261f380098c0600265f680098032002619180098a520026293800989a2002610380098a86002621f8009887200263d28009843200265f38009848200260f18009801200460a98011813e00462728011804200465fb801186e200462278011880e00461ff801186be00462348011805a004624a801080432244237400983c600261208009802e00260058009978e00266018009800600265ba800987ce0026004802185e20086224802188d2008609a802186a200861ac802189ca008646b8bee80130e9c004c09f001302cc004c8f900132fbc004c0090043074c010c3eb09bd006600180198982006600b8019801600665e38019980600665c1801987ce006630180198b6200660f680198ace00665f78019803200861208021847e103a00ccbed003310fc1c940178552000a005c0210017005c005c14d0017000c005c3e70017180c005c3bb00171114005c01900171424005c2410017002c012cbed004b08fc012c323004b05542d840218552000a00ecbf7003b105400ec21b003b085c00ec065003b00c413440198006006600b8019801600665f680198646006600c801d803a00861c9802197da008600180218c0600860a68021898600865fc8021824e00865fb8021809e0086060802195ca00861f380218802008605c802187760086222802186ee00860058021971a008621e8021892600865f78021922e008615f8134803b000c00ec603003b2fb400ec00b003b0c8c00ec019003b0f9c00ec4c1003b07b400ec5b1003b005c00ec14d003b0eec00ec44b003b049c00ecbf7003b195c00ec581003b086c00ec217003b019400ec031003b09a400ec47d003b0efc27340198552000a00bc019002f005c00ecbed003b002c00ec003003b0c8c00ec3e7003b180c00ec84b003b045c00ec39f003b2fdc00ec01d004307b4010c00103fd0076260800280330aa4001401797da005e00580178006005e191801787ce005e30180178552005e260801783da005e00b80198482006611f81fe802f00ac00bc003002f180c00bcbed002f002c00bc323002f0aa400bc3e7002f130400bc1ed002f16c400bc455002f2fdc00bcbed002f195c00bc09f002f160400bc21b002f085c00bc065002f00c400bc269002f148400bc4a9002f16cc00bc001002f0ff4601400d86b20022005c00300171304005c2a900170f9c005c60300172fb4005c439001710fc005c2190017001c005c24100170bac005c1e3001707b4005c013001704cc005c52908e1002609a80099836026a003c4c1000f0aa4003cbed000f10e4003c2cb087d000e00180078c162ffa001cbff0007001c001cbed000702e4001400797fe001e00180078016001e245800788fe001e0068007801e001e0038009802e00265f3800980120e4a00bcbc7002f300c00bc47f002f122c00bc00f002f089c00bc29d002f053400bc495002f2fdc00bc64d002f05c400bc413002f178c00b40078006001e23f80078916001e0068007801e001e0058007800e006600c839280370214172401988fe00662458019801e006624a801997ee006624b801987920066004801997ce006632680198fee00663dd801880130a74004c49500132fdc004c48b001311fc004c49700132fb4004c08500130e6c004c2e5001309a4004c241001300242ad401988fe00662458019801e00661138019853a00665f68019892a00665fb8019829a0066261801997f200661538019892e00662c080198372006601080198826006600b8019888a00662f1801988f6062a00bc29d002f0534241400f853a003e5f6800f8a86003e3d1800f84da088a006cbed001b000c006c495001b2fdc006c00b001b0534006c4c3001b2fe4006c2a7001b122c006cbef001b0034007c00f002f21b4268400f97da003e59c800f84be0072006cbed001b000c006c00b001b005c006cbc7001b)))) (q (q (ReplayFast.packedGroup 6 0x96601802597de00965f48025852e0096001802582a2153a011c26317fd00860428be8803b081c00ecbe7003b0074010c08517d100765f6801d872600763d0801d8a860076187801d97da00761c9801d8f420076268801d90da00765f7801d852e0076041801d8a860076103801d97ce0076010801d803a008e5f78023852e008e110802385a21262010c08517d100765f6801d872600763d0801d89a20076436801d97de0076011801d80220076012801d8042007614b801d840e00765f3801d847e007600e80278222009e267802784ee009e1e98132804b0084012cbed004b1344012c86d004b2fbc012c297004b08fc013402397fe008e000802397ee008e5f6802384c6008e1c9802389a2008e2138023840e008e5f380238042008e11f80238f42008e436802397de008e14b8023804e008e01280238e1e008e00e8023804600a60af8029807e2fa200ec255003b2b5c00e40238462008e01184ce804b21b4012cbef004b0a5c012c027004b1b6c012c02500530954014c4cf00530f4c014c289073d009e5e1802797a215ea012c1e917d1008e0588598804305445f4401d821e2fe200cc0850031006e078801b818e006e234801b86b2006e1ed81328033062424f40178c8e15fa009c3b5060d00460028be8801f2fc400240098c8e00260308be6800f300c003c86f000f21c4003c329038900160018005980200161548005800a001e11f800785b2001e00980078006001e60080078482001e21984e4800b000c002cc01000b0aa4002c3e7000b2fb4002c603000b2ffc002c4c1000b0014003c43f06b5001660080058982001615482ba80072ffc001c60b00070014001c003000f001c004c2410013098c19840078012001e0018007800e003e4f7800f97ee003e012801c801300ac004c0030013001c004c9ef00132fdc004c49500130014004c70700131be4004c22b00131e0c004cbed00132f4c004c2810013036c004c009001f10dc007c4a9001f0374007c0d7001f07fc007c4e7001f08bc007c2ad001f235c007c8e3001f0094007cbef001f0a74007c1d1001f002c007c3f7001f003c008c3f100230dc4192400f892a003e5f7800f853a003e5f6800f801e00460e18054801f086c007c38b0931002e43e800b8fa622aa003cbed000f000c003c783000f001c005c49500172fdc005c65700171c4c005c0b900170014005cbd30017002c007c26309cd002e24b800b8792002e005800f913e1fda005c48b001711fc005c00f0017235c5f740078006001e0028007800e002e120800b84c60cc2003c00b000f0d24003c00b000f000c003c783000f2f4c003c011000f001c1c94011801600465f68011800600465e980118022005e1518017802e0066267801984aa006621f8392802f2fb400bca17002f2fe400bc079072500461c98011800600465e980118f06004627380118022005e1b180178232005e07280d28023000c008c78300230014008ca150021002e001800b800a002e00580178482005e21b833080170014005c00300172f4c005c00b002f098c117400b800a002e001800b8f06002e5e9800b8016005e003801788fa005a005c0050017002c00cc437002f0a0400bc003002f1e0c00bc005002f2f4c00bc4e7002f235c00bcbef002f0e1400bcc03002f0a7400bcc47002f0fdc00bc4a9002f224400bc537002f1c4c00bc657002f191c00bcbf7002f2f9c00bc2bd003500465068011942e00461c7801197f2004602c87128017000c005c78300172f4c005c00b002311f4273400b97da002e3d1800b97ce002e042800b8a86002e001800b8056002e471800b91ae002e5f7800b853a002e00c800b853e002e02f800b809208d2002cbff000b000c002c00b000b0014008c2ed002317bc008c385180500160028011800600463c18011802e00465fb8011892a0046005801197a600462608011800e0046154801185ce004601084e6800b000c002c02b000b1e0c002c017000b2fdc002c495000b0014008cbd30023002c008c2eb00230da4008cbf900230c5c008c25508a90016001800597a600160058005800a0046173822e800b000c002c00b000b110c002c003000b1e0c002c02b000b005c002cbf7000b2f4c002c00b000b0bac002c455000b1304002c0110009002e001800b8016008e1208023847e0cc2005c0270017002c011c5fd17fd002e5ff800b97da002e00580238172008e01380238006008e3c1802397a6008e3d080239096008e00b8023845e008e1918023921e008e154802397ee008e471802384c2008e20d80238726008e1fb8023887a008e47080238866008e32380239716008e439802397de008e60180238526008e19d802397ce008e011802984a200a6079802988d200a604780f0804f002c013c003004f2f4c013c22f004f0ba4013cbff004f002c013c349004f0a04013c02b004f2fb4013c00b004f02e4013c003004f1e0c013cbd3004f212c013c90f004f238c013c017004f2fdc013c22f004f1e84013c2a3004f0da4013c261004f2fe4013c41b004f033c013c8d7004f0ecc013c3f7004f191c013cc03004f2fbc013c30b004f1264013cbe7004f070c013c253004f0af40ae400b8016009e00180278f06009e00b802797ee009601580258982009622a8bfe80432fb4010c3230043238c010c4330043) (q (ReplayFast.packedGroup 6 0x4400dc38f003700a400dc01b004b0b44012c55d004b1744012c43906f5006e001801b847e1032008c02b00232ffc008c00100232fdc008c3b500232ffc008c0230023002c008cbe9002300bc008cad700231c3c008c153002300a4008c00100232fdc008c0110037006c012c37b004b062c012c3710739006e00e801b97fe006e12d801b8046006e21e801b97de006e15c801b805e006e56b801b8302006e5f4801b8546006e005801b8e1e006e0a9801b8052006e59b801b9672006e5bd801b804a006e1c8801b804e162a008c01d00232ffc008c25b0023008c008c43d00232fbc008c2b9002300bc008cad700230604008cbe900230a8c008c00b00231c3c008c0110037054c00dc02900372cdc00dcb390037006c018cb7b00630094018c3910063162c018cb530063153c60140258ac6009602d8025856200962ae8025915200961d58c02803700bc00dc00b0037008c00dc70f003710f400dcbef00371c3400dc64700372f9c00dcbe900372b5c00dc08500370a8c00dc153003700a400dc37b0037006c012c0f5004b0f9c099401b8016006e011801b97d2006e386801b8c8e006e5f3801b805e006e56b801b810a006e014801b86f6006e1f3801b805e006e56b801b8052006e1bd801b8016006e011801b8e1e006e21e801b97de006e5f4801b8546006e386801b8c8e006e5f3801b82a6006e00d8025804a00c61208031909e00c61c8803189820cca012c01d004b2ce4012cbff004b0ae4012c15f004b04f4012c43d004b2fbc012cb37004b0604012c58b004b0094018c2150063093c06a402f803a00be0c0802f804600be5ff802f84b600be5f4802f854600be005802f8e1a00be323802f97ce00be387802f802200be0a9802f800200be5fb802f966e00be140802f97f200be043802f85ea00be018802f876a00be019802f887a00be5f7802f805e00d62c58035804a00d61a3840c80672fa4019c07917f100c65fc803187ca2fa2017c299005f2ffc017c241005f213c017c7db005f0e44017c097005f158c017c485005f01dc454402d96b60dea015c01d00572ffc015c00100572fdc015c3b50057002c015c02300571c34015c25b00570a04015c87d00571f54015c8ab00570ab4015c495095100a65f48029803a00a6005802997fe00a6000802997ee00a659c8029804600a61408029876a00a60a88029805600a63d1802997ce00a61518029810a00a601680298da200a2016c3d3005b1c3c016ca61008900ae00e802b97fe00ae000802b97ee00ae1da802b82a200ae1e9802b801600ae59c802b804600ae0c0802b850200ae21e802b87ee00ae15c802b97de00ae14c802b816e00ae5f3802b805200ae387802b94c200ae042804480531b6c014c38f00530a24014ca0f0605002e5ff800b8002002e5fb800b8772002e005802987a600a65f4802984d600a62148029942e00a615c802980f22fe200bc7a3002d002e00e800b97fe002e0c0800b813a002e000800b97ee002e59b800b801600a6014802b8b1200ae123802b828200ae0b0802b805600b6016802f805e00c61208031806200ce2bf8033806600d61bd803584aa00d60f48be880670904019c2a500671684019c43f17d100c612080318c8e00c63f2803197ce00c621e803197de00c614b8031806200ce5fc803395ae00ce1bd80338b4200ce0ee8033844e0d82018c089006312dc018c06b0063085c018c5d1085500be00e802f830200be59b802f97fe00be12d802f805200be04e802f8b1200be123802f877200be000802f97ee00be140802f856e00be229802f8dee00be43e802f915600be156802f892a12a2016c01d005b0604016cb37005b2ffc016c029005b091c016c00b005b0004016cbf7005b00b4017c37b005f2b5c017c255005f00bc018c57f00631e8c018c41917cd00be323802f88322f9a016c01d005b2ffc016c001005b2fdc016c281005b09bc016c2a5005b13042d8402b909e00ae3d084528053002c014c01d00532ffc014c00100532fdc014c28100532b24014c37b005309bc014c2a5005300a4015c4c10b6100a60058029959200a61bd802987ce2fa2012c01d004b2ffc012c43d004b2fbc012c281004b0914012c2370951002e00e800b8772002e59b800b97fe002e0c0800b84b6002e04e800b8002002e5fb800b8502002e012800b8e02002e379800b804e002e123800b856e002e2bf800b801600a61568029892a12a2013c011004f054c013cb5d004f15f4013cb53004f2fbc013cc03004f0a5c2a74025803a00961dc802597fe009612d8025800200965fb8025966e009659c80258502009601280278052009e5f78027804e2fa2014cbff005321b4014cb5d0053091c014c36f00530ab4014c4950951009e00e80278046009e5ff802784b6009e59c8027804a009e1c780278e22009e5bb802796f6009e04e8027966e009e01380298ac600a615880298afa00a602d802982f222a2013c01d004f0604013c2a3004f000c013cbff004f0004013cbf7004f096c013c09d004f2cdc013cb39004f009c014cb530053300c014c1510a9d009e1c780278502009e2c48027848e009e0a08027804e00a609e8029969600a61b78029915200a6021802982a20e42013c161004f191c013cbe7004f0ae4013c543004f1e8416d402596aa00965af80258aba) (ReplayFast.packedGroup 5 0x2ffc010c495004302b4010c0af004321c4010c6d100430ae4010c23f00430084011c15300471034011c56300470924011c8b100470ab4011c7d5004712a4011c3b90e19007e5ff801f892a007e601801f8ac6007e2ae801f803e008e00980238496008e1da8023820e008e18f802381be12a200fcc03003f2ffc00fcbc5003f0db400fc31f049500665ff80198006006612d8bf0802b000c00acbf1002b005400cc25b17fd0056001801597e2005600a80198c1a2ffa00ac00b002b005400cc00300332fc400cc2990033001400cc003003308fc5f8401580160056001801597e200565ff8015802a0066306801984aa006601480198032007e011801f803e00ae2d58bf68053000c014c23f17e10056001801597e2005601380158ac6005612a8015802a00a6564802995a600a66688029813a00a628e8392800b00140314027856a009e158800a804b0a0426a400b801600965f6802597de009643683f6804700045f84019800600665f880198c1a006612a801995ca00665fc8019862a00660008bf680170064005c011001500665ff801980160066306801997da00663d08019980200660058019854600663d1801997ce006604280198f4a00662a1801997de006643680198032008e1c68023847e008e2688023804600960a880b480430e3c010c58300430084012c3b900ed008e5f7802390da008e04c8540804300e4388401d94ae048a00dc04b0099005600a8bec802310e45f6400b800a2fc2003cbed000f001c005c2a317d1001e00e800797fe001e000800797ee001e003800b876a002e5e1800b9806002e5b7800b84b6002e59b800b8502002e00580118ac600461688011856200465f78011887a00462a180118f4200463d1801197ce0046008801b8442006e0428be880232fbc008c86d0023135c008cbff00231504008c80f0023123c008c0770b45002e003800b9786002e601800b97a2002e5f4800b82de153a003c01d000f2ffc003c001000f2fdc003cb37000f2ce4003c023000f0604003c281000f002c003c011000f1b6c003c01b000f10f4003c3f7000f2fbc003c873000f02dc003c89b000f2244003cbe7000f001c010c021004b0a6c012c48d004b2fbc012cbff004b0774012c227004b0ed40f54021803a00860088021803600861fb80219122008636d8021966e008659c8021913600860038021912a008619580218302008621e802197de00861c780218052008604e8021804200962c4802588a6009614b8025872200960a88be880432b24016401b803600861518be880372fa400dc1510037007400dc7a300372f9c00dc0210037150c00dcb390037))) (q (q (ReplayFast.packedGroup 4 0xa6c009cbc900270c64009c435002700741384005980600163008005854a001611f8005802600161588005800a2fa2009c25b0027002c5f440118a8600463d080118f4600462dd830e8007000c008cbf1002308fc008c00300232fc4008c2a300232ffc008c011002705440094011800600465f88011802200561698015800600565f88015854600565ff801598e20012009c013002b005400cc00300332fc400cc60f0033103400cc0010033009c00ccbf70033300c00cc2ff073d00465ff8011800600465f88011854600460098011802a00465f6801180020046638801197ee00462068011872600463d18011804e0046008801997ce00666018019815600665e284ce8027000c009cbf100272ffc009cc710027000c009cbf100270064009c00700250066001801997e200660008bfe8027000c009cbf1002708fc009cbed0027000c009c28100272ce4009c01900272fc4009c00b00270a64009cbf700270084009cbff00271254009c09d00272cdc009c0230027158c009c0270027300c009c0290027007c009c38f002704f4009cb47002722a4009c24700272d4c009c02b0027004c016c24d005b041c26d402b980600ae5e285648053000c014c2d317e1008e00c80238006008e5f880238016008e14c800480432fc4010c4370043) (ReplayFast.packedGroup 3 0xed4004cbf900131254004c60100130054004c64700130024006cbe7001b0c94006c327001b0bec006c29b001b2fa4006c3e7001b0544006c451001b00f4006401585360056000801597ee00561b88015876a00563008015892a0056002801597da0056130801584c6005600a8017802e00662bf801997ce00662a180198f42006611f801983f200661e88019803600661878019838600660f9801983ba006609f801980ae149200ac9a1002b2f2400acbed002b1eec00ac7c3002b06fc00ac0150033105c00cc7d300331f5c59a4015878a005644a83f680270f14009c89500271354009c02500272294009c89f0027)) (q (ReplayFast.packedGroup 2 0x4002cbf7000b0014003cbe9000f0544003c3e7073d001600280078002001e0c78bf6800b0004002cbf7000b1254002c005000f098c003c261000f1804003c00700130024005c38300172fb4005c0110017131c005cbef0017004c2bf400984b60026004800b80162fa2004c00100132fdc004c3710013) (ReplayFast.packedGroup 0 0xbe90003000c000cc0100032ffc000c00f0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000000000000118002001210000000020002000000000210200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000000000000118002001210000000020002000000000210200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000000000000118002001210000000020002000000000210200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 97, 113, 148, 153, 156, 169, 183, 184, 188, 248] 0x100000000000000118002001210000000020002000000000210200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
