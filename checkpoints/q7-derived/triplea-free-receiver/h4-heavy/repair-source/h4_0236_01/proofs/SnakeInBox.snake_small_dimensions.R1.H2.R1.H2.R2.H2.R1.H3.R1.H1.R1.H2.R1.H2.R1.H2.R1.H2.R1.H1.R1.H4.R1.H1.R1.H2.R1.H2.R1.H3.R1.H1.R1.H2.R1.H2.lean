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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4240b8cd6502e335d46c4416f9c1605be704816f988a36b2084c10f0213059c084c13b0213000c084ce090213375c084cdd902133714084cdb90213368c084c10b0213350c084cd5502133594084cd7502133614084cd7d021304245f4410b9b8a042e704810b9a76042e0858be8804305ac010c0211c0d05ae6fc816b827a37ea010c02102d737d46f040a3814636f2011c1690047008c6c6416982d205ae0018d7682d305a40b5c13b1acd05a60b3816982d2355a010c10f0041059e087816782d63512087c10f02cf04b4698410f82ce043e0b6810f82c6043e68d810f9a3a043e688810f9a26043e681810f99de043e674810f983233aa010c021021f05ac087c169021f008c087c003021f04ec087cddd021f028c087cdbd021f376c087cdc5021f3514087cd57021f359c087cd77021f3634087cda7021f361c087cd89021f35f4087cd75021f3594087cd55021f350c087cd3b021f043c5f440a38046028e0b380a3825a028e0b580a382d2028e09d80a38006028e01280a3814605be0b2816f9b1605be68d816f9b4a05be698816f9b7e05be6a2816f9b4205be6ab816f9b0e05be6b38d768047008c0b7c0031af1008e011816f827635a2011c1690047008c6ac416982d605a60b48d4882d705ac0b7c12d1a6505ae0b3816b82d634820b3c16d02cf059c682416d99fa05b60958cfe82cb05946d64021804205b6001816d827605b6011816d82d205b6096816d82d605b66e0816d9b8605b66d6816d804a05b66d2816d814605b66c5816d9af205b66b4816d9ab205b66a4816d9a6605b668f81659a2205966118d12814736b4051cd7d187100966d680259b26009661e8d9480430094010c1690043008c010c003004304ec010c12d0043059c010cda9004336ac010cd9300433654010c0a3004334cc010cd4900433564010cd69004335e4010cd8d004335dc010cd670043355c010cd45004334c4010c02102cb34140b2cd1b02cb1bac689402199fa00860108cfe814705ac051c1670147347c051cd210147344c051cd050147028c67f402582ca0096001802582760096011802582d20096096802582d600960b3802582c600966c780259b2200966be80259af200966b480259ab200966a380259a92009669d80259a66009668f80259a42009668880259a0e0096012816d99d233ba0b4c12d02d305bc69a412d9a5204b60968d2a82cb000c0b2c1651af5000e6b68003800635ba0b2c13b02cb05946b5413b9aba04ee09d8d5e82cb008c0b2c1651ab5008e0b9802382de008e6a580239a9a008e69d80239a6a008e6948023804634aa0b2c16502d305cc6a7416582d205960b28d3882d305b40b4c1691a4d05b60b8816d82da343a0b8c17502e305c467d4175a20605d68808ce682e705940b9c16f1a6d05960b4816582ca34920b4c16d02d305a4686416d82e205b60b68cf882e344040b8d0ff19c905be0b2816f82d6348a0b2c16902cb0594685416982da05a60b48cf682db43fc0b6d0fd19c505ae0b2816b82ce34220b2c16902cb059467a4169a1fa05a687d8ce082cf05940b3c16319e5059687d8165a1f2337a0b1d0f902c743dc66e4161a17205865fd90b48017002c7be415f80163dea0adc00b1ef105660058f7682af3dd4005cbf31ee10026004800b992e002a0a5c0090297325400540078012001e649800a800b0014003cc8d000d052600281499916001a0a1c00502873224003414180120506629800a80070014001cc37000d000600080039866000a09fc001027f30c4001413d800204f661780028277000409dcc2d000504b6000812d984a000a095c00102573084001412997fa04a65fa8c0e824f2fec093cbf3181904965fa812597fa302a090cbf302432fec604411f958a002a08ecac30015046e55f800a822b2aec0054113956a002a088ca9b0015043654c800a820f2a5c0054105952a002a081ca9100150406542800a81ff2a0400540fd801603f653c800881f7002c07dca77001103e600580f994ea0022073c00b01cf29cc00440df9412001a06dca07000d0366502800681af280c00340d593fa001a069c9df000d03464ee8006819f276c00340cd93b2001a065c9d7000d03164ea80068187274400340c1939e001a05fc98f000502f641c8002817720dc00140b98f2a002a05bc793001502d63c6800a81671d7c00140b18d4a001a057c6a1000d02b634e8002815719bc00140a98cd6000a053c663000502963208002814718d400140a18956002204fc4a90011027625380088137129400440998946002204bc49f0011025623a8008812711cc004409188e20022045c46f0011020e2358008810311a4004407f88ce002203ec461001101e6004807988ba002a03bc00900ef116c005407587a20012039c3cf000901c61e5800480df0f0c002406d87420012035c39f000901a61ce800480c70e540024061871a001202fc38500090176002805d86f2001a02dc35d000101661ad800080af0d5c000405586aa0002029c351000101461168000809f08a4000404b82ea0022023c1690011010e0b380088083050c000403f8282000201ec13d000100ee05b8004807302d4002403781660012019c0ad000900c60398000805f01c4000402980de0002013c06d0001008e035800080430104000401f8072000200bc0370001) (ReplayFast.packedGroup 6 0xe261c48bfe833b0f9c0cec3e906a504be156820a80bf2fa402fc13300bf04bc02fcc3500bf111402fc44900bf018c02fc05f033b01cc0904195833a06560ca8c0487233dfc1c8c9171f010e3e7cb838f9f320e3e49b838f9256301a177c7a10fe505765f8815d82ba0bba1c6c7a104590e2e6368560870b0bbc5f8437f97de0dfe46b837e86ab0d541c24389a1860e2629e90c4870f05fc1c3c18905590e16260821e8707439c875438181da0e0607b820486ff21b414d436fa1760dbe18c90bc85270a4c5f7419184c22fc20c6c191031b063460242539112094e0648253995e094a191c36f06450df66c9837d8dba3652045c51d0117022c28c437b9c860dee3e28e44868f1f04603421f868e087a1bcc49917fd0dce5fc837393020dce663897e864f0f5c193c3e1024107ae19381eb982e07aa1b6c12d02150d9e3058367876a11121b1cf7f06c7247c7c04361874a111a1afc44906bf11141afc3ad06890d76600835d87ce0d7626085a886af1b441abc6db02490d461ab835086b708641adcc6504410d660478359811a0d42120c24106b3216c5f8435786ae2f9a122c24506b3130410d435797f20d5e656898686ab203c1aac1cd17dd0d4e5c98c0086a326045fc434f9772300a1a6cb9518010d2e5fc834b86920d2e60f834a868f307410d434587fe0d162038120868702141a1c17f042d08b624a822d845a2fda1a0c0eb068303cc090433f97e20cfe3c28908867b258419ec96b180d0cee1f38314856f0adc19dc8e317e10ce6046812e866f279c19bc9ed02490cd646d890886672fa4199c08702610cc61a38bf8865f103c602432d865a0cbe2ba8c02865b2d64196cb69065b3004196c56f17dd0cae194832b982e00d2194cbe7065300cc194c039005904e609c8be8864b00cc192c03902f50c8e4d28bf886430a445f7431f8302085a18ecbf9063b0c0c1a3431b854e0c6e1f385a4863314ac5ff431797f20c5e1b382f585ea0d1a18ac12f17d10c4e262821686230c945fb430f95e60c3e575812886032bfc180cb01025108de3dd823685fb319c2d542f9856e0be615882f985360be64368bee85e70ab429041fb83f622ba178c2a505e308fc178c4c1042d0bb62d78c0085bb0b7481842e385ba40ca170c2dd20690b6e16d908885bb40ac16ec14920590b6e84182db82964212138c80104e10b4615a82d185620b4615b82d197de0b4643688ac85030a0482442c98502412a163c28120990b0e82d82c38822417215fd0a3057f139485242bd87be0e4a15cc14902410abe003846c855b1364156c4d1024d0a7e46d890a8537233c5f7409b9806026e2ed809b81360a6e26c8126852f148c14bcc5b0a390a562d28c00851f159c2d4428d86d60a362fa84488517235c48542878b563002141c1cb050712dc10c4281a0860a06002904484fb1e0c483427996762fb2104c8090411026e2ed809b8136177a13acae5171d09ce5dd8c0284e31ffc094426f97da09b6436888884d30324134c6c504a704bc128c08517cd093e43688888477125411d424795ce091e2638bf882a7054c5f440af815e0492066c0cd024908f6575823d95fe08ee1b8851a83f707ec11bc7c3025108c611c8518845b125c116c4990457195c3f94229972e30020c5c18b042d089e2b4822796d2300a112c1c3044b072c093421197de08465af82118e66233a107c08d17f1082e2f08c028413203c104c1c7041304a4104c14b024d08161d78205874e0482100c5df180507ee3dd81fb90de22ba0facbed0d8907ce5f881f38f0a241a0aac15102ab05540f7c90717e107b60a88bf083d70cb45fb41e9a1e644120b8c171200907960b8900283c705c480041df82e23ffa051c0a31d6907760518eb283b7028c75841d981463aba0ebc0a31d5907560518eaa804300847204109821238b20e8c1091c55073e0848e28838b042471341c1821238920b5c16b1c0906fe0b58e02837b05ac70041bb82d637fa0dcc16b1bf9008e0118df082d305a46ea41b582d2374a0b3c1671b3d06ce0b38d9c82e705cc6c141b182e63602001c0031ae506be0018d70827704ec6b141ab82763582087c10f1aa5042e0858d40834f042c69f412d825a34ba0d2c12d1a5905b60b68d02834705b4680416382c633c20d0c16319dd067e87b8cda83372fec2bc419997f6150a0cbcbfb0a61064e601819389b2064e2a085e0831f2f9c0c7c02b031f3044016418589f206162e2844e8307242c5f8417b8c8e05ee32c8035806a2f9a031c44500c7018c22441778f7a05de3e3812882eb2d5c5c941719ff205c60008ffa81473a9c051c13f1d51008e0b480239bb2008e01180a282d3059c0b4c16902e1008e0b480238046369a0b3c17302cf059c6c2416982ce05a60b48d8882e735f4064cbe9019303240b9c6c917cd05c66d181719b7205c66dd8171804a36720b3c16702e3000c6ba416782ce05c609d8d6482cf043c0b3c1671aa9043e085810f821e350a085cd3b021734f4047c08f17d100860848021804238ba084ce210213050471140218042042601181099c3a0426705810982de0426084810b9b7a042e6d2810b9b2a1ba2084c16b02130084084c10f0213059c084c13b021305a4084c00302133874084c16f0213387c084ce0502133784084cdf10213375c084c10b0213350c084cd550213)) (q (ReplayFast.packedGroup 6 0x3fcc0f243db9fe207920f1cfef03c50f667f681e283bf3fa40ef400b9ede002a1eacf6d0015057e7b4815e82b73d940ad41599ec205620abcf5d02ad075e79b81d687a33cd40eb41d59e6207520e0cf2d038106e679481b883633c940d843cf9e1e0faa1e6cf0d07d50f2e78583f087933c241f843c59e0e0fd21d2cf0507e90e8e781840287433c04201410f880a043e77f810f821e3b8a1cfcee7021f043c765439d821e3b3a051cea301450e6e75280a2835f3a840d743899d3e06ba0d5ce9d03550dbe74d81aa834f3a640d3436d9d2e069a0d2c36d0349068e74981a4821f043c0d1436d9d2a043e0878e7885c739f4087c10f1cbd0b86731810f821e391a16ece4b021f043c71a42db821e38e20e8ce1503a1073e70981ce838b0b6c0e241739c1e0712087c10f02e50b6e0878e10837f37b40df41bd9bd606f2164cde9037906ee16481ba827737940dd410f821e04ea164cde7021f043c6e44167821e3732012c167004906ce0d98024821f36bc087c10f1b2d058e0b1836c858f10441b641e9a1de07a20cfccd7033d0ace66c819e82c30e240b0c16106dd0a061cd8281873a0a0616d8281a0f20e7a0eec1dd0799076e0ed83ce83b307641d041dd83ba0b1a0edc1db059107660ec828083bb077482041db83b640fa0ecc1d9207907760ee82e083b7076c17141d983b20b720eed01d07a1076e80d83d483b340641d141d787ba0f220eac3df07b107061f183da83730ff41fd41b188020aca051c0a3079506be0ee83f68357076c1fc41a783b210220d2c1d70815068e1d281a39d2207520b9ce0d038104ee6f181b88007000c0b9410f827606c2001c10f000504ee0d181ae821f043c09d41a38356068e6a881a3834e068e68a81a4833f068c0cfc19f19d90e66196839887730ee41e2c9f117ed0c6618c8c0084a7094c5f643bf877e2fa219dc7850675061664d8184877b1e841de433f95b20f1218dc31b18010cd619a8bf0857b054419f428b85162fc213ec27d17e1050e0a182bc849f093c5f6408f811e1a1a1c5c38b17fd05ae0b58be8808b04ac0224179828205e2236c5db180511ae4698bee88d324245f84467921a2fc2232c8c917dd118e4658bee88c323345f7402d805a2f9a22fc8d117dd11764448bec88b72e3c6004199845e0662000c001132511660028a0a88af0024563414592ae2fda09ec13d028911562ee8c0288a7176460144518bc6300a221c98717f111064ae8bf6800f001c545443f9722300221cc56117fd10de2d68c00826704cc5f44135826a2fa209bc13717d10d261a48bf88727050c1c9413182622fa2015c02b17cd10ce4ad8bf6885f25545fb420992b22fda08dc95317ed041608d810483a7074c1044425847e109625e821688472fbc211c0b7084702e4468441b8436106e10b841b8396106e0e1841b80fa049a20cc603078f0dac28c43b192fa2fe2113c32d044f089c5f74071955201c6551812880df01bc038c0710695041608283b0872b08dc3fc422f878e0e5209fc13f045d105e1b5844488272004209cad11069058e0b18d188823058c68b43a5874a3aea205c3a51d7910261d28ebe880b3c4478a44039e223c5a200cf391e790ff679c8f3e85670acc7a643fb85663d3a1d1c3a320490e861d0905487f30e9476043f7874a3b0a1facf111e310fc67888f1a87d73c4478e43e39e723d021efcf391e850f7679c8f4487b70acc7a843d985663d4a1eac3a3204d0f461d19028879f0e8482b43cd874241621cfc39f21010e761ce909087370e6c84c43cb874a3b121e4c2b31ea90e5e1cb90d88047008c71f436f86de43021c4c389219100860108e58878f14f45ff43c595b60f1656b83c5841e085a1e1c08d0787133410b429186820a421e0c7a307831e841e0cbe7078302140c543bf826a03221dec7a7077b1e8c1dec25105e10ede0178c04816b1fd405ac0b50fe50ece32883b38c8a301a1d8c0b702510eb656b8bf887572fb435b43a98f460ea63d083a98f4e0ea65f383a9810a08620f6c2370ff5068608d812882df300c0b7c56717dd05b65f686b682d701bc0b5c073026d05963858165819205960a98314825b2f440f6410b889a042e643844a81ef03dc0904109846e22ba012c0251b69008601080238212008e011810b82ce042e0b9810b8006042e09d810b821e042e085812d825a05960b181659a2e059668981658cb23442011c165004705a4011c02302d738640b5c16f1b69059601181659c3605960df81659bc237b2012c165004b00940b5c1b31b6d05960b2816b82c605ae68b816b825a05ae085816b821e05ae09d816b800605ae0b9816b804a36620b1c16d02c7058c0b5c19f02d733640b5ccd702d706840b5cce902d73054675402382d6008e0118de0874b3adc1d2c2411d710ace1d282b397de0ace1d482b397e20ace7a482b385663d1a1d2c3a50757300c1d5cf49075723b47a343a99e920ea64718f46874b3d241d2c2b71e8d0e8e80f83a3828640821d0cbe9074341441d0c3e9209d0e7e83d839f800e41f21ced08d073b0de4845439ba1260e6e0049094872f0e5c1cdcbef07370e6c1cecc01073b43541cec22721a50e6e869839ba1aa0e6e1cb839996c22fba1cbd0d5072f0cb4869436fa1760dbe1b7839798020e5e13c90bc8713430c1c4d0c507130e241cacb491805) (q (ReplayFast.packedGroup 6 0xadc289c8e1180514464cd8511933e1462250c36b09411436043850d87de0c52285c7a1031514267e6850992da3f2a048cc03012311b4048c45501230244284c563024d00a60168029831e00a60148c048a0f227c385401f803e141e02c8c048943125c28c42f596be0d4a0dfc4a105e900860118021837e008672d80218042141e721850798ae3912012c2f7004b00946f044d59fc6135626a8fe489b740dc26dc3b9207112ae84e84ab848e426a011c023067f38c419fc4911c650bde68982f79a221962010ce55004109ce17b827384e62fda140c33f0503128c140c4910fed076e24f81db89b62fba0ecc1db03b30a040ecd06f03b341c40ecd06b03b312ac0ec420f934e083a261cc010987089c21b42478986091e1238c0085ff3dfc17fc2ff1f010a461488bee8a033004280c3ef052904be0978c0282ef05dc3fc44ff898613fe56d8c00813f022c04fc09f0a39105e1f2841689fb125427ec3710a3113d628e84f598fa1482279cbef09e709c422f44a9856e12a219cc3ef0671131e26387f889e305fc09344ef811613be28e84ef8916027a09fc13f1809121e28c84878a36121e25e84878962121a252c86d03f509365f7824d849a1292276c7a1072913ae80484eb86ee401a274cf9909d331e47cb44e79efe139e1838f8089bf3b4477444dd9c8a13763e28e4289b739dc26dc1d31ce9135e0e1812689ab3f3426acc7f1f9509ce7bf827392323e020bac1751801040e1a78103820609ca269ce4509a705dc72144cf86822fba265c14906810e561ca84cb846e131e65987fa8847108c094409f813e049a25ccb5d09732d4c25344b7933612ca25aca27096b2fa4259c3e517f112be0a48124895b3004256cb57045112ae82d84ab947e4172254c8ef1805033606b80cc894f300c253c2b117dd127624e8bf0894b070c14944a39592128e5698236894313145fc42f79efe0bde17b8f80893f39dc24fc1cd1ce9127611f849d8bee0e1224dcb5d09372b34114449997da126643784998f3611721a3c7bf068d04d65f48135868204d2134c26917d1124e4078493901204a2248c7a717d90da632383698cae0da65f3836985ea2fda0f5c1eb17ed0bd65fc82f586d20bd2247c2b71805123642a82eb85d607ba128c6c504a309445f444899d8e12264398ec883933f340e4cfcb0393120c0e4c963180d01ee0e4807a890f024c09342f597f20bd604482f4890b371c242c0f51b89120e7e6848392de3f2a17ac2f517f111ee23d8bec883b17fc20e40cd8162033203dc07b043112060388481846e1fd223ec47f08fb122c0934479955608aa201cacb02510b6e85282db8602428a0dac07104550696523847882c707140b1c163034b0b240d2c1cf034b38ec0d2c167034b05cc0d2ce65034b0b840d2c36d034b06d40d2c1d1034b38f40d2ce51034b39ac0d2c023034b06fc0d2ce57034b39b40d2c0a3034b3a1c0d2c389034b0fe40d2c2db034b3a0c0d2c36f034b3b6c0d2ced7034b0694201cef108073bb4201cee908070f44201c3cb08070f14201c39d08070f3c201c1d508070704201c1b908070fec201c15f0807056c201c15908073e3c201cf8b08073e24201cfa908073e94201cfa108073f0c201cfbf08073eec201c3dd08073f74201cfd9080511ee3c2847b97d211ee1f38268880b283c09243a3860a0aba15cc40509d5065615c8124808301040cac0e1074506360c68195832a049a23cca45024911de0138477801e301223acbef08eb074c22f44739f9a11ce4b48fca88e33eac238cfa708e31004238444b83a6112a238cfc308e33efc238cfdb08e33f5c201c3db08070f64201d0110807403c201c40308e30fac238d06f07bd083e1078be882df235c0b7c8e102dd0c8e19e8456841f0c8c107c99b041f083c02f446f91b62fba225c86d08bd0d9e1b88366883b15941f8c34507470814225439f8cae1c2a0d8cf851f45055e0d88156873b3b941d141a383463b320d2c1a51da50b8e7308e7a85c3398474042dd9c6e39220ddc1bb1c9d05ce71b8e4e827704ec0b9410f821e0b761cf82db873a06960d282c785c60b1e0e282e084a7094c5f441c585ba06ee16d8167838a059e0b381ba82c7058c1f84003858e000a0d9c2c703650096163802488230b1c1f8410f858e043a1cfc2c7073d0e76163839c834b0b1c0d242e3858e0b8a170c2c705c10b7616382dc85b70b1c16d41c5858e07120ddc2c70375059e1638166881723c45f2440994a21a32166c2cd0839019e2798066880b13cc27841698a9614ca012c02502d10fc60128dce836706cc1f840038006372a1f8c0031ba1059e0018166872f0e5c8704161a1520582140c28121410f7e1ef90a083bb07741f8440383ba419a0b8cfe102e10f767f083dc88033f7c1ee43fd9f5e3f1a1fdcfad1f8d0f567d78fc88017002c7ca43cf87aa3e4a0ebc3cf03ad0f461e783d0879b0f341e843f99dbe3bd21fbcedd1de90fd676e8ef681473a34051439b9d1a0e6a010c0211ce506fe0108e7082d305a40df41b5836a06fa001c0031b610f8e87290ea833f33ac0cf42b399d60aca0edc1db07c50fc60ed906887d7076c83141d983b2417a1f1c1d920c9000e0018d98804b000c0124397a19e0e5a0b0d0b102c10a0683a828087bf41cc14041dda02a07720b8cff702e10f767fa817083cb) (ReplayFast.packedGroup 6 0x54402fc2e500bf083c02fcbed00bf02ac02fc37700bf195c02fc70b00bf1b1402fc0c900bf1b2c02fcbe700bf017c1cdc2a3073709a41cdc25107370e141cdc4b5073712dc1cdc3e1073704e41cdc533073712a41cdc4bd073712c41cdc3570737141c1cdc27707370e6c26bc22109af11fc278439b89520e6e0a8839b8a0e0e6e158839b86820e6e601839b874e0e6e5aa839b888e0e6e21f839b80d20e6e59d843880bf2fb402fc65700bf1b2c02fc6c500bf1c2c02fc20f00bf02ac02fc05f07372fe41cdc99d073726541cdc6d707371b4c1cdc3570737283c1cdc39b09af0d1c26bcc0709af210426bc191098d0e6e5fc839b8cea0e6a02fcbe700bf133c02fc15100bf0ddc02fc3e500bf021c02fc2a300bd133e0a884cf97da133e4cc84cf97f2133e36284cf87ca133e06484cf97ce133e04384cf85460c52173c35305cf116c173c4b905cf2cdc11b42e597da0b9615382e587ce0b960a8826885bf0e1416fc24b05bf31643f9421590fe22b2107cbed041f3004107c3e7041f0a9c107c15104d105d63e284c681570b94055c15301572fa4055c0ab02eb30040bac2a702eb0f9c0bac26917d902ae5ff80ab85ca02ae5f480ab8f0602ae3b780ab8f0202ae48280ab82a602ae48080ab86ee02ae30780ab85ce02ae60180ab85be02ae10780ab815605d611f8175842a05d62678175892205d65f68175878205d613481758f4605d63d281758f3605d61de8175896205d625e8175896a05d60ce817597ce05d60ba84d796a6135e04284d797de135e09484d78442135e0a584d6899f0ddc267cbe9099f183c267c20f099f0854267cbed099f2fa4267c657099f09a4267c19d099f0fa4267cb53099f2cdc267c2370a5d085611f8215848e08565f682158a3208561e0822c8157183c055cbe901570ddc055c0ab042b2b9410acbf9042b0f9410ac08d00bd02ae30780ab841e02ae5f480ab86ee02ae26780ab845a02ae10a80ab80be02ae25a80ab87ca02ae5fc80ab932a02ae0558535868e14d632b852e81572fe4055c675015720d4055c0ab06e514be13087fa842b080c10ac2150a31133e3d08bec841f083c5f442e785be0b9e17282e78c1e0b9e5f482e782a60b9e173820f896e083a173c2e505cf1e0c173c8fb05cf2414173c15305cf2404173c2e7099f1ba4267c377099f183c267c52b099f2fb4267c7a1099f1b14267c22d099f2f9c267c269099f2fb4267c0c9099f2fa4267c377099f0f84267c3e5099f0c9c267cbf9099f2b94267c19d099f0fa4267c279099f21fc267c60f099f2fa4267c23f099f0214267c25b099f146c267c519099f04e4267c2d5099f22c4267c097099f0e1c267c1f7099f12f4267c03b099f00e4267c4cf0a5f1f140bc42e785ca0b9e3c182e78c1e0b9e0a982e7847e0b9e12d82e786ee0b9e29582e797d20b9e47d82e7920a0b9e06482e78dd20b9e5f682e78d8a0b9e13482e784a20b9e5f382e787c20b9e19382e78a660b9e09c82e781da0b9e12382e786820b9e1bf82e787d20b9e5f782e796ba0b9e59b82e790fe0b9e11b88b085cb0b94173c8fd05cf0b9c297cbd30a5f2f1c297cbff0a5f300c297c2df0a5f2fa4297c52f0a6b2fb429ac1510a6b032429ac251027114be297853597da14d632b85358a0e14d636585358d6e14d2297c3770a5f1834297c1510a5f14ac297cbed0977032425dc2690977094425dc4bb027114ae1d3852b880e111a283cbef0a0f21b410842e996b610fa173cbed05cf3004173c2e705d305445f442e7854a14ba172c52b05cb2fb4172c2e705cb0b7c172c2e505d30b54174c2e90a0f141c29ec8590a7b23dc29e4541846e1fda29ec3770a7b195c29ec0c90a7b1b2c29ec6c50a7b1adc29ec2690a7b094429ec52f0a7b2fa429ecbe70a7b04e429ecc010a7b2ffc29ec4b50a7b14cc29ec4b10a7b12f429ec2470a7b116c29ec3530a7b09e429ec87f0a7b0f8429ec4cf0a7b05fc29ec35b0a7b070c29ec2110a6b0cdc29ac3570e15133e1cc84cf824e133e23f84cf890e133e21c84cf825e133e1d384cf96ae133a299c3430a6713bc10d4531910214c62858531848e116a283c2e50a0f0b7c283cbed0a0f0b9c283c5070a631e8c298cbe70a6314c4299cc010a6709a4299c2510a672204299c4b50a67142c299c24708b514c616f853197da14c6173852f84d214be1f38be88a0f195c283cbff0a0f141c487452b97da14ae32b852b909614ae3d0852b921e14ae5ff850784c2141e3f98507898e141e4a7850689b70f9418a44bb87c20d021e9c3d3089112ae29d8c0288e312ec238c48b0a310c4e1898471843611c602184ee8833091c28c439b92ce0dca19fc4bf08310bf615b82fd856a11a217bcc0105ef0bf417641d989b6076625581d8858f12ac163c4db08e1058e19f816389b6058e17b81638956058a087c33f021f0bdc08741c585ee071619f82c682cf0cfc0b3c2f70389028e17b81668043008405141d180420e6a001c2f7000506ce17b81b283770bdc0dd4173867e05ca012c02503a1104617b841083bb136c0ee42dd867e0b721efc4ab07bd0fae26d83ea8a4b0cfc71d4517867e38f2011c0231cad0eb61f283ad875a0fa206ac9a701a90fa61f4851787ce116a06ac9a901ab266c06ac4b3088902c605880d581aa0492277c4ef0a3114561ab88ac8a27)))) (q (q (ReplayFast.packedGroup 6 0x7e4103c20708130e1c290411b9802046e56b811b97860d4a069c8d701a5030610480c18182046a202c455080b31bc22840d390da034a1ffc60b09f90fae1f58bf087f32b7c1fcc913000d0fae42c81ee878f182c1e3439181aa0e461c88bf887c72fc41f1c78307bf2fc41efc8d708d10ade60182b7856e08021e9cbf107a723842344089811208721e0cc03078308041e0cc9b08a50d3e1a78518815f034c057c0af11610d3e64d851e839f073c5f441e39fb2078e0f281e383c609ea180c4e508ad0bd61a2820085cb103460241cd8a56073619381cd839a0b9622482e587fe081216dc35711550afe1cc82008533051414cccc7085d09ee059827b89d609ee80780bc84e7182c2504231826e03de07680f6842b079410ac0bd042b403c0f1c3d903c7078c10ac4d51fa5083e5ae812883bf235c0eec3571161076660081d9941e0bd20e7c137039f312418a41cd889a07366488444837b2fbc0decb5708bd06862628230806f00dc09040d3915e034e06988b081372f1c256401d980600765f3801d803600760cf801d856600761a2801d803a026a00dcbe70037067c00dc01b056506460e78524817301c405cc0b9098d058673b8161900639d205ed011017b077405ec3eb0179040e0818f9882bb17442234103926a3e5a037cbf900df01bc1e940d589ce03561398be6817b41bc1ef40ab90ea1172047c103011f06841a7400b8016023e3078bfe80172ffc005c3770017133c005c1510017002c047c9f1011f1114047c3e5011f2fe4047c99d011f083c047c4b5011f0354047c447011f2514047c94f011f2fb4047c0ab011f195c047c2a3011f08fc047c191011f1b14047c6b7011f0944047cbe7011f0cdc047c1bd011f023c05ec7a1017b058405ec7f3017b20ac1b9408f82a2023e064808f8272023e1c2808f8952023e1f2808f97f2023e25a808f839a023e3f9808f8fee023e003808f817a023e11b808f90c6023e25c808f92ca023e434808f90d6023e0ce808f86e6023e204808f8816023e047815d97b60576398815c839b12440e6c35b039b09dc28341bd95ca06f6123853282c32fb40b0c65702c31e840b0c7f702c30eac0b0c00702c30cdc0b0c965046d0576522816481331efc04cc7c101330cf411b400b847e002a02fc4cb0249002e267800b841e002e5f6800b8156002e1bb800b8cae002e005805f80be026612380998a3202661bc8099892e0266056809981321fda056c2a3078102660a880998abe026620b809997f20266566809995be08da02fcb2100bf13fc02fc2a300bf0f0402fc19108f1002e0f4800b82a2002e704800b804a002e28b800b8046002e172800ba1b6002e107800b97da002e770800b8156002e7ac800b9b5a002e02f800b8922002e3d0800b8f46002e3d2800b8f36002e747800b97ce002e151800b810a002e285800b870a002e0c8800b8442002e12d800b8952002e72d800b9df2002e736800b86f6002e1be800b8042002e728800b8366002e734800b9d12002e1c4800b87f2002e056800b890a002e244800b84f6002e24f800b8562002e0e1800b839a002e001800b9db2002e790800b9d06002e865800b9806002e1f1800b837a002e778800b879a002e1b7800b872e002e0e7800b8792002e76a800b8a4a002e0ea800b9dda002e726800b82be002e1d2800b9cca002e00580998382026673f809982b602661b680999f22026676880999dd202661d08099837202660ac80999f1a02667d5809987aa026604c815d896e09a204cc2db01330a8c04cc0850133088404cc09902bb0ddc0aed00702bb42b40aec4c502bb10940aec16102bb2fe40aecfe302bb049c0aec39102bb052c0aec47f02bb3e240aec12902bb146c0aec48702bb3e9c0aec4b902bb0c040aec09502bb3f140aec45702bb3e5c0aec3dd02bb25c40aec96d02bb3e840aecfcb02bb3f040aecfdb02bb3f5c0aec3db02bb0f640aed01102bb403c0aec1dd02bb07640aed00d02bb077c0aecfd302bb3eec0aecfb102bb0ed40aec43902bb2cec21f40ad854602b610780ad97da02b65f780ad90da02b621280ad83a602b622f80ad96ba02b65af80ad846e02b61cd80ad86ae1b2a02fc0ab00bf017c056c0ad02bb12a40aec2a302b902ce85680b3857e0582056c0ab015b2fb4056c20f015b0b94056c05f015b1ba4056c657015b1b2c056c6c5015b1adc056cbe7015b0544056c0ad01672fbc059c29901670e14059c25b01670ac4059cc03016702cc10acbf9042b331c10ac007042b0854202cb53080b2d54202c237080b0494202cb471151085635b82158d9608560648215880a08563dd82158f860856094821584d208561288215896a08561f08215833a085609c8215887e085607a82158682085610a84b3829212ce5d284b382ca0492003caa9000f2cdc003440591621016454840590fe10165a38405880a10fa22ccf9908b324c47cb4165941e05964b2845881670f94059c08702c902b605580ad815a02ce151815c815b2fb4056c20f015b0324056c151015b135c056c45d015b2cdc056c25b015b22c4056c237015b1efc056c7c1015b2d74056c0ad01670a64059c27f0167094409c40ad815a02ce0a880b388be02ce14d80b3854602ce40580b3816612ce60384b3932a12ce259826889af21b45f6439b90da22c202fc4cf00bf) (ReplayFast.packedGroup 6 0x45408dc101023707d408dcbe70237046c140cbed05032fa4140cbef050321b4140c3bd08b9065607681948237300408dc56702370ac408dcbe90237021408dc2a3023731c408dc15102370f9c08dc315023704cc08dc2f7023700cc08dc0c70237155417a410197d2040608d810182023002129c31504a704cc129c253050300cc140c0c7050321b4140c3f1050303cc5f7411b8546046e555811b8cae046a08acbe9022b0a8c08acaab022b195c08acc03022b045408dcbc30237040408dc45b014f128c053c0a7050104565f48115980204065f68101854604060a8810187ce09a2058cb5b01630efc058c23701630e14053c2410fe9002e00580a797d2029e0a880a797da029e5f480a78546029e1f2826880170984005c25b001731c4005cbed0017002c053c0a701632aac058c0b10203040408ac22b1101040632b810197d204060a8810197da04061518101966e04065fc810195560406120810190b204061c28101895204062788101846e04061d58101897204065f481018546040659c81018192040643f810184a20406134810182720406254810187ce040608d81019806040617c81018562033607680cd842203362578326816309e4058cc0101630a94058c0b1019b130414a40b1980202c61f38be8814f2fa4053c153014f2fb4053c2a3014f0544134400b8016029e0a980a797d2029e5f680a78546029e0a8826880170984005c26300172fa4005c00b014f2fb4053c2a3014f02c4053c279014f31c4053c2cf014f3004053c0a7019b133428040a797d2029e3e180a78f76029e5fc80a78806029e60080a789d6029e15180a7913e029e44a80a78dae029e36980a784f2029e1de80a788f2029e12080a790b2029e42e80a7819a029e08080a78132029e053835082032fe4080c6d30203040408acb3d022b110c08ac357022b259c08ac95f068d029e3e180a78f76029e5fc80a78806029e3df80a7846e029e04c80a7822a029e0538372822b300408ac4c1022b0d5408ac4c308ad029e08280a7861e029e57680a7822a029e60180a7980e029e15880a7814e1192167c263059f2fa4167c00b059f02c4167cbed059f31c4167cb37059f2ce4167c4a3059f08dc167c357059f0544167c2cf05a72fe4169c96505a70d64169c65705a72fa4169c15105a72fb4169cb3705a708dc169cb3905a70d5c169cb5b05a7128c169c2a305a7227c169c89505a72aac169c2d305bf067416fcbd105bf2f0c16fcc0305bf032416fc88105bf04e416fc2df05e30ac410842d397da09a2167cbed059f2fa4167c2a3059f0f9413440b184c202c655580b18cae02c663880b18fea02c612080b190b202c605882cf89520b3e0668be881630984058c65701632aac058c7f501632164058c241016331c4058c0b1059f2fa4066c2a3019b05441c240b184b602c65f680b184c202c613180b18cae02c655580b18fee02c643e80b1915e02c627580b1859e02c616980b18162033660080cd97da03363d180cd97ce033624880cd97d2033604282f081632fb4058c65701632aac058c7f701631e8c058cbe7016321f4058c7a501631244058c7f501632174058c84701630904058c6d701631b4c058c6db016313ac058cb3901630d5c058cbe90163002c058c0ad01630214058c28101630884058c3bf016302c4066cbc3019b2c4c066cc03019b0ac4066c2f9019b2fbc066c45f019b0334253c72d094f036c253c493094f301c253c10700010efe5af83bf96aa129a058c22101630efc058c29b016311d4058c0b1099313241a943bf84420efe13b83bf877e13ce17884f382a60d4a278c7f709e321f445844eb955613ae42784eb8f4208aa273d00909cf0ddc80344d797e2135e46b846689ab2d2c455434d87fe2fda089c45b0227044c1a64229980208a61a68229999a08a224dc49b1801133e7d084cf87b2133e7e08fd689972fc4265cbc706690c66600831997a6116a13cc2790631037e5f780df84e2037e06f84f2896f089c25bc5670535006600c812680f3300c03cc079096f158c097411d97de047646b811d90da04761bf811d823a11aa25ac035096b305c01640df81be11aa035c4c109e900de039803780d600da175c04105d70904175427582a609d61f2827587ce09d65fc827584ea300216bc2d7096b090425ac5130305123e16b848f8482123e0f7848f88ce123e662848e85b3010416cc2d908d112ce5e984b3942e0d4a034c2ad00d304bc034c06908a912b61da84ad8cae2fda0a9c15317d1110621984419966110200ac00f002b005460244ab97a607ba250cfb3094313a47d8444d889a2fba07ccbef01f303e4250cb5d09e5121e123848796ee130a0fdcb5d03f72d5c0fdc4ab03f5114e1a084538242114e5f7845381da11365ab844d91b60a6a212cbf1084b060c212c19d084b144c212c8d7084b2384212c399084b1094226cc03089b14e4226c407056d10965f7842587c210960ce8425868210961cc8320881722bc205c40b0fed02fe05f8c06849707ec125c24b07e712a41c2431b98020c6e304831a85cf0b9c6004023804639ba012c0250a2d054e25a815387e63002020c7850083054c5f8403d807a010204dc09b1801001e3d28006881b14345f4433985520ce21fcc7a507f105965ad816488072b54201440b845e102e1bc8438840f)) (q (ReplayFast.packedGroup 6 0x2e5f6800b81f6002e00580df97de037e43680df8d96037e36280df97ce037e07f80df81ce037e07e80df872a037e12080df822a037e12380df890e037e09a80df81be059622f81659012087a09ac4a9026b235c1c24115848204563dd81158d9604565f7811582a20456134811587ce0456436811586a604560ec811582ca04560ef838481ff1b1407fcbe701ff032407fc15101ff03fc08ac135022b021418a40ff8cae03fe07f8115822a05b6566816d815a300209ac657026b04d40b6c11502db2cdc0b6c3e7180104d65f78135815a017e600805f96ba0d4a005c2610017096c005cc710017002c02fc03300bf2fa402fc0fb00bf0eac02fc11300bf09e402fc65700bf054402fcbed00bf032402fc6cb00bf1b1402fc87f00bf2f9c02fc1dd00bf04d402fc08500bf0c5402fc13900bf05b402fc3e100bd04d63658135819204d632b813582a204d6073813581fa04d63dd813583da04d63fb8135848204d61bc813584a604d64258135849604d61c28135845e04d621c8135875e04d61d38135826a098e0ce826387ce0592129c24104a71b14129cbe704a70324129c26904a70944129c11b04a70f5c129c13904a70e14129c0eb04a723dc129c2050815077636281dd97ce077643f81dd8192077613c81dd8cae07760a881dd848e077607f81dd83ba094e07e82538f76094e0f682538fee094e120825386f2094e20c82538636094e572825384d2094e08d82538862094e1c2825391ee102a0eec24703bb195c0eec11503bb2b3418d416d87ce05b60ce816d980205b65ad816d966e045207dc15101f72fb407dc15304d1037e07380df81f6037e3dd80df81be02ba089cbed0227044c0b6cbf9014d044e0fa811397ce044e0428113847e044e24c81138cae044e0a8811397da044e134811382a6044e1f381139802044e2988113822605b61fc811482cb30040b2c4a902cb0b9c0b2c3bf03b900ce0198be881eb131407ac36b062502b615380ad82a202b61f3826880672fb4019c033015b3004056c2a7015b0544056c3e704d100ce01980ad97da029e15180a782a2029e1f2826880670a8c019cbed00672fe4019c3f900671b14019cbe700671b2c019c6b7006731c4019c25b006700cc053c491014f1e6c053c7a1014f2204053c87b014f08fc053c3bd014f029c056c247015b12f4056c085015b0884056c0ad01eb070c07ac22501eb052c07ac12901eb03d40b2c43f02cb054c0b2c15104d103d61cc80f599aa03d625c80f5825e03d629b8c02815b2fbc056c0ad01eb2d7c07acb5d01eb0d5c07ac125019b08dc066c4d5025102b623a80ad82a202b2019cbed006731c4019c23f006700cc066cbef019b09bc066cb6f019b2fbc066c86d019b0544066c0ad019b0a6c063c6c5018f2f9c063c6cb018f1adc063c0c9018f0214063c269018f033409c403384c200ce131803398e200ce12d8033847e00ce063803397da00ce5fc803387f200ce35b80338cae00ce01980f5856203d607a816582ca05b60a8816d870a05b6481816d920a05b622e816d898e05b61ca816d912a05b6385816d866e05b650782e882cb2fb40b2c3f902cb2b340b2c499022903d613080f584b603d663880f5847e03d606380f597da03d601980f582a203d613c80f5856203d636280f597ce03d606480f5870a03d648180f5845a03d607a816587c205961eb8165826605961288138826703ac099c34102670814080c539087100ce5f6803397f200ce1fc80338d8a00ce5f380338d9600ce35b8033819200ce6018033978e00ce66a803382a200ce0568033870a00ce080803384f200ce5bf8033970200ce43f803381ea00ce019811a81eb02140e7403387ae00ce1f0803397f200ce32b8033810a00ce09c803381d600ce07a8033868200ce1028033829200ce2058033824a00ce3df80338f8200ce11b803392ca00ce0b2803386e600ce5218033975200ce41180338cf200ca08dc3d702370f8408dc085023704e408dc0eb023709dc08dc3410237081408dc21f02370d6c08dc4bd023712c408dc17f0237049c08dc47f023714fc21c410197da04065fc810187f2040632b810189320406080811580e21502080cbf902032b34080c43f0203054c13440c797da031e36280c797ce031e06480c79706031e13780c797de031e0a880c787ce031e04281ce81633eac058cfc301633f14058cfb1016313a47d240ad91fa0fca053c23f015900ce1f2803387ce00ce5fc8033980200ce19e803396a6115a005c00b0067054c019cbed00672fa4019c2a300670544134400b801600ce130803383ea00ce5f3803384b600ce24c803382da00ce5f68033955600ce32b803398e200ce5f48033854600ce0428033822a00ce08d803382a200ce0538033806602c65e880b1979e02c606380b187ca02c61f380b197f202c621f80b187f202c605881018d9604060928101829204060648101864e040609c810181d604065f7810190da04065ae8101846e0406094810196960b6a063cbe9018f0214063c25317d900ce32b8033955600ce5f48033854600ce053803382a200ce080803383ea00ce5f38033810a00ce5cd803388b600ce1cc8033850200ce158803387ce00ce18a8033826600ce01980c7818e0b3e07982cf868a0b3e09082a58a72080208dcc010237098408dc00b0237) (q (ReplayFast.packedGroup 6 0x2f44086c10d02c72fbc0b1c1630323235c0c1416397e22162086c29d008d017e0678298808f0644023c0ad008f017c023c191008f011c086c163021b300c086cc01021b0ac4086cbef021b0ad4086c86d021b12a4086c151021b1b14086cbe7021b1b2c086c0c9021b0214086c0c7021b04e4086c2f9021b11ac086c211021b2dbc086c4b9021b02bc086c357021b02dc086c2d1021b0434153c129054f11743d2405f8322017e023805f82c6017e601805f8562017e5f7805f856a017e436805f9802017e56b805f8952017e0a8805f8d96017e35b805f83b2017e092805f815e017e1ab805f8292017e168805f821a017e134805f97de017e600805f8192017e0a9805f87c2017e1d6805f80be0a9e59b82a782520a9e12882a7816e0a9e09c82a781ee11aa0b1cc0102c72b5c0b1c19102c705440b1cbc302c7058c153cbef054f2d5c153c19d04d1058e0c881639802058e56b816382a2058e02381638556058e13481639786058e25481638d96058e35b8163875a058e0ce816390fe058e1df8163824a058e1ab81628323011c0c8cbf10323238c0c8c191054f0f9c153c2a7058f32fc163c467058f010413442a797e20a9e47182a785b209a20c8c04703232fc40c8c8e3032330040c8cbd10323060c42c4163968e22b207fc7f701ff1bac1cd404784a2011a06ac0d501fd045608a8190821f0454087c0d5021f139c0b140fd81fa043e08a810e838b04540e24167822a059a0ddc115037504ee08a813a836303540d842a581aa0f3a0d1c0fd0345008601082a581fa0fda147c0fd051f00841fa428381fa3b42140c0d51f11008e0118e86804b0094729426d80463a22131c0fd1da9098607e8ed8849f03547c5418781aa3e3a096c0251ca1011e0c38047808e04b6064812d825a093e1f3824f862a093e020824f82a2093e5f8824f997e093e0b78466844f09e422e419597de065603a8195844e06562948195849e065623181958e660652096c187025b3004096cbd1025b2f0c096c12d04c31274601418784a2061e02381878192061e0c3826187ce098618a826182a209865f8826182de0af210cc15104332fc410cc85302a9061e02381878192061e10c818782a6061e18a81878082061e0a883ea82fb05f40c3c187024d094e13c8112849f3004127c279049f1634127c45d049f1e94127cc01049f0a54127c3a9049f149c0e94219980208661cc821995ae0d4a023c219008f2fc4023c151008f011c127c385049f08fc5f841f5980607d61f081f583ea0c9a125cbe7049700e4195421997fe086606482198c16086610c824b9796092e5e8824b997e092e600824b87ce092e056824b850e092e294824b84a2092e1f3824b8676092e098824b842a092e5f7824b91ae119a10cc0c904330864125c0ad04970944125c33b07d5086630582198d96086606482199802086656b8219849608660a8821984b6086612882198432093e18a824f8272093e0a9824f875a093e1f0824f90fe093e59b824f842a093e5f7824f83b2093e02f824f846e077a125c25104973004125cad704971adc125c6cb0497092c127c60b049f0324127c3eb049f0104127c315049f04e4127c3e1049f0854127cbef049f0764127c125049f0524127c327049f2164127c03b0849016e2aa805b80c2016e105805b8402016e02d802884970f4c125c0410497094410cc6cb04331adc10cc0c904330c5410cc1390433067410cc3ad04330f5c10cc3e1043321fc0ee42159806085607582ce83eb0d1415241dd96aa07762578452808f183c5ff40438086011e023829283a30fbc19940bd89ce02f67d580bd9f4e02f67e280bd9fb602f61ed80bd82e202f605e81d1858e074680781d18942133a0e1cc01038717a414741619f4205867dd816189ce05820d3c26d17d905b6088842282c33f6410a408d811a0586193835e811b101c1b0402180460086046802182da00865f78021804205860b08e8e82db008c0b6c49f0119008e0128023804605b6728837a81fb12245f640d5872203565fb80d581aa03f607e8bf8811b3a1c0e8407b898a01ee0a8807b97e201ee1f2807b826a01ee03d808d97a2023642c815480f72ffc03dc07b011b2f9c0fa407b853a01ee046807b8be201ee07a807b848201ee1b5807b80f605b6248816d870e05b6116852280f70a7403dc08d00f717c403dc0f500f708cc03dc36b00f7051c03dc14f00f7086403dc28300f701ec0b6c1c302db11f40b6c52302db13840b6c2ad02db30140b6c30502db07d40b6c18f019105960a8816597e205964258154826b300409ac5eb051d009601281159c1604560208e0882272fb4089c7a1049d03fe27380ff97da03fe24480ff9dc203fe73f80ff835603fe76a80ff9dda03fe1d280ff838203fe0ad80ff9f1603fe16380ff9f1203fe0ac80ff837203fe17180ff874203fe0d384de81fb0d8c07ec2ff17cd03ee74180fb9d0a03ee73b80fb9cca03ee40780fb89a63932073cfbf01cf3e84073cfdd01cf3eec073c17103c500ce059839680172fa4005c2a300172fb4005cbe900170544005c00b00672fe4019c0c900671b14019cbe70067021c019c3e50629002e130800b8066002e5f4800b8226002e5f6800b8016220206fc537025d002e130800b98e2002e12d800b8066002e5f4800b8226002e13c800b82a2) (ReplayFast.packedGroup 6 0xc461d9831186ae0c463858311866e0c465fb831186e20c4617d83118a460c460f58311803e0c4218dc0c906371b1418dcbe70637021418dc131063703ac18dc4bb0637073418dc5390637101c18dc503063711b418dcc7508a10bd65f782f5808e0bd60a582f58d6e0bd636582f597e20bd660082f581be0bd65e382f597a60bd636282f581920bd60c582f584a20bd65f882f585f20bd65f782f5835e0bd609882f585ea0362041c4e10107138c041c5b301073014040c439010301840c740438086020615680818102020e041839285eb053417acc4d05eb010417ac0f305eb03ac17ac20505eb300417acae505eb2f9c17ac2f506370bdc18dc32d06370a1418dc43f0637283c18dc1250637083418dc22306370bfc18dc23b06372fdc18dc337061f195c187c6db0e150bfe2dd82ff89f2113a106c20d08110bde0a782f7989a0bde07982f781d60bde10282f781c60bde07782f785ee085217cc84b07190bde5f382f785ce0bde27082f789c60bde26c82f7870e0bde60282f7831e0bde18482f780c20bde11282f788720bde0c2822285eb2fc417ac8e305eb119c42542bb89c20aee1b2851a81b304c406cc0f301b303ac06cc20501b3038c06cc0ef01b3300406ccae501b306bc06ccbe701b30c5406cc1cd01b3105c06cc15301b30c9c06cc37701b30dc406cc37501b30d9406cc42101b310fc06cc14901b314e406ccbf701b30e6406cc12501b307d406cc45101b3036415dc2bb05eb110c17acc0505eb245c17ac387031d062e5f8818b9802062e06f818b978e062e5e9818b8296062e023818b835e062e362818b97ce062e064818b810a062e098818b83160bd613a82f585d20bd663a82f58ae20bd614282f584360bd61ad82f5897a0bd60bf82f5870e0bd60eb82f588fa0bd628d82f18a6e0bc6216846c85d301dc174c27705d3086c174c35b05d312c4174c4bd05d305fc174c38705d3075c174c47d05d3146c174c53705d310b42284275819209d6362827597ce09d60428275826209d60758275980209d625d827584d209d60e682758a7209d6203827582a609d621f8275873209d603b827588a209d613b827589f2086a0c5c0850317091c0c5c2ab031711fc20d40df97e2037e06f818b831609d6120827591ae060a0c5c0df0317062c13ac27505d309a4174c04107bd062e362818b97ce062e06f818b83160ba613482e980820f7a0c5c08503170fa40c5c2470317062c13742e78a360b7e216845481bf2fbc06fc2df01bf300406fc22901bf0e6406fcbf101bf06bc06fc6c501bf2f9c06fc0c901bf021406fc13101bf03ac06fc0df05cf0b5c173c2eb05cf07d413440df8d8a037e5f380df810a037e5f780df81be0b9e23f82e789160b9e0eb82e784ea059206fc6c501bf2f9c06fc08501bf2fbc06fc2df01bf300406fc22901bf0e6406fc14b01bf011c06fcbf101bf06bc06fc2ab01bf0fa406fc26901bf0af406fc8e301bf059403bc07701bf12f4086407783ae01de03b80de849b14ec126c38b049b0934173c52d025d0b7e11482df82960b7e35b82df8d960b7e60082df97660b7e5aa82df857a0b7e09282df829212ea0a5cbff02972fc40a5cc010297300c0a5cbc7029706bc0a5c14b05bf09e416fc88105bf21fc16fc2df05cf0904173c18305cf08b4173c8db05cf0b4c173c1cb17dd0b7e60082df82960b7e5f882df98060b7e5e382df81260b7e09c82df866a0b7e5ab82df80820b7e0ce82688273300409cc87f0273220409cc27902732fc409ccbc7027306bc09cc2df17dd04c6098813885bf2fc416fc6c505bf2f9c16fc08505bf072c16fc2d305bf11fc16fc48b05bf08b416fc84b03af08940ebc1d705bf05fc1ad42d397e20b4e1c582d388720b4e11782d391c20b4e1e982d18dd222b20e5c6c503972f9c0e5c085039703240e5c3a703970ebc0e5c4bb03970d04098cc4d0261024e6008093966e024e43f809384f2024e0238093835e024e362809397ce024e123809395ca024e5bb8093843e024e1a18093810a024e10b80938312024e04981cb97de072e46d8474812713bc049c1cb01270894049c47d01271484049c09305a310e4168c3a705a310ec25d414b97e2052e600814b9806052e5e3814b8d96052e35b814b8452052e5ab814b96aa052e5f7814b824a052e0a4814b82960b4617584ba8297300c0a5cc0102972fc40a5cbc7029708a40a5cb5702972fbc0a5cb5302971b140a5cbe70297052c168c3e905a32fc4168cbc705a32384168c2bd04d10596064816584a205960b2831483af08940ebc12703af12c410d414b848e052e56f814b95ca052e10f814b810a052e10b814b8312052e112814b8296075e24c8128835f182c5ff40d59dc203560d980d58592035608a80d5804a035673480d584da035672680d59cca035674280d5835e035613080d59de2035601080d5879203560eb80d5854a03565f780d59e42035624280d5893e03560ea80d5800603560af80d5827603560c380d585ba03561fe80d4819b1264066c45d019b1e9406642cf847e1062163c23f05550ad625a8be68557091c155cae505571484155c3870557021410b410d8312085a023c047021b0aa4086c047021b0a8c08642a798020a9e5af82a7941e10fa0c8c92d0531058e5fb81638e16058e0688298821b3004086cbf1021b))))) (q (q (q (ReplayFast.packedGroup 6 0x12f40bbc1f702ef062c0bbc7a102ef212c0bbc3f902ed062e097818b8a6e049a0bbc14102ef05e40bbc07102ef06b40bb40b997ee02e60a980b9869e02e629080b98a2202e61ba80b986ca02e621080b989c602e621980b9818202e61d880b9840202e660280b981a202e606780b9905e02e641580b98a7602e646b80b9809202e605c88ac809b2fc4026c8e3009b21b4026c46b009b2084137400f8106003e5f8800f9802003e06f800f97a6003e0a5800f8d6e003e365800f808e003e0d7800f8d8a003e5f3800f8192003e0c5800f810a003e098800f83ea003e134800f8082003e0a6800f801e013616f804d97ee0136155804d86f2013632b804d809a0282155c14d05570104155cbe7055706bc155cc0105570aac178c2a705e30494178c33705e31b6c178c70b0cad0b9e1a182f285bf08ec16fc3b505bf0bfc1ff428f97ee0a3e32b828f8db61c2a095c1b902570564140400f829a003e020800f97e2003e600800f978e003e0d7800f97ce003e178800f801e04ae1bc812b891604ae24a812b97ee04ae32b812b805e01361238310805f0214017c343005f14cc017c2ad05bd003e0a3800f829e003e0a6800f8082003e5f3800f810a003e5f8800f9802003e155800f85ce003e147800f854e003e270800f89c6003e272800f842e003e110800f824a003e25e800f805e003e156800f980a003e0a0800f801e01360e3804d8256013601a804d856a013602682f597ee0bd646b82f5866e0bd623382f582c60bd638582f5908a0bd642b82f580e20bd636a82f596ba0c8a178c14d05e30104178c1f505e32fc4178cc0105e32f1c178cbd305e32f9c178c8e305e3119c178c2f105eb0de417ac48b05eb125417acbf705eb195c17ac3f905eb0bd4188c2a7061f0494187c33702c50bd612382f596e20bd610f82f590da11d2178cbe705e30214178c1af05e33004178c2ab05e30a9c178c12505e30a3c178c21705e30884178c8e305e30534178c04105e30bc417ac23b05eb146c17acbf705eb10b417ac65705eb0cdc17ac40505eb058c17ac7dd01a50bc625e82f18ba20bc627c82f1855a0bc622782f182820bc60e382f187720bc61da82f187020bc625682f188c20bc65fb82f182c60bc65ae8070851f12440d341f597e207d660081f5978e07d65f381f585e207d60c481f5980207d624a81f597ee07d624b81f587f207d624581f586f207d61f081f582a607d60fa828f91ae0c3a0fac8d705e906261f0818982a606265f38189810a06260d78189980206261558189854e062621f8189824a06261cc818996ba06260a4818983ea06260c4828f81ee0a3e10b828f84420a3e125828f897a0a3e5fb828f866e0a3e46b828e85e30f84178c15305e32fc4178cc0105e306bc178cbe705e3238c178c2f106230de4188c4970623122c188c49506232fdc188c3f906230bd418740a1843e02861a180a1814211f2187cbf7061f195c187cc01061f0fe4187c2a7061f10fc187c125061f0cdc187cb5d061f0524187c299061f03dc187c92d061f04a4187c875061f1e6c187c46b061f02dc3fb42f5848e0bd65b882f5843e0bd6436847485e32fc4178c8e305e30f84178c15305e32f9c178c08505e33004178c2ab05e30a9c178c43f05e30494178cb5d05e30524178c32705e303dc178c18905e3085c178c22105e3092c178c4bd05e32fdc178c337051f2fdc147c325051f0fe4147c1d3051f11ac147c875032301c40c8c1910251062624881a681070944041c2f501070624041c0470107037c041c0e30107052c041c6b701071b2c041c6c501070324041c08302610936030843881072fbc041c0f3010703ac041c205010703bc041cbf101070104041c48f0107051c041c14f01070534041c2f901073004041cae5010706bc041cc65010707f4041c1e701070ea4041c24d01070cb4041c43f0107283c041c12501070524041c3410107020c147c523051f0dc4147cbf7051f0cdc187424d85260936439845c83132fc40c4c0df03130bd40c4cc0103132fbc0c4c14b031306bc0c4cbc703132f4c18d40e38482038e5f780e3808e038e0a580e3a1b6038e35b80e38d96038e5f880e3835e038e0f480e39802038e5e380e38706038e86580e3872e038e05980e397a6038e83580e39eae038e6f080e38d8a038e5f380e38192038e04280e38396038e11c80e38486038e11980e398ca038e09880e39cb6038e18d80e38082038e03d80e3891e038e23380e39fc6038e071818988fe06262458189845a062611283a881c70534071c04101c70214071ce8f01c72fbc071c0e3031315c40c4c28503130d6c0c4c387031305fc0c4c189049b148c126c2f1024d038e6d680e39e42038e5f780e3893e038e01180e38712038e13080e3851e038e24280e38822038e16480e3822a038e01280e39cd2038e74180e386de038e13180e39de6038e1e880e3854a038e071824d81de0936161824d842a093612683119df20c461be831186f60c4646f831191ba0c461e4831180060c46726831183aa0c4609d83119cca0c460af831185ba0c4673f8311830e0c46171831186da0c460d1831185060c4677783119dd60c461d2831187420c460e0831183720c460ad831182b20c46127831185020c467d5831187aa0c4605e83119f9a0c467e5831189060c46239831192c6) (ReplayFast.packedGroup 6 0x1d406fc31501bf0f5c06fc0df01c72f9c071c20d01c709e4071c43901c70ed4071c43101c70814071cbf701c71464071c51b01c700ec071c03901c712f4071c1f701c70ab4071c03501c705e4071c1a901c7212c0ba409997e20266362809997ce026636580998192026604280998262026606a80998082026626580998132038e11780e38a76038e46b80e3857a038e45680e397a6038e1ab80e38422038e14480e384fe0bda04cc0c901331b1404ccbe70133021404cc131013310e404cc1cb01330e0404cc43b013310a404c40d58192035636280d597ce035604280d58262035636580d580ea035618a80d581aa037e11780df8a76037e46b80df8422145206ac3e101ab0f5c06ac08501ab10e406ac3a701ab0e0406ac43101ab107c06ac4530133146404cc51b013312f404cc3870133088404cc1d3010711ac041c46301070e6415b405d98020176007805da196017659b805d9102017613c805d82960176161805d808e01765f8805d835e01760f4805d9eae017686d805d9bc20176362805d97ce0176064805d97de017602e808385f2020e041809984060266098809980ee0266079809981d602660208099989a02660a68099891a02660998099840a02666d6809997a602665e38099872602661c58099a0d602661c1809985f6026618180999df202661cb809997ee02667d880999fc602661be80998166026612080998472026672d8099872a02661bd80998a120352041c25101071b14041cbe70107003c041c27901070324041c1310107011c041cbf101070174041c2f9010706bc041c14b01072fbc041c0f3010704cc041c0eb01070814041c0830133313404cc39301330bec04ccbf7013310e404cc53701330c0c04cc30b01330c2404cc0410133083404cc2250133088c04cc4b10133049c04cc1410133300404cc27901331b2c04cc04701332fc404cc1af01330e2c04cc439013308bc04ccae501332cdc04cc87f0133220404cc14b0133059404cc84b0133195c04ccbd301332e0404cc4670133061404cc8df0133146c04cc37701330ec404cc443013319e404cc09901bf1ff406fc2db01bf259403840838296020e007808397e2020e0d7808380ba020e17c808397de020e13c807480ef04c403bc31500ef03cc03bc3e1026501d60e58075820212ea02ecbef00bb003c02ec87f00bb220402ec27900bb052c02ecbf100bb06bc02ec1cb00bb017403ac24100eb038c03ac22d00eb055403ac1ef00eb0b4c03ac78306350176064805d8d8a01765f3805d810a0176098805d97de01760e5805d801e017613c805d82960176023805d835e017609c805d809a0176174805d850a01762b8805d843601761ad805d897a01760bf805d83ae017623e805d8a6e10e2026c0c9009b1b14026cbe7009b0214026c131009b03cc026c4bb009b09a4026c11b009b0174026c539009b101c026c077009b04cc026c46d009b13dc050400f97e2003e041800f801e0136120804d809a01d6020807591ae119a026c6cb009b1adc026c083009b013403ac00f00eb1b1403ac0c900eb01d406fc25101bd03c66c980f18dbe365206fcc0101bf2b9406fc2a701bf049406fc14901bf0c5406fc15301bf0c9c06fc43f01bf2d7406fc03901bf090406fc23901bf319406fc1fd01bf079c06fc3a901bf092c06fc17b01bf1fcc06fcbf701bf2aa42764075819201d61288130809b003c026c241009b020c026cbf1009b013403ac04100eb235c233407380e601d603a82b6809b003c026c0c9009b1b14026cbe7009b0214026c131009b3194026c241009b020c026cbf1009b3004026c0df009b2f1c026cbd3009b052c026c1af009b0c6c026c04d01e3122c078c50f01e308b4078c1cd01e321ec078c7a501e30ea4078c0ed01e3074c078c8d708d50136134804d87c201360a9804d808e013635b804d8d9601365f8804d835e01360a5804d9802013606f804d97a601365e3804d801e013618d804d84720136064804d8d8a01365f3804d810a0136098804d98ca0136120804d81060136078804d824a01360a4804d864e013607b804d8242013621f804d96ba01360268177849605de192817797ee05de19b817787f205de0ae81778f3607b2090cbe702432b34090cb7102430134090c35b0243092c090c32502432fdc090c33702430574090c8750243202423140f197e203c60d780f1829603c660080f181be03c65e980f1978e03c600780f1863603c606480f18d8a03c65f380f1810a03c609880f1810603c65af80f18e660dfa026c491009b0e1c026c523009b1174026c371009b21d4026c1b517ed003e041800f801e013602680f1808203c65f880f1909603c646b8466804f03c4013c0e9004f009c090c12102ef08140bbc24d005900f6072803c82bb2fdc0aec3f9032102e611d80b9876a02e61b8815c809b1b2c026c6b7009b020c026cc01009b003c026cae5009b0a9c026c125009b0524026c047009b2fc4026c2f9009b037c026cbc7009b052c026c1af009b1b14026cbe7009b0324026c085009b0834026c4bb009b09a4026c131009b054c026c3e5009b0f84026c327009b10fc026c0f7009b0384026c03b009b00e4026c0e9009b092c026c329009b0e64026cb5d009b00d4026cbf7009b245c026c65b009b0cdc026c04d017302e40bbc4b102ef)) (q (ReplayFast.packedGroup 6 0x3f5c026cfbf009b3e94026c24f009b056c026c1c1009b0e94026cef9009b0e2c026c07f009b0964026c13d005100ae5fb802b8cae00ae027802b97e200ae362802b819200ae471802b8b8e00ae21c802b809a00ae43d802b88ea00ae03f802b805200ae0c7802b80560166160805981ba0166133805980ca0166033826a809b069c5f7403b97ee00ee092803b866e007e00f8bf6805f2fdc017cc01005f1b2c017c6b7005f08a4017cb5f005f0494017c337003f195c00fc15d002f1e6c055400f9802003e5e3800f96ae08a2005cbff0017003c005c01700171254005c00b17ed005e0078017847e005e0238017801e005e308801782a2005e60080178d8a005e5f38017802e007e1c2801f8016007e12d801f8952007e5fb801f8476007e1da801f86e2007e1ff801f80a2007e04b801f859e007e0f5801f80b2007e04a801f803e00be13c802f90fe00be59b802f887200be117802f8b8e00be036802f821200be601802f833200be11e802f8572153200fc047003f003c00fc611003f054400fcc01003f1b2c00fc6b7003f007c017cc03005f0ac4017c0b9005f2fbc017ca17005f0a9c017c86d005f10fc017c125005f0d5c017cb5d0199007e007801f82a2007e134801f9802007e0a9801f87d2007e66a843e802f011c00bc00f002f184400bc151002f300400bc017003f09e400fc87f003f2cdc00fc01f005f300c017c25b005f00bc01dc03b009b2fbc026c8d7009b03e4026cbef009b235c026c6cb009b0324026c251009b08dc026c131009b141c057403b84f200ee308803b82a200ee064803b84a201da017cc03005f0134017c0d517dd007e600801f802e007e43f801f801e007e0a8801f8126007e5e3801f8d8a007e5f3801f8d96007e35b801f8192007e042801f84d2007e098801f87ae007e1f0801f83ba067200bc047002f003c00bc611002f300400bc6c5002f2f9c00bc017003f300c00fc2c7003f007c017c02f00772fbc089402f980600be007802f82a200be600802f8d9600be35b802f8d8a00be064802f84a200be18a802f81b200be5e983e8803f003c00fc151003f005c00fcc03003f1b1400fcbe7003f011c00fcc01003f184400fc2c7003f1b2c00fc6b7003f032400fc085003f09a400fc131003f054c00fc319003f09d400fcbef003f0b540c44017801e005e0a880179802005e36580178d6e005e5e380178452005e5ab801796aa005e5f78017824a005e0a484ba801f2ffc007c14b001f1adc007c6cb001f011c007cbf1001f06bc007cc01001f1b14007cbe7001f0324007c00f002f220400bc87f002f017400bc017003f0de400fc47f003f122c00fc495003f0be400fc22d003f2fdc00fc241003f195c00fc085003f04c400fc1d7003f007c017c041005f0534017c4cb005f00ec017c8e3005f23d4017c02f00eb091c03ac1d9061d00be245802f814200ba01dc14d0077010401dcbf70077084401dc12500770cdc147401f8d8a007e5f3801f802e007e23f801f801e007e440801f845a007e120801f97e2007e17c801f8916007e042801f83ae007e24b801f86f2007e24a801f97ee007e32b801f8fee007e02e801f90fe007e46b801f8192007e362801f97ce007e042801f8262007e5fb801f8cae007e600801f8d96007e35b801f818e007e108801f88d6007e14d801f824a007e19b801f816e007e5ae815c802f017400bcbf1002f00ec00bc241002f005c00fc041003f235c23340178296005e007801790fe005e02e80178076005e120801780e6005e77080179802005e59b80179102005e13c8017808e005e5f88017835e005e7ab8017a1b6005e0648017802e007e101801f8262007e03b801f803e0c52039cbf100e708bc039c53b00e7235c039c2d109ad007e1f0801f87ae007e120801f84f2007e21c801f874e007e1da801f883e007e1c0801f88a6007e5fb801f8106007e3ff801f9002007e11c81b4802f090400bd0cb002f378400bc6c5002f2f9c00bc0c9002f021400bc239002f090c00bc233002f319400bc075002f09a400bc131002f3c7c00bc3e1002f0df400bc017003f10e400fc22f003f14e400fc8d7003f03dc00fc1fb0535005e1f280179fc6005e1f0801787ae005e72d801797ce005e04280179d1e005e161801783d2005e1d38017876a005e1dd8017886a005e21880178702005e2568017840a005e229801797ee005e7d880179b5a005e83580178a46005e6e380178fe6005e00d801781c2005e01c801781d2005e1c1801789c2005e1c380179546005e6028017806a005e1cb801786b6005e00f8017802e01ce0598073892601ce7cb80739c8601ce73b810e8077094401dc0470077300401dc1af0077052c01dc00f0077017401dc0c9007704c401dc279007721fc01dcb370077026401dcbf100771b2c01dc6c50077037c01dc0410077132c01dc03b00e708bc039c53b00e7235c039c4d700e70af4039c8ad00e7207c039c35700e72dbc039c73311a900ee0a3803b829e00ee020803b97ce00ee106803b857600ee5f8803b887200ee1d3803b887600ee013803b8a3200ee28d803b897a00ee0fb803b89c600ee156803b980a00ee23b803b806a00ee00b803b82f200ee425803b807601ce233807380e6081206fc0c901bf04c406fc87f01bf220406fc27901bf1b2c06fc6c501bf) (q (ReplayFast.packedGroup 6 0x1254004cbf700130fe4004c657001300a4004cbd3001300ac004c2a700130494004c01f00130cdc004c009005b2d74016c47d005b10fc016c153005b00b402cc505009f013c02cc04100b305340b1404f97ee013e14c804f925e013e493804f81a2013e5f7804f826e013e222804f8776013e027805982c601664058059900a01663c080598ede301a016cbe7005b05fc016cbf7005b0874016c1d3005b012c016c02d00b3245c02cc0c100b30ddc02cc97100b30c0428e402b97e200ae245802b892a00ae5fb802b87f200ae5f3802b810a00ae123802b96e200ae0158059843a01365f7804d91ae112a015cbef005712440d34029980200a61148029893600a65af801e803b2fc400ec00b003b0a7400ecbef003b003c00ecc03003b011c00ec60b003b1b1400ecbe7003b300400ec6cb003b1adc00ec0c9003b0aec00ec207003b00ac00ec2a7003b049400ec04d003b2f4c00ec01d00530104014cc4d00530534014c01500532fdc014c3370053195c014c6db0e150076600801d97e200765e9801d853a00765f7801d854e0076305801d97ce0076007801d98060076103801d8032007600e802983e200a6014805996ba007a014cbef00530a9c014cbf10053003c014cc0300530064014cbe700530214014c43f0053054c014c13700532fdc014c33700530494014cc0300532fdc014c6570053182c014c03d00530524014cbef00532fc4014c02900b3146c02cc37700b3016c02cc05900bb235c02ec86d00bb0d5c02ec42f00bb033c456405b8c16016e28d805b86ea016e15d805b97e2016e29d805b804e016e1bf805b81ee016e1c0805b8716016e030805b84aa016e12b805b831e04fa014cbf10053182c014c4f900531114014c38106fd00765f7801d854e00765f8801d801e0076601801d980200765e9801d8032007600e802996ba007a00ecbf1003b2fbc00ec00f003b300c00ec60b003b148400ec4e3003b0d3c00ec375003b0f1c00ecfe3003b300400ecbd3003b006400ecbf7003b144400ecbe7003b021400ec21d003b0a9c00ec125003b116400ec337003b3ec400ed0db003b07a400ec383003b432c00ec397003b02cc00ec0f1003b052400ec2bb003b3c7c00ecee1003b3a3c00ecf57003b378400ec43f003b054c00ec137003b00f400ec029003b245c00ec01f003b195c00ec441003b030400ec80f003b034400ece77003b013c00ec059003b097400ece5b0039016606980598fae09ba027c3bb009f0e04027c70b009f23e4230401d9806007629d801d8c16007601e801d89c60076835801d85860076085801d871600762dd801d8ba2007602d801d80fe007612f801d803a013e07b804f89ba013e6d6804f9b8e043a00ccbe70033021400cc60b003308ec00cc37100330ffc00cc08d00330ad400cc0970033136400cc4bd00310136365804d8d6e0136005804d853a01365f7804d80560136153804d808e0136305804d8d8a01365f3804d97e20136007804d98060136103804d85760136600804d8192013622d804d87d2013624d804d942e013600a801e805f0aec017c34f005f1484017c21d005f0dd4017c4e3076d00565f38015810a00563058015847600561ff801586ce005615a801589c6005625e8015829e00560a38015802a0ab2015c00b0057011c015c60b00571b14015cbe700572fc4015c29d00572fbc015c00f0057300c015c20700570aec015c08500573004015c24700572b7c015cacd00571064015c3ff00571484015c21d00570ddc015c375005700bc015c147005710ec015c42d00570134015cb710057013c015c0c900571b14015c02900572fbc015c02b00b3097402c402b97ee00ae48b802b97e200ae5f7802b801e00ae601802b89a200ae600802b8d9600ae35b802b8056017632b805d803e0176002805d80ba019646b8065893201962528065825201960388065820e082202ecc0300bb14ec02ec38b00bb0f0402ec06100bb01fc02ec19b00bb065c02ec1690b05007e5fb801f824a007e19b801e809b235c15e403b886204da017c047005f2fc4017c00b005f0a74017cbef005f003c017cc03005f182c017c247005f1484017c6c5005f2f9c017c207005f0214017c21d005f0f1c017cfe3005f0ffc017c419005f3004017cacd005f2b7c017c2bb005f1b2c017c6b7005f00bc01dcbd300772dc401dd06b007700ec026c04d00bb097402ccbf100b309bc02cc8d700b308dc02cc7e900b30e6c02cc6e908cd0136239804d97e20136005804d853a01365f7804d8d8a01365f3804d810a0136064804d809a016609b80598e660dfa026cf57009b002c026c29d009b3c7c026cee1009b0084026ce8f009b396c026c4d3009b04b4026ce69009b09b4026c389009b0984026cef1009b0f44026c2a5009b011c026cbf1009b2fbc026c00f009b300c026d0db009b182c026c1e9009b0e0c026d0cb009b0e5c026c04f009b3ec4026cbf7009b0dd4026c6c5009b2f9c026c207009b0b0c026c085009b3784026c0c9009b0464026c421009b10c4026cdc5009b1044026c2c9009b0454026c0fb009b0dbc026c263009b3bb4026c3cb009b0754026c15f009b061c026c3fd009b1004026c02b009b235c026c86d009b1264026c475009b04a4026c103009b3ea4026cfc3009b3f6c026c3db009b09ec026c3d9009b) (ReplayFast.packedGroup 6 0x2c4008c47300233f6c008c1710023396c008cf1f00232fbc008cf5700230044014c7f300532a8c014c02b00530b8c014c1a300530e74014c1b900530564014c281005302f4014cfe3005313141e3401197ee004678f801197de00467ab801197e20046422801190ae004647a801188be004614d80118152004606d80118e5200460298011871e004617180119f4a00460d18011805200461ce812a801f3d5c007c29d001f3c7c007c021001f3a3c007cc01001f2ffc007c60b001f007c007ce5b001f3784007c279001f0e2c007c3a7001f0ebc007c00d001f1044007c2c9001f0454007c025001f39a4007c26d001f0e24007c261001f3bc4007c3d1001f0a94007c3bb001f36b4007c3b5001f3ec4007cbf7001f12b4007c3b9001f2f9c007c207001f2fbc007c085001f14ec007c2c3001f2fc4007c1e9001f432c007cb37001f436c007c125001f03c4007c459001f000c007c3fb001f04ec007c173001f3994007ce85001f0dbc007c263001f3bb4007c3cb001f0754007c15f001f061c007cfa9001f3f0c007c05d001f0704007c15b001f093c007cfa5001f0184007c36d001f0a0c007cee9001f0044007c1b9001f0564007c281001f0194007c247001f2b34007cb7f001f0574007c067001f0e0c007c397001f003c03ad06b00db09f4036c43d00db090420c406797de019e5f8806791b6019e0de80678306019e404806784820872032c2c300cb07a4032d0db00cb3004032c02f00cb0e0c032c39700cb003c032d06b00cb1e0c032cbd300cb12cc032c42b00cb0bf415f402f97de00be5e3802f91b600be5ab802f889a00be15e802f833a08c2008cde100230eec008cdad00230e9c008c3af00230034008c003002304ec008c3b500232fdc008c3b90023182c008cbe70023081c008c08500233a3c008c39d0023068c008c37b00230d5c008c1c500230b74008c39f00230acc008c19f0023006c008c2e300230104008c011005f0814017c327005f39d4017c137005f0394017c1e1005f07c401740619cfe018617080619cee018673a806185ba018640784d280bb0f1402ecee900bb0dec02ec28300bb0b7402ec2e106d9016e600805b8012016e5ff805b8a76016e5f8805b808e016e305805b966e016e43f805b84f2016e005805b8192016e17c805b9096016e128805b803e016e1c5805b876a016e256805b97ee016e177805b9546016e02d805d84e20176109805d853a01760ff805d8a320176218805d884e017621d805d826e01761c0805d889a020a02dc00b00b70a745f7403b8076106202cc36b0341014e30580539cea014e0ed805383e2014e00e804f8a22013e157804f861a110a016cbf1005b2f4c1f1402b9cee00ae2498e7480532fdc014cfb100530e3c02c40278f0612aa00fc25d17fd005e1328bfe801f2fdc007cfb1001f1164073400997fe0026005800985460022006cdc7001b03dc6e24009808e002630580098016002660080098d8a00265f38009819200265f8800980120036120800d810a00360fc800d84720036121800d84660036632800d853a00365f7800d801e003600b800d9806003600f800d95be0036566800d80260036013800d876a00361b8800d892a003615a800d8a460036270800d801a00a61b38029808200a646b8466801b048c006c52b0019009e5fb80278cae009e0388027846e1fd2009cbf100272f4c13e400d82460036193800d888e0036006801380260cba00fcbf1003f002c00fc29d003f2fbc00fc00f003f300c00fc009003f08cc00fc243003f07e400fc6c5003f2f9c00fc085003f1b2c00fc6b7003f032400fc02d003f0a9c00fc02b003f009c00fc125003f2fbc00fc60b003f300400fc379003f125400fc50f003f2fdc00fc029003f007c027c657009f0cdc027cb5d009d009e5f880278016009e14e802797de009e00780279806009e06480278d8a009e35b80278d96009e5f38027810a009e004802783f2009e12180278466009e01680278056009e120802780b6009e43d802780e6009e013805386ce014e020805391ae119a013cbf1004f2fbc013c00f004f300c013c02d004f00ac013c2a7004f0494013cc01004f00a4013c01f004f2d74013c02700a70104029c8d708cd009e0a4802797e2009e3058027826e009e01e8027804e014e02e805391f2014e14d805381ee014e1c080538216014e222805380a610e202ecbef00bb2fc402ec8d708cd016e005805b853a016e0d38bee80a7014c02dc06100b7063c60240599f7e0582015c2a700570494015c1490057182c015cc0100572f9c015c1530057048c015c327005710fc015cb5d0057007c015c3b500570dc4015c2b50057111c015c00d0057004c015c40f05c9002602380098016002636580098d6e0026004802b805601665f8805990960166600805995ca016604d80599806016617c80598c16016602c805b84260ffa02cc7a100b3300402ccae500b30a9c02cc01f00b3300402ccae500b32d7402cc80100b3104c02cc43f00b325d402cc21300b3115c02cc4e50a4100b6600802d942e0c62015c00b00570a745f7401d8c1600761b5847080132fc4004c0470013182c004c00b00133004004c6c500132f9c004c6cb00131adc004c0c900130214004c29d00132fbc004c00f0013300c004c01d00130de4004c48b0013)))) (q (q (ReplayFast.packedGroup 6 0x6e456801b846e006e117801b8186006e065801b819e006e5ae801b823a006e21c801b88be006e054801b876a006e1dd801b895a006e082801b823e006e5fb801b8e16006e3c0801b8ede006e1a3801b932a0002006c005001b2fc4006cc01001b0024006cb37001b21fc006c84b001b003400dcbef0037235c00dc0f90037119c00dc23700231ba41cd400d853a002a002cbf1000b011c002cc01000b0024002cbff000b182c002cee1000b432c002cb37000b21fc002c881000b002c002cde1000b1b14002cbe7000b1b2c002c6b7000b0324002c05b000b3a3c002c085000b0a74002c005001b0de4006c497001b122c006c495001b08b4006ce5b001b076c006c4dd001b2fdc006cfb1001b2114006c857001b195c006c7f7001b0034008c00f00232b3411b400f9802003e5f7800f96be003e239800f9eae003e78f800f8042003e747800f83b6003e011800f8712003e130800f9de2003e1e8800f854a003e096800f9cd2003e741800f86de003e131800f9dda003e1e5800f83aa003e0af800f830e003e1fe800f8482003e161800f97e2003e0f4800fa1b6003e0ec800f8966003e5e3800f91ea003e835800f8706003e108800f88ea003e22f800f8536003e1cb800f9b8a003e054800f8e52003e208800f871e003e164800f9f52003e08a800f9f86003e726800f9fb6003e732800f82e2003e73f800f86da003e141800f9dd2003e1e2800f8382003e0ad800f849e003e7d2800f9f7e003e7eb800f83ca003e13d800f87b2003e7f1800f86d6003e262800f8a3a003e1c38088801b2fdc006c657001b2fc4006c857001b2114006c2c3001b3004006cbff001b182c006d0cb001b2cdc006d0db001b3784006c125001b0cdc006c299001b003c006c3bb001b0034008c16300232b34008cb77002323cc0b6400f9f62003e7ab800f9e3e003e011800f8712003e130800f9de2003e096800f9cd2003e741800f86de003e131800f9dda003e1e5800f83aa003e0af800f830e003e5fb800f88b2003e7d4800f9f86003e14c800f925e003e067800f818a003e078800f8042003e1e8800f854a003e1fe800f97de003e5f8800f83d2003e865800f97fe003e59b800f84be003e6d6800f82c6003e0d9800f8082003e3c1800f8ede003e479800f91fe003e164800f882e003e835800f8392003e08a800f9fc6003e7ed800f9c9a003e1ee800f87b6003e732800f9cfe003e1b6800f8506003e774800f878a003e0e0800f82b6003e127800f9f4a003e7df800f9fae003e1ec800f84f6003e1cb800f8706003e5ab800f837a003e0828bc0801b3ec4006cf57001b3c7c006c023001b0e24006c261001b3bc4006c12d001b39a4006ce83001b0dbc006c263001b3bb4006c3cb001b0754006c15f001b061c006cbf7001b1164006cfa9001b3f0c006c0f1001b0524006c021001b0f44006c2a5001b0ff4006c53b001b2fc4006c60b001b3784006c3af001b0eec006c00d001f36b4007c411001f000c007c2c9001f04ec007c115001f05cc007c2dd001f3994007c2e1001f0b8c007c05d001f0db4007c1a3001f0704007c283001f3bac007c39d001f056c007c1b9001f093c007c159001f3e94007c28100c9001614e80059e3e00165f7800597ce001604280059d1e001616180059eae00165f88005980200165ff80058c1600160f48005a196001659b800584f2001686d80059bc2001600f80058716001610380059cb600161d38005875e00161da8005877600162568005801a00165fb80059f6200166d68005882200161648005822a001601280059cd200160078005800a00462398011840a00461be8011803600460518011837600460b380119cca004617080119d0a00460d5801184c60046776801180ba00460e0801182b600461278011802200a61238029959a00a65bf802989a600a60368029a0d600a6014802b872e00ae1c1802b899600ae46d802b88a600ae020802b830600ae09b802b848200ae2188418805302cc014c41100530b24014c115005306ec014ce650053059c014c2e100530db4014c28300533ba4014c1c50053068c014c39d005306e4014c15900530a04014cfa700533efc014c02100530094014ce69005309b4014c38900530984014cef100530f44014c2a500533a14014c1ab0053098c014ceed00530f2c014c1d50053057c014c18700530ff4014c0b100533f6c014c171005302f4014c1e300533f8c014cfbb00530e8c014c1b10053076c01440119eae004614e80119e3e004601080119cb600466f08011801a004620880118592004608a8011804a0046734801184da00461c4801184c20046778801187a2004615280119f6200460dd80119cca0046742801182ce004617080118356004613180119dda00461e5801183aa00460af8011830e00461fe801197ee0046051801180ba00460e0801182b6004612780118162004623980119fb600460b8801186da004614180119dd20046600801197de00465af8011941e00463058011840e00460428011858600465f8801183d2004686d8011805e00460ec8011896600461c18011a0d600461cb801181660046008802b83c200ae73a802b85c600ae0d1802b873a00ae0dc802b82b200ae140802b9f4e00ae7df802b83c600ae7dd802b89ba00ae0d8802981fa055a008cbf70023) (q (ReplayFast.packedGroup 6 0x465f8801198060046008801597de005600a801788f60f7a00ac2a9000100461f38011854204d2007c4c1000100260048bfe800b0214002400980020026301800987ce0026001800997e20026362800997ce002636580098d6e002606480098012003e042800f8552003e1ae800f8982003e19d800f8262003e14a800f801e00465f7801190da0652007cbf1001f159c007c285001f300c007c245001b33142334009800200265f8800980120036425800d801e0036233800d801a004646b8bee801f0324007c25106750036000800d8c0600361f3800d800600365f8800d81920036471800d998a0036601800d8ace0036128800d850e0036098800b8a520852004c2a90001000e5f88003800600266018009978e002600080098d8a00265f3800981920026004800b810a002e19d83d280130aa40004003800600261bc800980020026023800997e20026362800997ce002636580098d6e0026064800987ce0026042800985520026260800984d2002619d8009826200260a680098012002e120800b85d6002e5ba800b97fe002e23f800b8916002e24a800b845a002e5fb800b90f6002e3d2800b8752002e32b800b844a002e5f7800b83a6002e231800b8e660c3a004cbf1001317a4004c00900170aa4005c08500171304005c3e70017085c005c21f00170d0c005c07d00170e1c005c09f001701ac005c42d00172fdc005c3f90017002c006cbff001b11a4006c0a1001b238c006c5b1001b15442f2400b8982002e154800b810a002e10b800b870e002e03e800b8686002e10f800b8bd2002e5ba800b978e002e048800b84ee0132004c2f917fd000e0008003808e000e36280038192000e1f3800380060026154800984d200265ff800997e200265f380098bd200261548009898200260058009810a002619d800984820026233800982620026004800d91ae2fba005c08500170434173400989820026154800987ce00262f480098ace00262d880098a4e0026294800985ce002600482ea800b08e418f40038002000e1f3800380060016002800b82ca002e3d0800b97061172004c48f00132f1c10a400580060016000800587ce00165f88005819200160b28005909600161288005978e001619d800582620016233800591c60016002800990da2fba002cbff000b0f9c002c5e9000b159c002c215000b14a4002c4c10b61000e154800180160006151800198020006004800197fe000659b800190fe0006440800184f200060058001808e0006362800197ce00065f880018002000e6018003978e000e0428003853a000e5f78003889a000e265800391b6000e5ab80038dfa000e37d80038f02000e3b78003837a000e0c180038152000e05d8003800600161bc8005892e001624a80058fee00165fb8005816e001614c8005811e001605280be80072fc4001cbc700072fbc001c8db0007060c001c2410007132c001c04100071134001cbff0007182c001c0c900070b4c001c3a700070ebc001c381000700ec017400197e20006023800198020006004800197fe00063058001a19600067708001966e000643f80019102000600580019bc20006362800197ce000636580018d6e0006002800186f600060068001853a00065f7800191ae000600180018002003e1bc800f892e003e245800f892a003e116800f9cb6003e07f800f97ee003e7d8800f908a003e42b800f8fb6003e0078011824a00461ab8011866e004602f88ac80033004000c00900030014000c00b00030034000c29d00032fbc000c003000300b4000cef900032fc4000c04700032ffc000c60b00033b84000cb37000321fc000c881000309e4000c6c500032f9c000c6cb00031adc000c0c90003081c000c01b00030054000400397e2000e46b8003966e000e566800396fe000e11b800380220f7a000c29d00032fc4000cc0100032fbc000cb5f00030dfc000c0db0003235c000c21100033714000ca0f000311cc000cbff0003182c000c207000300b4000d06b00033c7c000ce8f00030dec000c37d00030b0c000cf57000307a4000d0cb0003436c000cde100030764000c00100072f1c001c003002f00cc1c1401597fe00563058015819200561da80158872005603980158482005615d80158032005662680148003396c000cbef00032fc4000cc0100032d7c000c37f00031ca4000c0db0003035c000c8d70003117c000c0a900030844000ca0f00030214000c37b00033784000cbf70003005c000c4670003131c000c22b00030104000c78100030414000c347000304dc000c9950003000400fc3e5003f250422140179f62005e5fb80179802005e507801797e2005e30580178482005e422801790ae005e0078017803a005e25e804e800704b4001c41100070b24001c11500073934001ce6b000709b4001c38900070984001cef100070f24001c1d50007057c001c18700070084001c3cd00070a94001cbff0007182c001c017000708e4001c059000736b4001cfe30007000c00fc13b003f0b7400fce67003f3a1400fc36f003f098c00fceed003f0e9400fc1c1003f056c00fc24f003f3eac00fc3d5003f02f400fc281003f056400fc1b9003f0e8400fcee9003f0a0c00fc36d003f39fc00fce75003f014c00fc1f10699006e5f7801b91ae006e5ff801b824a006e1ab801b83be) (ReplayFast.packedGroup 6 0x123c005c4670017003c4254009800200265fc800997e20026600800997a600261b580098c1600261f28009978e002660180098006002647180098d8a00265f38009810e002606480098012002e14e800b898a002e0df800b97de002e198800b86d2002e183800b80160036020800d8dfa003647f800d826e003620b800d851a00361c0800d8ba20036291800d86f20036116800d816a00363fa800d828a003643d800d8f4a0036088800d841e0a6a005c4c500170dac005c60b00170f94005cbf10017123c005c3c700171474005c5d10017157c2274009800200265fc800986d600263058009892e0682002c0410009001e0a884da800b0f9418a4003800600160008005814e2fe2001c00100072fe4001c00700072fc4001c6c500072f9c001c08700070324001c003000b0aa4002c339000b0cec002c2a9000b2fc4002c0050013119c004c00d0013235c004cc03001301ec5f740058482001642c801480070004001cbf90007001c001c3ef00072fc4001c6c500072f9c001c08700070324001c5ff0007002c001c31700072fdc001c7a10007212c001c003000b131c002c22b000b1eec002c071000b0014004c46700130104004c1cf001304dc004c11d00130e04004c783082d00160b7800591ae0016447800597de00161138005854216c2001cbf10007212c001cbf900070fbc001cbe70007021c001c0050007004c001c0110007000c004cc0300130a84004cbef0013235c004c86d00130a2c004c2530013119c004cbd100130104004c137001317fc004c3ef00130bb4004c4b7001303b4004c3810013002420e40138bfe004e5fc801387de004e5f8801397ce004e043801384e6004e1b580138482004e18e80138026005e0208017801a005e233801782de005e46b801797de005e1508017842a0742009cbf900272f9c009c08700270dac009c33100270c14009c29700270d24009c05700270274009c31d002709cc009c249002708d4009c1370027105c009c06f00271124009c03d002700c4009c205002700dc009c18d00273014009c03900270124009c03500270114009c09502f9002e003800b8002002e25f8bf880072fc4001c8530007021c001c3ef00070044001c5ff00071034001c1d100070cec001c0030017119c005c16f0017235c005c2870017002c5f740098606050a002cbe7000b0014004c239001100165f880058f0600162fe800590960016009800583de00162338005897e001646b8005800a005e1508bee801b2fc4006c041001b00340f940158bfe005619f801586d6005625f801585f20056154831280232fc4008c85300232f2c008c2190023060c008c1cf08dd0026154800983020f0a003cbf1000f1b14003cbe7000f0004003cbf9000f021c003c0c9000f3004003c009000f0044003c241000f0054003cc03000f005c003c3e5000f17c4003c239000f235c003c86d000f119c003c183000f01cc003c041000f1bec003c1cf000f04dc003c36b000f0d9c003c417000f2fdc003c381000f0dfc003c11d000f0e64003cb71000f082c003c4fb000f0cc4003c305000f0c1c003c12f000f001c00cc1410901005e0138bf0802b00545f84011800200465f880119802004606480118d8a004635b80118d96004600480118022005e00b801997a2006642c801991ae060a00bcbf9002f2f9c00bc087002f131400bc3e5002f007400bc00f002f0dac00bc60b002f0ffc00bc349002f0cc400bc29d002f147400bc08b002f2fdc00bc09d002f0c1c00bc127002f050400bc17f002f087400bc1c7002f182c00bc3e5002f2fc400bc0170033010400cc783003304dc00cc41700330e0400cc8d7003321b4235401797e2005e46b801790da005e1ef801788be005e5b8801796be005e5ae8017800e005e092801786ae005e11b80178252005e5a588b280230024008cbf100233004008c011002f2f4400bc85305150046000801180222fe200acbc7053d00465f8801185f2004626283c680132fbc004cbf100133004004c6c500132f9c004c00100132fe4004c08700130324004c3e50013073c004c04100130024008cbc707a5003e30580f480132fbc004c6c500132f9c004c00100132fe4004c08700130324004c3e50013073c004cbf100133004004cc03001317c4004c009001f0ccc007c0f3001f03ac007c205001f003c008c2eb00232f4c008c36b0023113c008c3450023319418e400f97de003e5f3800f87ca003e601800f8be2003e043800f839e003e020800f97e2003e007801181ea00465e883ea801f2fbc007cbe7001f0f94007c333001f03cc007c0eb001f0814007c0ef001f17c4007c087001f073c007c147001f053c007cbf1001f000c007c2f9001f0dac007c3c7001f146c007c2bb001f138c007cc05001f212c007c013001f113c007c2ff001f0614007c345001f010c0404009853a2fba001cbd1043100060008003815a000a002c8e3000b2ffc002cbcd000b300c002cbe7000b0014004c7a10013235c004cbef0013070c004c56700130fb4004c4370013149c004c227001321cc004c29300130c84004c2910013045c004c5390013064c004c069001301e4004c17d0013012c004c1b70069000e00480038002000e5f880038006003e007801188f60f4a007c2a90001000e00780038012000e00080038006))) (q (ReplayFast.packedGroup 3 0x119a004c0090017000c005cbf10017238c005c6c500172f9c005c00100172fe4005c08700171b2c005c6b700170324005c46900170b5c005c2d900171e0c005c3e50017182c005c36b0017073c005c1370017018c005c449001700fc005c16b00171314005cbf10017238c005c34b00171474005c05500170144005c5d10017300c005c2c500170694005c2cb00170b3420a400997e2002600180098d8a00265f38009800200265fc8009810e002606480098012002e005800d800a0036247801480170aa4004c00300132fc4004c8e300131b14004cbe700130004004cbf90013021c004c0c900130024005c0050017) (q (ReplayFast.packedGroup 2 0x2fa4000cbff0003000c000c6c500032f9c000c001000b2fe4002c087000b0324002c007000b0a8c001c00500070024001c00300172fc4005c8e30017060c42c400580120016001800597e2001647180058d8a00165f38005800200165fc8005810e0016064800597a2001665f8005980200161548005800a) (ReplayFast.packedGroup 0 0xbed0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000000000000118002001220000000020002000000000210200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000000000000118002001220000000020002000000000210200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000000000000118002001220000000020002000000000210200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 97, 113, 149, 153, 156, 169, 183, 184, 188, 248] 0x100000000000000118002001220000000020002000000000210200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 74 ≠ false
    have hv : Q7.OrbitH7.ext p d 74 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
