import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623445883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e234467891)) (.fork (leaf 0xf61ac3184b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12222408809)) (.fork (leaf 0x17e27c4b88f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x118a2f)) (.fork (leaf 0x1ca1d432863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21d432855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63d479873)) (.fork (leaf 0x1a224447889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c629451883) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17627c4d81b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x116a2b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb6565234)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc21642a819) (leaf 0xce595242))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10f18d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x109147) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4e821) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x112a23)) (.fork (leaf 0x13e2744d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a2744a815) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439863) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x2022043e879) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbf57723a)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0xb215c2a819) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1a432825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842e851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c437851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c6588f)) (.fork (leaf 0xd219c32849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x85)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x104131) (leaf 0x2023c4768d1)) (.fork (leaf 0x10d18f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc35867) (leaf 0x131832))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda19416825)) (.fork (leaf 0x14227448821) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19e31c61847)) (.fork (leaf 0x1ce1a433847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x13783e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb255d2b8)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31853) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22a453889) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2844f897) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x18628c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc357f23c)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc5a839)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623c45883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1101d1)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4781f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x114197) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc39857) (leaf 0x13583a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842f859) (leaf 0x124898))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x12e25449883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda19426845)) (.fork (leaf 0x1c62cc51883) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce394718c3)) (.fork (leaf 0x10317b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb8569236)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc21742681d) (leaf 0x122894))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e899) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43a859) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc738e3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x10f195) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61ec39863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x1111a7) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21c434865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x6d05a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14622c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc157b2f4)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b819) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a473869)) (.fork (leaf 0x15a2744888d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b635469853)) (.fork (leaf 0xda1ac3282d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e899) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619c32863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4f01e)) (.fork (leaf 0x1ba2744a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbd5732e4)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe15c2781f) (leaf 0x123896))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x11518f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x10e1a1) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xee19c31827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb4561234)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63746d8cb)) (.fork (leaf 0xf21d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22e454889) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61b43584b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11620c05803)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc4d82302)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc5a899)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623445883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x15222414809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca19431825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x10d197) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10aa13) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a224446889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c2782f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20230440841)) (.fork (leaf 0x1c629c51883) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d236464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846e8a1)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11b806)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b21642a849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1131ed)) (.fork (leaf 0x19e2444788b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c48821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1131c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1141dd)) (.fork (leaf 0x106a0b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1d239c728e3)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1c61ac32863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61d439833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde1ac33863)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x6704e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3a4738e3)) (.fork (leaf 0x2022043c861) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc05792f0)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45a839)) (.fork (leaf 0x1b21842c857) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2444688b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b432825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1c23746d89d)) (.fork (leaf 0xee1cc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16a2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c434851) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a433865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x87)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea15422815) (leaf 0xbc5712e0)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1742681d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4688b1)) (.fork (leaf 0x11218f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc3582f) (leaf 0x105603262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844e821) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae31c61847)) (.fork (leaf 0xee1bc33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb355f2bc)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xda1a432863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1e61cc29833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22a452889) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc3686b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15224444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xc3d802fe)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xb215c2a849) (leaf 0x120890))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x15626c45883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d434865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842f821) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a626c49883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2a4528a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21a433865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x20238460881)) (.fork (leaf 0x17a2744d81d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43d875) (leaf 0x139842))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb956b236)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1762cc5589b)) (.fork (leaf 0xba1542681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x114a27)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e636c69853)) (.fork (leaf 0xda1942682d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e891) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x129822))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x11862926c))) (.fork (.fork (leaf 0x102151) (leaf 0xb155b2b4)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31843) (leaf 0x12689c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2644b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023f44087d)) (.fork (leaf 0x1622a453889) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4b88f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de39c71867)) (.fork (leaf 0x14624c41803) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11e88c)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1b21642b819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c54869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca31461845)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61d439833) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2d452825) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de33c6588f)) (.fork (leaf 0xf21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021fc3783f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11d80a)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14224447889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba35462855)) (.fork (leaf 0x1de1bc35867) (leaf 0x106605408))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14e29451883) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a232462889)) (.fork (leaf 0x1ce19c31827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb5563234)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1101bf)) (.fork (leaf 0x1ca1a432863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63746d89b)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3184b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15623445883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e234467851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1322240c809)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca19431845) (leaf 0x12789e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ea3545a875)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ea1e43a865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10815f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x14224446889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea35462895)) (.fork (leaf 0x1de1bc3584f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15629c51883) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846e8d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb6d66234)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [60, 50, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21642a849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x13e2444788b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635c69893)) (.fork (leaf 0x1da1b43584d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1181f7)) (.fork (leaf 0x17627c4e89b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f63cc6d8d3)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619431823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043e861) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a473869)) (.fork (leaf 0x13a2444688b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c634c61883)) (.fork (leaf 0xda19422825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc33857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2ec5b8b3)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842c851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c436831) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219c32829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4748d1)) (.fork (leaf 0x11018f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e821) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be36c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac31823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722a452889) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4b81f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13224444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc357f2fc)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b855) (leaf 0x120810))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c728c9)) (.fork (leaf 0x19623c45883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19631461883)) (.fork (leaf 0xea1a432825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x117197) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15a2944682d) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842f851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f63dc79873)) (.fork (leaf 0x1a625449883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10616f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213425845) (leaf 0xea1942a845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12b826))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e478881)) (.fork (leaf 0x1422744d895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x104a07) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4780f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b62744d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021e43a839) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xb0d5a2b2)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0x12681c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2644b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc29833) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e440879)) (.fork (leaf 0x15229c52889) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a432849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x73066)) (.fork (leaf 0x14227c4d897) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x18622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11e80c)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21e42c857) (leaf 0x121892))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c64869)) (.fork (leaf 0x15a2744680d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0x130830))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e891) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1be36c678cb)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2b452825) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1d21c434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x5602c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1da3a472865)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x12223c46889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x1141a1) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d232463889)) (.fork (leaf 0xce18c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4d62234)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd219431825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc35863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f81f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19226444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13623c45883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x19222424809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023045f8a1)) (.fork (leaf 0xda1a432825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1141f5)) (.fork (leaf 0x111197) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394568a5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842f85d) (leaf 0x124818))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1a228448889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x132834))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba15426845)) (.fork (leaf 0x1c62ac51883) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c728e3)) (.fork (leaf 0x102a03) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb7d68236)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc21742a84d) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x13e2744d81b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021e43a869) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3cc728e3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619431843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x10e195) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf61cc35863)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x6a054)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c718c7)) (.fork (leaf 0x12622c41803) (leaf 0x125e44486))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d454839)) (.fork (leaf 0x1b21642b849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15a2744688b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc5d8b3)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c32863) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c434831) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x4e01c)) (.fork (leaf 0x1ba2744a88d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021fc3d85f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11318f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11a804)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1a432863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22c454889) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61b435863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4781f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee39c63867)) (.fork (leaf 0x19224444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c72869)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xda1341680d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e859) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437869) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xde19c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c658c7)) (.fork (leaf 0xf21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5)) (.fork (leaf 0x1ba2844e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb9d6c236)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x2023c4778d1)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b42682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e434839) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10c151) (leaf 0xb1d5c2b6)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619c31823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722a453889) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ce38c63867)) (.fork (leaf 0x18624c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc2d7e23c)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xc21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x10e18d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x101147) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13e2744d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xee19c2b837) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be36c6b8d3)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac32863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x5a034)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d2394628a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d88a)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16224447889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc1d833)) (.fork (leaf 0x15629451883) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1141df)) (.fork (leaf 0xf61cc3583b) (leaf 0x138840))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb5d64234)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1161bf)) (.fork (leaf 0xea19431825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c698cb)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b4558a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1c234467851)) (.fork (leaf 0xf61bc3584b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca15422843) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc658523e)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b82146ccad051b09e465741b3999606ce66681b195ba06c60d881b383660a36570828d8eca2baa145ccbb05172ccc65e428999b20a2613e8cda850f1acc571413d993204f664b813d98d604f65968c6c82633204098c1311905002e005813d992604f6640813d990604f60be813d801604f614f813d854204f6649813d827a0a1e620828798a20a1e631828780160a1e150828785260a1e6498287827a0a1e64a828798f20a1e63d828798d60a1e636828798be0a1e6278287855230fa0becc5502fb2cac62b413d990604f6640813d986e04f658f8c3880170aac005c13d00170a84005cc5300170a7c005cc4500170a74005cc3500170a64005cc25001705f4005c28900170a2c005c28d00170a44005c2870017002c14acf8d052b3e2c5da400b80162f0a143c28717a10a4614a8bda851b0a445f4428b851a2fe2144c289181105f614b8c16827b0a8409ec29f027b0a4c09ec299027b0a6c09ecc67027b31a409ecc55027b315c09ecc51027b310409ecc43027b30dc09ecc39027b30c409ecc1f027b304409ec13d02fb0a3c0bec28b02fb2fc40becbf302fb2fb40becbe102fb05f45ef413d980204f65fd813d97fa04f609e82a285570a84155c29f05570a4c155cc7d055731fc155cc6b055731b4155c2a70557318c155cc510557310c154cc2f0553309c154cb1918510a9e63682a798d60a9e62a82a7964e315a152c2a5054f2f74153c25717bd0a961458be085471bf456c42a1988e0a8613d8c48853f0a4c14fc29d18650a4e14f829385420a4e14982a3851e0a8e14582a398060a8e60282a397fa0a8e5f882a397e60a8e5f682a397c20a8e0bd8bde85430a6c609429f8532308214ec29d053f0a6c14fc29718290a7614c8c228537302c14dc00318190a6660c829984ee306a14bc289052f0a4c6034289851a0a261448bf6851b0a44146c28d17cd0a4614a829185222f6214ac295052f0a5c14ccf8b05333e245d9429780162f0214ac287179d0a4e1448293851e2fd2144c28d05130a245f2428d85220a361468bd685230a44149c293052b3e2414acf8717610a4e0058bbe85230a1c5e6428f85120a3e1458be285130a34144c28917a90a36146828f851e0a467c382919f0a2eba147c00b17790a361438bca85170a24145cbd305170a2c146c28d051f3e0c147cf8117550a360058bb885170a1c5e3428985120a2e145828d9f0a0a367c18bac8517002c5dd428997920a1e5698bc480172b3c5db40098012002e5b7800a850b0024142cb6d00150a0e004828396d6002a140c00905032da4005427f801209fe5af800a800f0024003cb45001500160028007960e001a13ec00504fb2c14003427b800a09ee581800680070014001cb01000d0006000800395fe000a13cc00104f32bf40014277800209de57d800284af000412bcaf90005094e56a825395a22bca128cad304a32b3c578424f95a2093e56a8aee849b2b3c126cad315d909260058249959a0022123c00b048f2b2c0044245958e002a121cac500150906560800a847f2afc0054239954e002a11bcaa5001508d64e2800a84672314003422b917e001a113c89100050896445800284472224005421d910e002a0ffc883001507ee3bc800683ef1ddc00341f18ee6001a0f6c76d000d077e3a3800283b71d0c00141d98e7e000a0ebc69b000d075634b800683a31a5400341cf8d26001a0e6c691000d072e34780068393192400141c78c8e001a0e2c645000d070e32180068383190400341bf8c7a001a0dec63b000d061630780028307182c00141818c12000a0bfc603000505f6300800282f717fc0014179800e05e62fe800482eb001c0bac5fb000905be003816f8bf200120b6c00702db17dc002416b800e05ae2fa800482d3000c0b4c5f10001059600181658bde00020b1c00302c717b4000415f8006057e2f5800082bb000c0aec5e90001054600181518bce00020a1c5d9001104ee2eb8008826f175400441338ba20022097c5cf001104ae2d78008823316b4004410d8b560022085c5a70011041e2ab800881f3155400440f18aa60022077c551001103b62a7800881d7114c00440e988a20022073c44f00110396225800881c7112400440df866a001206bc33300090356198800481a70cbc00240d1865a0012067c32b00090336194800481970c9c00240c9864a0012063c323000903161718008815b0b7c00440ab85ba0022054c2db0011029e0e78004814b0734002409583960012049c1c9000902460e38004811f0714002408d83860012045c1bf000902260de8004810f0614000408382fe0002040c17d000101fe06b800480fb0354002407b81a6001203cc0d1000901de067800480eb0334002407381960012038c0c9000901be063800480db0314002406b811a0002034c08b0001017e044800080b3021c000405581060012027c0810009013603f8004809701f4002403d80f60012018c079000900be03b8004805b01d4002402b80e60012014c0710009009e0178000804b00b4000402380520002010c00500430094003401f800a007e0118006803b001400ec021000d006e002801b803e001a00cc005003300740034017800a005e00d8006802b000400ac0170005004e0008013802a000a008c0010023004c001400f8002003e0088002801b0004006c00d0005) (ReplayFast.packedGroup 6 0x6942dfc20b040916f656e85bd841e16f602b839a8b7330dc2dcc0c1187116de64b85b7993216de39885b78e56094a100ce3d04033944100ce530403390c100ce45040338dc100cb591c5907f656e81fd83fa080604582008b67094c2d8c27b04a116be18985af868a0bca2d6c90115ed16ae57285ab91d216ae47985ab8c4e16ae2d485ab84a616ae47c8af68b5323dc2c545a795be169e3ac85a795be169e53c85a790c61f4a2cdc7d315bd16663ac87d28b27286c501458b91fa094a0ebcae703af2b7c0ebc65d03af162c0ebc1d71299164632b864e8b1b06c42c6c0c10b1b1fc412c44db9e12136e26d8f0a8b171f2c56f426d875209b61cf825084cf2b84133c26104cf0964133c0b704cf0944133c26d04cf099c57a4583816e0942131c26315c116061ff8581819610122b8c317097d156e1b3855b8096156e252855b893a156e06b855b8126094228ec0c904a11446288851d8a3a2bd22acc84d0ab3212c2acc8510ab32b5c2accadb0ab301140914241808a2b6a032c06515b908d6268823589a60942111c2350447088c120c24115ed155e239855788e209321c6cae5071b0e241c6c38d0aaf2c4c2abc43b15b10d26466834986922b922aac33d06c1154e4a58ae68aa315fc2a8c45f0aed153e4c58ae88a8f3c242a3ca0f1e1514be4b7852f92e2094a295cae90a572634295cb83131d14a60c883d08a4b134c292c1910945148e57585238622148e268851f8992147e59b84c28a2b1194282451395d2144e55a85138d8a261227bcd7309ef09d46ba44ef8f3a13be3d08af689db2b74276cae509db11f4276c54109db112c276c38309db07f4276c0c909db022c12844e995c613a63bd84e98f8220e2273ca9309cf2a5c273caeb09cf0eb457044e59eaa13962d18f5689bf2ba426fc6ab130d111e7a684479e9e111e22384df94fa2b9a26ccae309b321bc26cc7bd107912f6429883889772cd410144b995d612e645584b988a612e650884b9942a2bda1c3c38715c912de6908d3689632bac258c763096105360a68ad8896b254c5734421951610821e3c651078d12ce56e84b3840e12ce59b839a89632bac258ca9509630e04257c9fd095f2e6450044ad8ef612b63a8874a8957140c255cb630a0d129e79c84a785023cea209ce930827104c74a44979e12125e78584979436125e50e825289132b64244c2cf029d05260a78ad881872b64061cb1b0291030606080c381862b62241ce671cf909fe766827f84fe3b3a23dcf5908f512063ff8ae088ff2b8c23fc6b108ff2ad441e447d95ca11f62a0838685070a0c7b1447b85063d82226c44d15cd11e65048479940e2bda21dc9bb087710ec5724477951e11de5448af688eb27fc575446795ae119e42984678d461b8222acab108ab2a3c22ac8731591114e575845393f6114e5d489fe88a31a7c327444f95d2113e358844f956a262a226c3dd089b2d2c1ef444b95ba112e2a0839a88933c24224c4d51e15111e7a684478b0e3d3a141cf5d05070a0c7af44438a722baa220c7c308831f04127442587022982211c83b08472e5c420442195222bda20fcad7083f214c20fc6a30dbd0fd605f8ae0840f081c56e43eb95d20fae35283eb936626221eac1d507ab07c412943d3856e2baa1e8c4a107a32d2c25143cd9ae60f361358d74879706bc1e5c53b04110f1e3df83c78d56193a1e1c4c507872d4426343c195d20f064d6898e87732b841dcc7bd07732a543fa438b87162b921dbc0a3076f198c57343af893a0ebe25283af81260ebe2688250875b2b741d6c1af075b14ec151437986820de21d5c09d0757027c1d5ca7b15cd0e9e0d784be874329ec531439d88220e7620682508737080456e439580120e56557839594520e565478ac8872723b41c9cb9911e10e1653d838594fe0f621c0c9d10703274c127437f8dc62b5a1bec99706fb264c57b437b8dce2b5a1bcc33f0499027e04f87cc86e7054c1b9c15504a10dbe570836f8b2e0dbe05e825886b70efc1adc3bd04990d564778ae484572b9c115c94b045708ac4a7435187760d461dc824c858b2ba4162433d87220cf61cb8250813709dc04dcad90137025c04dc09b067b094419ec02f067b013c0a743399efe3e3a155c2ab1bb10cde1558dd6866b0aac6ea43338556374a198c2ab1ba10a261448ce4865f0a24671432d85123382195c28919bd0ca61448cdc836706cc66b432783663352192c1b319a50c8e0d98cd0863f06cc667428d851a32e218ec28d196d0c661468cb485f30a3465942f5851a32c2178c00b19510bbe1508c5085db0a8462742eb85423132174c2a118950b9e1498c2e85330a6460f42e58532307214dc29b18210a9614d8c0e851f3004147c2a5051f0a3c5f942e3854a2fba170cad111410b7e568866485bb2b5431742db95a2187216ccad3063906de56981b6832b2b3c0ca42d393362ba2166cae9059b261c166cb9b13150b2e57482cb933e0b2e4d6898a85932b64164c0bf059310e40a242c795d20b164d68984858709dc161c6590c9d0b060a48ad8857337bc15ccdf1056f22e415bc31915c90aae6e682ab8002373a154ccbb05531d6c65e42a383fa2b720dacad3036b06c40da429d95b20a760a2829d8056052a14bc09d012d012e1af804b80960d9a14acc27052b30a4148c66115bd030e33f80c38186)) (q (ReplayFast.packedGroup 6 0x2b5a33ac6e115ad19ce41e8ae28cd720e45714667929a2b9a1cac9b1072906de0d881b68ccb000417946638182198e56a86808cc3253c573439387262b9232bc8f315c9194e4758ae48c9f263c574464d930e2ba2325c98915d1192613c818687af0f5c57343db87b62b9a1eec3dd15cd0f861f08ae687bf0f7c573464784ee025a08fc11f15ad04860908ad68247048c56b4127824e2b5a019c2570065080e1018adc8c8b2634574464389822baa264c4c915d5131e2638aea898b131457541e983d22b6a0f1c1e315b50216001808483cb079456d41e783ce2b6a320c2790e95097612e8ae084bf097c570425b84b62b82130c26115c118fe4c28ae88c7b1e4c56d463b8f1a2b6a319c28515850e0e1c18ae48c5f20fc571462b8f9a2b7a0a3c14715b105160a28ad88c4b1c4456c462384ee193a310c71315b1187e4208ae28c0b1c3c56c44d790762b8a18cc83715c50a6e26b829b89ba2bd20bec31902fb05f414dcca10537328c14dcc990537325c14dc13d0537181414dc17d0537328414dc13d0537325c14dcc990537328c14dc7210537320c14dcc87053731c414dc29b0c3f315430fc28718ad181656b860582b6181656c860599021816643860598e2181614d860598aa181662b82eb8d862ba20bec60502fb0bac0becc8302fb32040bec17d0c3f0bac30fcc810c3f188430fc6050c3f187c311c29b0c4731cc311cc590c470ba4311c5b90c470a54311c2e50c470a94311c5d70c470b8c311cbeb0c472c345f6462185d6188664086218c0a188656b862198da188663886218c3e0a6a0becc6b02fb31c40bec17d0535187e62a861f81c2315a30ecae30c3b214c2744617880a185e1ce8615881e185620586158436185610f8af48c272b7c309c65f0c2729ec309c75b0f9907860f08ada8c232ba4308c9990c231ac41664345868a18461a3824c8c1f2bac307c59f0c1f2bac307c1af0511183656b860d909a183632f837e8a872ba42a1c50b0a8714242a1cab90a85182e56e860b8346182e10582068c13118c12643cb80aa0f2e01783ca8297052c56c45d78bae2ffa175c2eb1915111e2238f528c0f111c7a8460585d6323214ac295185516e62dc8c3a8c07010c301c05506c118065708601817e180616782588bff2b7c2ffc65d0bff2b7c2ffc8050fa10e667218399873239122fecd730bfb20246ba45fb9d2617ee4b18e948bf30a842fcc43f0bf31c2c0a340cf86be033e06783608bef0d244c345f5800a09422f9cdb30be70a846d845f19b0217c66c185f19ae617c66ba85f19ace17c65a08d5e8bdf2b5c2f7c1210bdf2c8c08f45438692261229ec5430a7b2b9429eca2b0a7b14f457545ed835e131a2f5c3670bd32c2c1b145e781020a8a2f2c30707b1178e1838ae68bc32b842f0c59f0bc302dc12c406580ca17863158ad88bbf14ec26145dd95d217764d389848bb72b7c2edca670bb71f743e8443388660b32102c20515b917660d58adc8ae329d42b8ca7115ed140e53d850394fe140e5738503860e1272210c4210a072bdc281ca7114cd130e28584c396aa140a1c4cae907130df42a7412995ae04a6094838996160492178c30705e315fc24e42ed95c20bb605f82e78b3e096216bc5410a190a9e55d861e85432b8c150c2a1054f0b5c56e42a190ea2b6214fc67d0e190a4e1c48ae4851b117c146c51709390a2e2618aea851315142b841b395be06ce3ea81b397121f420a7cadf029f29e40a7c7530f9904c656c8131858204c658e814e825b103c096c40b15e903ce574898480170a2c005c5d900170a24005c1b300170a64005ccc900170a34005c2ed00170b9c005c00b01e70a4c079c29f01e70a84079cca901e7325c079ccab01e73154079c2a701e704b4079cc5701e73154079cc9901e7325c079cc2701e730a4079c0f302631b2c56b412d985e04b6621812d826204b662b812d98aa04b664c812d992e04b661b812d987204b609682f18dd62b62098cc51026330fc098cc4f02633194098cc79026304c464742e785ce0bc662f82f185e2176e09e8c7485db0bc4176c13d05db0bb42edcc790bb732442edc00b195517666738cf085173414145cd0305171764145ccf305170a2c67a45d98532176666285d9864e1766197831d99ce33ba14cc31d0533176414cc2eb0533324414cc2990bb70bb463d45d9994e176617585d99916176664085d99906176665285d9993217665978c9685d70a64175cc7705d731d4175c2a705370a3c62d4299851e0a661738c60851f0bac147c5d9051f176c147c299051f0a6c147c5d7051d176e14a8c2c8bb316e461e45d78bb2175e2eb85db95b2176e5fd85db8c562ff22eccae50bb32b742eccbfd0bb3019c5fd45d797f6175e0328bfc800f36fc003c0071b8117566fe85d5800a37fa2e8cae90ba3382c2e8c3491c19173e2e785d195b2174676185d1887e3b022e7cec10b9f10ec76145cd9e4a173628d8f268b933dbc2e4c2851ee10bbe7bb82ef80123de2176c2e705db3194176c2ef05db16e4176c29f18810b9e17682e78b920b9e14a82e68b9316e461f4295984e0a5656f829598520a5614a85c9876e2b5a15ccdf105730ae42e4caeb0b930c6c6f7425984b22b822e3cae90b8f093c2e3c8c91309171656f85c594f2170e3ac87cc8b832b742e0c53b0b8316f42e0c39d0b7f) (q (ReplayFast.packedGroup 6 0x3894369ce3b0da73944369ce650da739e4369c6f70da73a34369c7090da73a74369c70d0da73ab4369c7110da70cd4369c5cf0da73b84369c2830da73bbc369c3270da73c04369c2ef0da73c44369c47b0da716e436646cb81420492361cee91df50cce76e83339d720cca360ce971d4d1af67388e828d77392472f46b59c3a38ca198ce1d1c710c9619883248ba30cc42e846b39af2363a357c3511ac51a2e6a68d628d0f35346b44329865234da17ac2f51a2518e667c8d128c4f0bd4686432399f23432172c2e506471b2c73942e585720b963618e608573001c15cc6c11c95001e00382b98d7a38d2003c2b9000f0b94003c323000f001c6f142b98572387a172c62705cb0b9431cc6bb1b4d189e30d86278d6a364230dc5d70c371acc6bd45d786a2175e3578d6486a30d442ebc6271a9d0d4619483518c3634e2194c32906a3175c691432985ea0ca61948d0e852f09dc14bc011052f0d4414b42f5863e0bd617a8cfa8b6710ec4de43a9875216ce47d85b3920a16ce1cf85b288a31954228c27708a31edc228c67908a112c60b184b182ba12c21e3c277078f19b41e344ad84f212b64e784ad8f8212b231bc8810d1517364e086388b9728b445245c9945a18da2d2ca2d144915365508686894f2af443e444595761ce2190c445064106662a68198837716940dd42318b9608c20dcc5cb03710a3e14786d2854b0a3c152cc87054b0a94253c5cd193d0c7e147831f863e129e2e48c88888f129c22346cf894e1b3a2e7c5cf0d9d1c567838f168e273c1c78a47119e0a3c52387cee31de91c367718ef28e133ac419b46ff9d223a8a37ece8f1d451bde7488ea08de73a3c75046f19cce39fa376ce3f1ca91bae7208e548dcf38fc72b46e59c82395a371c32d1c510aae6cd82aa8dc3367415546df9ae2361236ecd6f1b091b6e6b88d868daf350c6ac400b801634ba36ac00b1a591b4e643831e851f1b4c147c28f18b91b4e62c8c7285df3d9c177432f9eca0bba193cf671ed50c767b28f6a82fb05f468b42e382fa3452005c17d0017002c68c429985c633f20bec6d302fb0c740bec32f02fb0c9c0bec17d05330a6466346d385c63402368c2e319fd0bbe7b482ee85073d6c14144479e96111a367cf49088d181e7a386068d9b3d1430344a79e46129a2e7cf21094d16e678e85b88b5b3c6c2d643379d7e0cda19acebd066909fe75d827f84fe173e2e78ec684ff09fc76946cb9cba1b0e72386c19c621af615c8e1a865b37ac196432b9bd20caa192cde7064917566f283248ba3378419142b9800e0ae62e882b98baa0ae66ef82b9857237ca2eac5d51c0117462e88e0e855736bc15542f99b5a0be2174cdab05d117ce6d482e88663369417240078d76001e1988007800e17ce6d185f38be636d2003c0071b851aee6c686b59aee1ace6b086af9a96189e69a861b9a3e175e685832985ea33da18fcc9d05490bd62e682f58bae0bd619482f5863e0bd665f82f599360bd22ebcce719d1173664285c998b231ba14acbed05290ce65f5829485df0ce4177c2ef0b9317247ba42ef85de3df219cc3390b9b17342ebc5c91ee517361778f7a894f129c2e6cf370b9b173479644a7894e3d022dcc5b90baf3cd42ebc5cd1e5516e62538f3e8b5b16b42dccf330b73173479445ad894e3cf219bc3370b5b173c765433784fe3b5a19ac335066f173c764433584fe3b52199c333066b173c762433384fe3b42196c32d06670ccc19ac2b91bf50cce2ea8e08865b174470b432b86560cb61968333857237e2196c5d51c0d0cae2e88e14864b0c94195c32b065b0ae46fb432b8baa3812192c5d11c250c8e1918325864a0cae15c8df4864b175470143238ba23842155c2ab06470c8c192c5f31b790c8e0038dca85f30cdc17cc2f9064717cc6dd42f9800e3722174c33505d30ba417cc5f31b710ba60038dc685cb0ccc172c2e505d317cc6db42e5800e3712171c2e305cb0cb4172c17d05cb330c19242e399ce33b2152c2a505c70cac171c32305c70be466042a599ce33aa14ac2e9052b16e414ac295054b0b94152c2a505c70b8c2eb45ab8eba2b7a023c61b008f011c56b45a99e5e16a629e8f30887f3adc21fceb5087f10fc2d4ceb50b5310bc75b443f85a62b9a21dc43b087f10fc56c451d90021476572851d900a1476403851d900614762d5851d91561476129851d8c4e1476476851d8b5216b2179c00105e70d9c179c04b05e71474179418784f2061e0d481868b272bac2c9c8ab0b251ab600086ad91921ab645788948b5f29e42d7ca7f0b5f29ec2d7c5e3094902e600085ae812f09dc04bc0db012f02e404b450394f2140a2c8c2770b211aae13b86ab817a025a294c4d30a511aa613b86a9813a1aa61da809688ab2a4c22acaeb08ab2a5c22aca9908ab0e9c5704009801211521a1c33b06870d0c354c2c715c91a9e150887a8d4329e4350c9cd14c51a7e202869f96a2101a161c6c505871ebc161469d88121a7658e84028d372b7c34dc7d50d372ddc3e940c381860532211c42315c5036613d80d8897f12fc57546998ffa2b8234bc7d115bd1a563e78ade8d271f5456f46918ff62b821ecc3d915cd1a3e00088948d1b0a0451b468993f62baa342ca0315d51a0e4fe8aea8d0327e4575467f94022baa2e9c8e915c90a1614285d2824b049456b467d8dbe) (ReplayFast.packedGroup 6 0x16a422346cf8b521b3a2dcc5a90b711c3e19c870e8e1b0ce43864335887e0cd219bc43f066f3acc19b489386723b7a448c3391dc106b60d68648911f0784447c03d03cd22360d78260911717c4445cd471aa1206640c888b902e094a444cadf11131e8c444c80503650f4e57583d384a60f4e3b483d3915611d218dc31b07a50496093812596120492443c53b110f06ac15148859c8622161d48e449073266441c4883876e2b7a440c7bd11032a5c530487d8f7a2b8243dcc9910f71c8464b42a595ce0a9673682a588260a9243ccae110f3167c43cc1af04b521de3b48877938e12ba41bcae3106f1ef441bcae3106f136441bc86f106f2e3441b4875852a21d615488759a120ca2436c5210a11219e0d7820490c32b94430c3991ca1217619c885d887e2176773885d9c5e2176572885d9c46217671b885d9ca62176732885d9cf22176745885d9d3a2176756885d866a2176770885d9dde217640f885d9dd6217676f885d84fe2176754885d9d322176743885d9cea2176731885b8732393240fc5a9103f3c0c40fc81f10b71c5442dc6cf10b716e4420c28310831b34420c47b10851b564258ade80170aa4005c6d50017216c005cd070017213c005c8410015216e171800a909f084c67943399db20ce62328eda855332ec154ccbd05530ce4154c2a915bd0ce60c98ada852b213c14ac2950673011c19c484f95b6213e19c884f80920a52421cf6d05dd210614c817c8cef1ae433bc6770c4520fe575883f862e20fe29c84be85130a24575474784161d1a41ec7fb107b1dd4128483b993220ee0ad8c96806f00dc0194291852220ee32f83de9073197c2a94835852220d632f844c906720c4419cb750ce1014e01a805380a600ca338cadf0ce3200c338483195be20c640188318eae166a0f8c62b03e307c434b442f885e20c64d08ae6878708d41e140b181620262415c4bf1057131c415c3111057029412847cb9cc61f2e73d87cb9d161f2a414ca7b0d2d209e07187be90473c0c411c71510471f1440fcf11103f3c4c40fc449103f3bdc77e4813912e1a3a110cd1b0443088468e481195d620460d2881189a60f0a407cd73101f203c6ba480d9a120c8a152ce75054b3a1c74c428f95be0a3e34a828f970a1a5a09ec28f027b04f4152480b8922131a400c0a10e611ffe72687ff9c4238da3fecd1b0ffb1e6c68e47fb95ce1fee05087fb88221132109cd1b0427084c68e47f99d261fe620e8e948fef2b6c3fbc2510fef1cc43fbc03f03d11fd657587f585161fd65a784c68fe72b643f9c0bf02891fc66a48d508fd30adc20447e182aa2b623eacd730fab20446ba452f9d2614be2978e948fa702cc06c47bf899e1efa3e5c6ff0f971b4c3e5c7090f973ab43e5c70d0f970cd43e5469990021f4a0bbcae102ef200c34c4171993205c664b817182e205de0bb82508fa7201c57b40998132191a3e8cddb0fa30c246ee47cf81da2bd23e5c7110f973b843e5c7c50f973bbc3e3cf011e211f162e787c58b721f1614187c58d9a1f1618e87c588f60cba3dfc4cd15e91eee40282528a6f14dc57547b99aa2359a29bc4cd0a6f14dc26347ab8caa188a3d2c6790c451e76570879d8b3e1e760d786008b0f2a0c2c3c58715cd1e660e38799838a19d20e8c62b03a307442cd479792061e5e47f8af68f2b2b5c3cac7190f2b196c1bf448189022b823c9c53d0a0d1e464ca8791933a11e22c5c58b0f23205c3c8c8190f21162e40a858b9032162e40d858b902e162e2c58af68f232404129478f95c21e3e05b878f84b61e3e03d878f80ee049a3c6c89d0d591e2e290878b808a0d7a3bcc25d0ef32cd412f46998ec21a623bbc20b07511d7e2bf875e83d32b6c0f4c1e303d32cc40f4477595ce1dd61828775881a0f8218cc3190eeb2e3433944af895e2baa22ec77d08bb1dec127445b88ba116e22d824c8ee706ac324469186c21a465a483648ce31d5c34a42df95ce0b7e05182de890319c4240c80509031204348cb8b0d211dc64e4875c8edf161c3b7c57f14cd1db601e876d809a049a3b5c5970ed7168c5304215842a1dae10d839c8ed3282c3b4ca0d04a515862b0875e8147028c3b3c29115ad1d96150867284c72b84131c26104c72c8413144bb95ba12ee25d839a8ebf161c531475d91361ab2304c4610c110b4657582d1952a2b8215dc2bb05a30b4457a475195ce1d4639e87518e621d46050844c8e9b03043a6c67908051d2e17d86648e930c5433247478322079a3a2c23d0e8b08ec126474380761cba3a0c2ff0cc91cfe435873f908a19ca39ec20b0e7b083c1ce4739856219ca39ac2fd0e6b093439ac18d0e6b11a439ac23b0e6706a4324473184161cc610782508e5f0c1c397c52d06bd147e28f8aea8e5b2b84396c1a30e5b09bc12e472995b61ca60218729841e0792393c03900651c7e457871f91621c7e575871f8a761c7e23783248d6f1adc311471d939a1c764e7824e8e2f266c38bc42f15cd1b4e74e86d39d3e1b4e20986d39d0e1b4e7358e748663145c198c33b0a110c9657583258b3e0c960d684be85d31a2c174c6dd05d335fc174c6b305d30aac174cd9305d30ba4192c5d1064b1b8c192cd6b064b0c94198ce2306631ad4198c6ed06633604198c3310da7393c369c6bb0da7120c369cd970da7398c369ce770da70be4369c32b0da7)))) (q (q (ReplayFast.packedGroup 6 0x2b8c2d4cae90b53245c2d4cad70b5310b42d4c0410b5316a448dc155123700ac48dc04d12372b6448dc837123712ec57045a9823e16a63e285a995b216a656e85a990fa16a602b85a9873616a62d4891b843e04b248ccae312330c6448cc7b115bd245e35889178d92245e3f08908916b22cc45a491395c2244e130891396360972488c06315b1080e56e820384062446588820491ff2b7c477cae311df1ec4477c8e511df1924477c08f11df23fc477c31911df1afc477cadd11df080c477c20511df2c4456c48df95d2237e56f88df91be23be57188ef8f6223be20688ef8d6223be42688ef914623be23f88ef873a23be56e88ef922623be39888ef95b223be477891190de24460d48ae091bf237c488cad712232b8c488c03f12232404488c8d112232b8c488c7b11223245c488cad7122300fc488cae312230204488c1e512232454488cad912230554488c91112331b24484491195c624463d8891192220c6248bc8ef122f1b2448bc7e11211237e46f8917873a245e4728648922b2b8c48ac6bf11e9244e23f8911854216f2487c6c9121f1f84092490d80c613b2485c42d0f15242656b8909808224262168126916b22d425f4907885a2282480c229120308b409648ef95c623be47f88ef8ce623be42688ef91de234247fc2a1040923f63d88ade91ef271c536485790ae23de42988f7823e23de0208ad690fb2b8c43ec2a110fb0b3c43ec87d063123d626c88f595c223d60c38adc91e7010412848f194f223c657188f18f6223c647288f1863223c647688f195ba23c64e388f185a229b23b6c6b10edb1b243b648e5833a2b72470cae311c31ec4470c08111c329e4470c8e111cb29b4472c39d11cb068447242d181020b460c382d183560b42477c03f15ad028e28b80a291db2b74476c2a111db2bac476c5d911db221c476c20511db12fc476c02d11db032c12848bf917e2b7a475c05711d30b3c15148e78d7e2b62472c19f05a1238632488e1938e238657588e183420e7245eca97117b2a4c45e48df83120e7246ec9c7118b2a4c53648c38ce6230e15082068fc31ac43f0c6bf0fc31f8456b48bd95d622f60d68ae087932b5c1e4c84b079321441e4cadb079300fc09143a5805a0812082cadb020b19cc082cadd020b0a84082c20f020b0794082c0810409028e2da80a38b76028e2af80a38ad2028e2b780a3820a028e27f80a3874a028e27f80a38792028e1e780a3814622f62af88bd8ad222f62b788bd917a230e57488c395c6230e46188c58086231601e88c58052231656d88c590a6231646388c58f7a231625d8ae091872ba4461cae311870d74461c055118700bc461c8c3118b2164462c6d503c5230e46388c38f622b7a45ec39d117b22f446043a587920e961e783a581460e9657183a595ae0e9656f83a591860e961ce83a580820e961ae83a580aa0e9601783a5874a231646288dd8a0623760408202918b2b8c462cadf118b1ec4462c3cf118b028c462c12d118b16a4462c1e3118b212c462c5c5118b231431548d795b6235e0c981e491a3212c468c85103c5233e06588cf81be233e25288cf938e1322466c0bf028d231e23f88c785420e6a462c75b0519230e56f88c38f62230e46088c3918a230e42588c390a2230e4618ada918b2b7c462ca79118b1714462c62b118b2b6c462c193118b0114462c649118b022c0f248c3808a227a460c18b051904161e48105879e0416051810595c604162ad810586ce0416025810586be041606a810584a2041645e810595ae04160228105820a230607a88c195b6230656f88c18ab222fe3d885c4917b2b8c45ec8bd117f1ec456f48bd95c622f645188bd95b622f642985c491470624451c6491147067456e42eb85820bae0378144853b228c14ec29d05d7160412840e181c20bae1758ad891772a4c53648b99c5a22e672788b99c321ad235cc6b90f4913761b984dd89ba2272452ca9514c1228e56c88a382a6228e05a814a82430484451c07502450e16183838491430c1c450c51706bd227e0f0889f811e078a302cad90c0b181444fcb790c4122760ab889d82b22bd23a5c3b10e970c543a5406781be0942032c06700cb01945724425952a1092411c13d10470c7c411c83b19010d961ae836596aa0d923e5cae70f970f5c3e5cb5b07b11f164d987c58d7e18fa30fc7170c3f10ec32745a9815a16a6054839a84fb09f4129443f8c5e10fe30f843f97062ba219cc5a910450aa62d482a9887e0aa619c82a99ca60aa673282a99c9a1f2a14cc2a90533342414ccadd05332b6c14cccf50533084c14cc2990f8b344469247098b521f12368c43f0e110cce19c8333887e0cca2d6c5a90b5909fe21f827e8c370aa436845d18fa217422eac7d10ba90a561548295852a186e30d8d9486571f4419546e38fa21b8a171c2a905c52266154829885eb0a5417ac2a905e905f6154817c85cb0a54172c7d105cb0aa4172c2e51d05001e15480078fa2001e14a80068d5f0aa4357c2950d5d175e15485d7852a175a15cc29505730aa415cc7d105730ae472f4627852a189e1548626912b0a5444ac2a9112b186c6c7432985520ca614a8328863f0aa418fc295063d04f6154813d852a04f2174c33905d31f44174c5a905d310fc174435185520d4614a835186a235a236bc00b0dad173e2d485ce888f) (ReplayFast.packedGroup 6 0x2b5c073c19f01cf220c073c0e7035b06ac56e40e795c6039e35f80e795d6039e56c80e7898e039e08c80e7846a039e26680e795ba039e10180e78eda039e10d80e6833f2bac0cfcae3033f2b9c0cfc8f5033f128c0cfc49d033f08d40cfc309033f000c0cfc0df033f2b8c0cfc6bf033f2b640cfc6b1033f2b5c0cfcae7033f19240cfc1ad033f06840cfcae1033f1ef40cfc373033f2b7c0cfca7b033f067c15dc667057717fc15dc1f105750d4e573835391360d4e25f8353907e0d4e18d835395ca0d4e464868e81cf039c57a42bb92de094a0cfc6c9033f1ac40cfcae7033f29ec0cfc3c9033f1c5c2a940ed95d203b657180ed8d6203b656b80ed814603b657380ed957203b62da80ed8b7603b62af80ed8ad203b62b380ed8ade03b627f80ed89ea03b6076819f9106067e0cf82bb8d8e0aee13c82bb8d8a0aee12782bb8d7e0aee35882bb95ae0aee36482bb95ce0aee38e82bb91360aee53b82bb82e60aee2a982bb8cce0aee38b82bb92f60aee34782bb86360aee20d82bb882a0aee15d83538d5a215a15dcad905772b5c15dcaeb05770f1c15dc5310577094415dc37305772bd415dc0410577048c15dc361057702a430a419f833e0aee57482bb8d620aee56b82bb91060aee36382bb84f20aee36282bb849e0aee1c082bb85760d4e574835395ce0d4e35f83538d8e0d4e13c83538d8a0d4e1278353882e0d4e20a835388360d4e1c083538d620d4e56b83538d920d4e56e835395b20d4e2a083538a6a0d4e5728353913a0d4e57a83538d5a0d4e15f835386a614ce1848533913623021a9c8df02610aee33082bb8e2e0aee2ad82bb86120aee35682bb95ca0aee2a08adc833f2bac0cfc8f50b5103b657180ed95d203b635f80ed95b203b636280ed8d8e03b657380ed81da067e56f819f8f62067e53d819f86a6067e575819f8702067e536819f952a067e570819f833e0aee05f82bb8c920aee048825c81db2b8c076c6b101db2b5c076c17301db1b1c076c27901db1b14076c24f01db1afc076cad901db1b24076c25101db0dcc076c04101db04a4076c12701db039c076c71701db03b415dc41b05770aec299c53311ef03bc47bc53111ef2b9447bcaeb11ef0e0447bc6ad11ef0c241b142bb95ea0aee56c82bb81520aee09882bb80ae2b72076cae301db1ac4076cad701db0104076c6c701db09e4076c6c501db093c076c6bf01db2b64076cae701db0aec076cadf01db29ec076c4b501db0c24076c4a501db1274076c36301db0464076c0ed11ef020447bc05511ef248457a48f5831e23d60c688f595b623d656f88f5909623d63d888e194f618aa330cae70cc31984470ca7b15bd237e02b825090af2b9442bc54115b9185601781308b5319242d4c4a9094512ee0018252878f2bac1e3c1a1078f19241e3c09305150d4e29d8adc85772b9c15dc89b057729dc25a417381a205ce06a85ea81472ba4051cae301472ae4051c55f014715a4051c56f0147028c0b9c51702e705cc15dc91705770e7415dcadf0577238415dc18b0c9105ce2b481738ade05ce492817386a605ce28b8173814605ce574817395c605ce55c81738b6a05ce2dd81738ad205ce2b781738ada05ce0b982bb95d20aee57182bb95720aee2da82bb8b760aee2b382bb8ade0aee30a82bb88160aee20782bb84f20aee57482bb95c60aee55c82bb8b6a0aee2dd82bb8abe0aee2b482bb8ace0aee2b782bb90a60aee15d83c795d20f1e57183c780060f1e2d483c795ba0f1e2a083c790fa0f1e02b83c7910e0f1e29a83c795ca0f1e09683c7859a0f1e30883c78e2e0f1e3e583c786120f1e1e384ba8b532b8c2d4c8530b5319ac2d4c7b115bd0aee56c82bb906e0aee47a82bb95ba0aee57082bb81020aee2a082bb8a6a0aee57282bb857616a63e285a9936616a647e85a984b216a646585a98b8e16a62d48ade8c2b2b6c30ac0430c2b240430ac1e30c2b079430acadf0c2b216430ac0810c2b1ec430ac6730c2b0a8430acadd0c2b081c30ac5350c2b015c30ac12d0c2b2b6430ac0ab0c2b21bc130417395ae05ce02081738c2a05ce56b8173808205ce216817395c605ce56e81738a6a05ce29d8173825a05ce5758173842a05ce0b9885790ae237e08f88df8152237e05588df95be237e3d888df870a237e47b88df906e237e46f88f491ef2b6447bc05711ef081c47bc08111ef0b4447bc8f705e1249656e8925873a24960ce892583161922491c3070ab5238604088e1873a23864708923811a128a490cadd1243015c490c2bf040d247e574891f8f8a247e536891f95b2247e54a8600923b29e4536491b95d2246e163891b935a23fe46585c691bf0204131461595b61856480861583c618561568615825a185629a8adc8b5303043d544bb842a081a1e3caeb078f2b741e3c1b1078f02041e3c1a9078f0b441e3c2f1078f2b841e3c877078f271c1e3c3c709771ab422e43538a2e0d4e051835395d20d4e571835395720d4e2da83538b760d4e2af83538ad20d4e2b783538a120d4e1a4835391be0d4e56d835391fe0d4e1ce835386760d4e5728353922e0d4e2d4835390a60d4e3e28353859a0d4e308835395b20d4e38b83538f960d4e1a984bb869612ee30a84bb805612ee02684bb918e12ee3de84bb89762b8230ac91b0c2b185456e491b810a246e02b8adc8b53)) (q (ReplayFast.packedGroup 6 0x39c051cae90147028c06fcae701bf09e406fcae301bf2ae406fc56901bf159c06fc56f01bf15b406fc90101bf061406fc0df0b232ba42c8cae30b232ae42c8c0e70b2315bc2c8c5670b2315a42c8c55f0b23028c2c8c1ad0b2324042c8c8cf0b230c642c8cae70b231644336c3090cdb1924336c8e50cdb0944336c0030cdb2b7c336ca7b0cdb212c336cadd0cdb19ac336c1870cdb1174336cae10cdb1964336c2c30cdb19b43aac6670eab1f6c3aac96f0eab1d543eb459195d216465718591957216462b785918ad216462af859181461646480859195ce164614685918c921646299859195d616464e3859191822b7a0c2cad7030b18440c2c999030b19340c2c54f030b17dc0c2c1850b2310ec2c8cae50b232b8c2c8c6490b2306c42c8c9210b2324942c8c3190b230a842c8c703124d06162c88185849e06160c289298cd624a64268ade924f2b64493cadd121b23c4486492595b62496290850892430304490c43b124314f4490c5391243114c490caeb12430adc490c95b07fd24661508919887623c657288f195ba23c602d88f18a8223c61c388f180aa112a3aac75504a523ae0768ae481bf2ba406fcae301bf2ae406fc0e701bf15bc06fc56701bf15a406fc55f01bf028c06fc90101bf233c06fc31901bf0a8406fcae701bf034406fc28d01bf29dc06fc0df11d713d4475c64911d723c456f40df95d2037e57180df9572037e0b980df81be23ae27f88eb91e22b7a467cadb119f0114467c521119f1924467c1e5119f2b7c467c8eb119f2b74467c731119f07bc467c0d1119d24060d6890181ce2406051890195ce2406574890195c6240655c88f691fb020447ecae311fb024447ec3c711fb098447ec9c70aa9037e57480df8196037e06f88fd82e623f614588fd869223f619d88fd938e23f62aa88fd8c7e23f657288fd95c223f612c88fd936623f605f8ad891e7213456f476d835a1db6073876d95d21db6051876d95ce1db6571876d95721db62af876d8ad21db62b7876d8eda23ce52288f394ba23ce47988f795c623de47a88f7831a23de56f88f78cb223de3308ada91e71924479c53311e72bac479cba511e7145c479cae711e71274479c4a311e70344479c30911e70234479ca1d11e7286c479c25111e7000c479c25311e725c4479c66711e7197456f48ed89760942441c85115bd1db6574876d81461db6571876d95721db62b4876d8ade1db6441876d95d21db6051876d95ce1db6571876d95721db62b4876d8ade1db63b688ed91822b7a441c88311db063456d488391d62b7a3b3c8830ecd23ae57388eb8c9223ae57188eb8c2a23ae1688adc8a632b6c298c5210a61237e001825091832b8c460c61510af0b4456e476d8ad21db62b7876d8c921db60d6876d81ce1db6574876d81461db6573876d95c61db655c876d8eda215e529885791ea215e56f88578cb219823b6cae90edb2b9c3b6cae30edb2ae43b6c61515bd1986425866188ba19aa30ac7b10c2b29ec53645a991d62b721e3caeb078f024c1e3c4c7078f14ec56e41ad95d206b607381ad8ade06b62b481ad814606b61e381ad8ace06b657381ad857606b22aac7bd0aab2a5453643c980060f2620b8250835b226c0d6c15f035b05940d6c71d035b2ba40d6cae3035b2ae40d6c64d035b1a3c0d6c717035b26640d6cad7035b06b41e4c08107930f242aac7170aab226c2aac15f0aab05942aac71d0aab1ab42aacae50aab0cec24a43c989220f263fa83c985160f264588ae4835b057c0d6c165035b1c740d6cae3035b2ae40d6c649035b06b41e4c4f5079314841e4cadb079323c456f41ad8c9206b62aa81ad8d5a06b657281ad867606b60b981ad879206b22aac5d915d5125624a8555893215560c58555867a0d9a299c5d90c9114c602281e08793067456e43c781ce0f1e57483c781460f1e57383c795c60f1e55c83c78abe0f1e2b483c78ace0f1e2b783c786a60f1e29883c793a20f1e57583c787920f1e57583c783160f1e0c683c795b60f1e1e389188a632ba4298c5690a630aec298c0e70a632ba4298c0a30a632b9c298cae30a632ae4298c55f0a6315a4298c5670a6315bc298c64d0a631a3c298c7170a632664298cad70a63145c298c5310a67145c299cae90a670204299c28d0a67128c299c0d10a670234299c2510a670104299c0ed0a672b94299c6ad0a672bac299c1ab15b914c629885338a2e14ce3568533916214ce25f8533851614ce27f85338c9214ce247855a8a632b94298c33b0a6305cc298c55b0a6314c4299c48f0c9114c62518531831606b21e4c5d90c910f1e56e83c78a7623b21a9c22506a7067c1a9c64d06a724ec47a42bb91920aee57282bb86620aee2a08adc835b23cc076c33b0aa9039e57480e78146039e57380e795c6039e55c80e78ace039e2b780e78d7e039e36380e78d8a039e07380ed870203b60768ade833f0c2414640ed95b203b657180ed8f6203b653d80ed94da03b654a80ed95c203b6076819f8c022b72076c1a915b9039e07680e795d2039e05180e78b6a039e2dd80e78abe039e2b480e78ace039e2b780e795d6039e073819f833e06b60d58adc833f131c0cfc4870c91039e57180e78d8e039e13c80e78d8a039e12780e781ce067e38e819f86a6067e575819f83562b72073caeb01cf2b8c073c6b101cf) (q (ReplayFast.packedGroup 6 0x16441fac2d107eb0c5c1fac0bf07eb2bac1facae107eb2a541fac68307eb0fd4441c1b10c91110e22188839166220e2ec8aea8bef2a5c53643f584f20fd612783f5856e0fd657283f581020fd622183f586620fd629e83f58a720fd623e83f595d60fd634283f58b220fd654a83f488fb14f423ec53908fb2bac23eca930d09110e1688443916a110e459844285a30c6c34e42b791920ade34782b7915a0ade458869c835b2ba40d6c6c7035b09e40d6c6c5035b093c0d6c6bf035b2b640d6c6b1035b2b5c0d6c309035b08940d6c71f035b226c0d6c897035b067c0d6c18b035b06340d6c18f035b23d40d6c517035b2b7c0d6cadb035b19740d6c943035b24ec0d6c4a5035b1ec40d6c84b035b166c0d6c52b035b10ec0d6c1ad056f2b9415bc3c1056f101415bc69d056f02fc15bc0cd056f2b8415bc251056f200c25d41ad8a2e06b619d81ad867a06b62f4855a834306840d6cad7035b2ba40d6c1ad056f028c15bcae3056f2ae415bc55f056f15a415bc56d056f17dc15bc1a1056f2b5c15bcae9056f06b415bc0a3056f2b8c15bcab9056f157c15bc569056f159c15bc56f056f15b415bc2b705a30b4423ec3c708fb2b8c23ecad708fb23cc23ec18f08fb2b7c23ec7b108fb184c23ec62b08fb2b9c23ecb4710690b460c68ada856f0b4415bcae9056f2b8c15bc853056f245415bcad9056f192415bc533056f215c15bcaeb056f192415bc1b1056f09e415bcae3056f1a0c15bc2b708fb1a7423ec8b308fb110423ec24f08fb2b7423ec18708fb2b8423ec67b08fb1eac56f42d195c60b46168847d95b611f6324847d836211f6574847d95c611f6524847d947611f6451847d88fa220e53c8ade88fb146423ec4a308fb034c23ec25108fb223c23ec88308fb11fc23ec2a108fb176423ecadd08fb12bc23ec73109250b46168847d8f7a11f2168c64905a329b4168c2d115b917de33f85f791d617de4cc85f78c9a17de2a785f795ae17de4cc85f78bee233e57188cf91e6233e46788e591ca2b8a467c8cf1203183456f48eb95c623ae57488eb95ae23ae33f88eb87c223ae1ed88eb8e2e23ae3b388eb8c9a23ae2a788eb8bee23ae47988eb86fe23ae46788e585761102467c43b119f2b94467c47f119f0a84467c6f9124d19fe574867f859a19fe308867f8e2e0f8223ec47d15c116462028591969a100a249cae50927016c22543c7891e0f1e24983c78b5e2b7a0d0c1ad0343028c0d0cae903432b8c0d0cab90343157c0d0c5690343159c0d0c56d034319fc0d0c1a1078f0f1c2c8c8cf0b232b7c2c8cae30b231ec42c8cae90b23062c2c8c18d0b232b6c2c8c84b0b231d6c2c8c3190b230a842c8c59111cb18ac472cae711cb1d9c472c30511cb0f74472c25111cb1c5c472c43311cb230432648cf8cfe233e57488cf95c6233e55c88cf8ad2233e2b788cf95c6233e29988cf95d6233e2aa88cf95c2233e0c38adc91830d2447847e991921f121e3cae9078f028c1e3cae3078f2ae41e3c55f078f15a41e3c56f078f15b41e3c71f078f0f1c3f4c7e911830684460c67f11832ba4460c1ad1183028c460cae311832ae4460c55f118315a4460c567118315b4460c66d1183164456f47e9831a2b6a1e3c3c715bd1c7e573871f87c21c7e58b83da8b232b742c8cae30b231ec42c8c3190b231d6c2c8c84b0b2309e42c8cae90b2318542c8c0810b2318ac2c8c59b0b2319642c8c7dd0b23093c2c8cae10b230aec2c8c64d0b2324ec2c8c68f0b23164438fc71f0fd30a2457241a18cfe068613c81a195d206860d681a18146068657181a1957206862af81a18ad206862b781a18ada068621d81a18c7e06862a781a18692068638b81a183421fa633687e98f161fa656d87e991821fa656f87e98f621fa642587e98eb61fa2460c3c715bd1fa631587e98cb21fa615d824e878f230432441a195d2068657181a19572068633f81a18ad206862b381a18ade06861e381a183421fa62aa87e995c21fa60c587e9830e2b721e3cae9078f2b8c1e3cab9078f09e41e3c1ad078f153c1e3c717078f0f1c3f4c5170fd30c0c3f4c7c30fd309443f4c5c70fd10f1e57483c795c60f1e55c83c78a9e0f1e38b83c78c7e0f1e28b83c786060f1e18383c784a20f1e57383c780820f1e07683c795ca0f1e46483c791ee0f1e57483c795c60f1e55c83c78ad20f1e2b783c78c920f1e4608ade83432bac0d0c1a1078f0f1c467c1a10c911fa602088ea8cff028c33fc55f0cff15b433fc76d0cff29ec56f459191661fa20d6c0a3035b2ba40d6cae3035b2ae40d6c55f035b15a40d6c56f035b15b40d6c1ad0b2329242c8ca3b0b23164433fc1ad0cff29ec56f45918eda164656b859182be16460a88591897a164656d85918a4216460c685918c9216460d885918b2219fe257867f95ca19fe19d867f8cfe233e29e85088edb2b9c3b6c3070cd912f657184bd88ba12f20d6cae9035b2b8c0d6cab9035b15a40d6c56f035b2b7c0d6c7b1035b19840d6cadb035b06340d6475581921a72336cae70cdb10b41f0466182be19860a886618cc22b8a2c8c1ab15b911f60c38adc835b19240d6ca6d035b0b4456e418580c611f2073c15101cf2ba4073c91b01cf232c073c63f01cf1f14073c43b01cf2b6406fc0bf0809028e57180a38146037e3d88ade81471db4051c1ad0147) (ReplayFast.packedGroup 6 0x3b629080ed808a03b619e80ed81da0e361c68858912f2b8c44bc319112f2b7444bc86b112f180456c488f8d5a093a301c60304a1216638b854e871b2b941c6c43b071b0e3442cc38710b30c3442cc05b04a1215e74e88519e22214675688519e02214619a85e991223bba24ac33b092b126424ac517092b17a424a467f8ada19fe2af867f814619fe10d867f834219fe574867f95c619fe55c867f8ade19fe2b4867f95ba19fe2ec867f830e19fe3b9867f95c219fe575867f974a1552309cae50c2729b4309c6130cff2bac33fc8bd0cff0c5c34e46138aaa184e45d861395c2137605f8590874b212c1d2c8510a610676574819d95c60676358819d84360676051819d957206762af819d8ad206762b7819d8ada0676309819d833a0e9657183a58f622b7a0cec649033b19fc0cec857033b19cc0cecadd033b0a840cec19d074b0e9426ec4dd10b31764536467f90b219fe42985308c270634309cadb0c272b8c309c8f30c27086c309c0a30c27157c309c56d0c2719fc309ca490c27184c3b6467f95c619fe479867f843619fe051867f8abe19fe2b6867f95be19fe3d8867f85a219fe309867f906a19fe573867f968e1c7a2ecca770ed9086e0d0821b8146086e574821b95c6086e55c821b8abe086e2b4821b8ace086e2b7821b8ada086e10d85d98f622b7a271c7bd09c72b84271cae909c71e34271c0e708810f1e5a383dc84372ba410dcae304372b5c10dc6b10437086c1e3c5d9078f2b741e3c3c709c719fc271c88315c9086e10d84e395c6138e56b84e389c6223e574888f95c6223e56b888f8d62223e324888f8ce6223e56e888f8542223e0ce83a49107150419844e3909a2b7a1d2cae9074b0a341d2c307074b0c0c1d2cae7074b09441d2c9991105086e10d83a5874a138e32484e389c6223e42b8a6c89c729e456f43a5874a138e53c8ade874b2ba41d2cae3074b2b5c1d2c6b1074b23cc1d2c673074b0a841d2c21b074b138c1d2c88f074b2b8c1d2cad7074b1ac41d2c8f3074b19cc1d2c2a1074b02041d2c003074b0e9444bcaeb112f16ac44bcad7112f23cc44bc1d10ed1223e12888fc91072ba4441c6b11107113c3a6c64d0e9b0b343a6c43b11810e9656e83a58a760e961d288868d072bac341c53b097d138e57484e395c6138e35884e391e6138e33984e395ba138e04084e389c61a0e29986838d061d36571874d95d21d36358874d818e1d3633f874d861a2b92341c8bb0d0729b4341c4090d071a74341c2430d0710ec341cad90d07153c341c86b0f2114ce57585338a76131a271c4e30a67283c575421b948a086e52e821b8bb214ca0d0c0a30343157c0d0c569034315bc0d0c56d0343068410dca450437297410dc21b0d071764299466d805a09422eccad70bb32b8c2eccadf0bb30b442ecc7670bb3197c2ecc8350bb32b9c2eccb4707b514ce56b8533948a14ce26e853395d214ce1468533861214ce183853395ce14ce41c8ade89bb192426ec9c709bb176457544cf8d8e133e362824e88fb2b9c23ec3050e3d114e0a284539646051a221cae308871b1c33042d195be0b460c682d1831e0b4656d82d1909618aa10dc1a10437297410dca450437028c10dcae904372b8c10dcab9043716d410dc5bb0437157c10dc5690437159c10dc56d043700f410dc1a10437297410dcae904372b8c10dcab90437157c10dc569043715bc10dc2d104371b1c10dcadd0437192410dc5330437067410dcaeb0437271c10dc28d04370c0c10dc5170437094410dc7290437198456f403d810200f6571803d95ba00f61fa803d8d6200f6364803d8d7e00f6363803d8d8a00f656c803d870200f6575803d8a7600f60c5803d831a00f60c7803d8a6e00f6263803d840600f656f803d95b600f626e803d899e00f611a803d843600f601e84439096110e57a84438c56110e21484438ece049a1fac10507eb27441fac8f707eb2b9c1fac3070cd9041656e810581020416571810595d6041629d8105898e041625f810581260416066810584a204160208105820a0fd618c83f585420fd61d285e6820b2b8c082cadb020b1cc4082c521020b2b7c082c8d102090b460d082d181460b4657482d195c60b4655c82d18abe0b462b482d18ace0b462b782d18ada0b4616883f588860fd632483f583620fd652283f595c60fd636283f58a660fd61a183f595d60fd64e383f5851a0fd628b83f5860e0fd618483f58a120fd657383f58a7a0fd622983f587ea11f60e4847d92b2199a221c381088714cc57542d18c920b460d882d195d20b4657182d188860b4629982d195d60b464e382d1851a0b4618382d195ce0b46168847d860e11f6573847d8a2e11f6574847d8d8a11f629e847d8a8611f621d847d880a11f6060847d85862b7a168c45305a30b4423ec31b08fb2b6423ec74d08fb0b0c56f44438c92110e1c084438bb22baa1fac2c315bd068605181a184f2068657481a195c6068655c81a18abe06862b481a18ace06862b781a18ada06860d083f58d7e0fd636383f58d8a0fd656c83f5849e0fd60d683f5856e0fd657283f587ea110e2b684438ace110e57484438146110e571844384f2110e0d084438d7e110e56c84438d8e110e3628443849e110e2b484438abe110e55c8443835a110e15b844395ca110e221847d88fa0cc21fac69d07eb))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6e75683348e9b2b5c3a6c039024d149e293874d899a12923a0c04706bd0c4e3d485f6850f196418940e181c20a1e1438ad68e572b64395c14b0e572c440a646d18da21c3201bc0dd006d01960328adc8e4326642a746c995b21b260a586c996260522360c8930d833aa413f44d790a6135a33fc7e915d113be68d84ef89de34720b0c1610cff1c8456c43fb87f63a0233dc77915c116fe2df85f88c2714ec57546038e2e180e4cc860395ce180e18383d68be3007c2f8c01d0be332642f8cc970be305c42f8c1610be32b5c2f8c87b15b1135e26b85f1972619aa2f2c4490bcb125c57541438286179609d814a8bb3390c2eccb591c890cce360833287ef0fdc74045c795c6171e33985c78542171e43785c795ba171e56c85c780c6051a2dfc06315b9161e571858790d2161e42486728ad32b8c2b4cab915d1056e0ad85698e562b5a2a8c58715bd04960928ad689ef035412844e395c2138e6ae84e38bfa138e6b38d7c89c32bac270c53b09c31314270cb510a65137656b84dd98da208a26ac20110c112fe2df8adc892b125457444b595d212d616384b596fa0f0224ac64f092b2df431f43f594f620e21e6c4f7079b0f3457a438d86e61f4a1a9c4bf06a7033426343138cf6188a178c03906bd0a6e0ab829b82b20a6e14d837285db360c176c5f105db35746b342d187660b462cb855085272b94149c29305a32d341c342bb86260aee1d88740846711b43a4422d901e08b63ea82528453138457a421b95d2086e4cc864c83f735cc0fdc8191ae906b657481ad91fe18fa0d0c36303432d1c1b0419d870223120c9c717032726640c9c5e515cd063e574818f8e9a153a0c5c229031708b457a4105832604163ad8ada81db02ec32340a381b6028e06e824c807b2ba401ecae3007b2ae401ec55f007b15a401ec567007b15bc01ec56d007b028c01ec1a1007b086c01ec19d007b00f4076c51701db03b4082c6c9020b1afc082c1ad020b2b64082c10503170aec0c5c18b031f06340c7c18f03f72b7c0fdcadb03f7039c0fdc84b03f70b440fdc1d103f7166c0fdc76703f707ec119c18904671294119c30704670c0c119c25104670dcc119c00304670104119c2530467049c119c23305db1c5c25a42bb8ada0aee2b782bb8ace0aee2b482bb8abe0aee57182bb95d20aee05182bb83420aee10d82bb807a0aee55c82bb81da0aee0d682bb8d7e0aee56c82bb8d8a0aee13c82bb8d8e0aee12782bb820a0aee28b82bb89460aee17882bb89aa0aee57382bb95d60aee1c082bb856e0aee30982bb94f62b7a0c4c4d5031313c40c4caeb031309440c4ca1b097504163d88ade81db2b8c076c0ed020b1ec456f40ed8a2e03b6076810595c6041656f8105820a06261fa818981ce0626168818994da06263b3818993d206260c482bb95d20aee57182bb91ee0aee1a982bb85761a3a0c4cae7031310b41ee40ed851a03b625180ed85e203b618180ed89aa03b627980ed95ce03b612880ed95d603b650980ed943203b656e80ed95d203b657180ed830e03b639480ed95c203b618c80ed90d203b643880ed86fa03b61c480ed859a03b632680ed86922462073ca7b0ed900f62b6803d8ace00f62b4803d8abe00f62dd803d8b6a00f6574803d95c600f655c803d814600f610d803d8cfe00f62ec803d81ce00f652e803c81cf15b4073c56f01cf159c073c56901cf157c073cae901cf2b8c073cab901cf028c073c1a101cf086c073c67f01cf03b4073c0e7031315b40c4c56f0313159c0c4c5690313157c0c4cae903132b8c0c4cab90313028c0c4c1a10313086c0c4c67f031303b40c4c081031309e40c4c83f03132b940c4c18905db1afc176c6c705db1b14176c1ad05db2b64176c2b7049d0626574818995c6062655c81898f7a0412073cae101cf039c0c4c081031309e40c4cae903131afc0c4c6c703131b140c4c1ad03132b640c4c24f0313244c0c4c2b7031302440c4cae503130cf424a40e78312039e17680e795c6039e57480e784f2039e073838d871a13761678adc871b2b641c6c9b3071b171c1c6c7c302090bb657182ed84f20bb657082ed81ce0bb657582ed81020bb6176838d95d20e3613c838d95c60e364d9838d8b8e0e363e1810485db0bb456c425d819e180a0c4c081031320fc57240ed8bb203b657180ed974a03b62aa80ed95d203b65d280ed941203b650380ed8bb203b613c80ed95c603b657080ed81da06260c4825d84f20976574825d8d8e0976362825d835a223a0c4c0e703130b340c4c18904bb2ba412ec4e304bb110412ec75d0e3d06260c4825d871a09765d2825d8bb20976536825d951e097638b825d94120976503825d8b560976040825d84ba137604084dd86fa137644b84dd831a2b6a12ecae704bb0f7412ec30104bb1d9c12ec62304bb1a5412ec0c104bb073412ec25d09bb1da426ec09111bd0e363c6824e83132b8c0c4ca6d03132a3c0c4cae903130b340c4c717031302040c4c71f03130df40c4c89703132b6c0c4c78b03132b740c4c349123d03b6076818995ca06265708189974a06262ec818995c6062626e81899526062653681898f622b7a076cadd01db2b94076cad901db2b8c076cae901db1afc076c33b01db1504076c0ed03132b940c4c54103132ba40c4cadf031323bc0c4c33d092903b656d80ed8312) (ReplayFast.packedGroup 6 0x2bd2019c051006508ae11589688f77200c3dd4987885e0d7a324c18d0c911f3e24e82b9820a18aa085c4a102171f3c085c49d0217042c250400792ce001e72d8007929a001e00382b98d760ae64ba82b890831394420c6cf1081261653c8ade9307167c341498192ce26064a689818c4e260625b8981909e0ca24bfca790f1925f656d897d831a25f629681e092f7299c4bdcba714c100ae015897b809a12ca4bcc07d12f3013c27b49778a5a0d724bace2d12eb176471744e589ca25d64ba897795d625de7aa8977953a3d5a272c4e515c125d67aa89758b423d5a4b9cd6d05d906160c28ae4842f0a843394215842a085e10b812c92db15fc4b6c55112db1d7c4b6cba914cd25ae404896b84e62b824b4c62b12d30f5434b4733831a1cca4b3cd3112cf1ecc69949658a421412445cae11117357c445cd6b1115059e0b3814692c7010c4b1c397034125862f48f0092bf23244afc8cb049d0bc621682f092ab10b44aa495d860e0a324adc6b30ba10126183895a808f011c024c04915b5256e2bf84a492b302344acc0a704c5255e183836692ab01041b44407880e2556590840892a70e744a9c3b307c525466b9895184de35d226ecae509bb10e426ec06309b9253e2cb860089bb2b9426ec54109bb0cec1c1431f929a0c7e18f84dc929b31544a6cc5701c123966a988e59ace23923d9c7b315c5252e4318e3a929302f41ff47e38f5a1f8e3d7824e863f0c7c3f1c13d0fc721ec64146378a42141a11cc1cd04731f8c11cc2390c6f198c31bca9f0c6f18dc55149458612251618383f4806300c44a2c04f06c5250e017894380520d8a49bc251126f0c141d749339c8624ce1368e4484033944100c2011267390c499ce45126723ac499ce21126723ec499c1fb12631754498cd7d1b2524be721892f84fa3912496c0e1125b1c5c166492b87620932494c09504a1249e3608eea924b0a9436043f587ea2b9a490c18d0939247e1ec891f80f20f822eac8ad0ba9174645685d085f322b417c46e1915a1b82155c8ad0555001e4568006857322b415c42e9915a0ba248ccae71233094448cc39d12330c041ef49158ece245631189158f6e2b7a480c3b106170c2c33243399dee0ce65758339865a0ce678083398672240638a89019dd6240638489019dce24062a38f1090030f84400c3dd10030c04400457d8afa0a1247fc46b0a1123f622b88f78a321422265c1af099523ce20488f380e60ffa255c5410955135671e84d491e31d3c46b4843956a29822fdce750bf73a342fdc6ff0bf71b442fdc7110bf7173c2fdc2830bf7210c2fdc47b0bf71b342fdc5b90bf73c442fdcf010bf717a42fdc75b0bf73a742fdc6d30bf717ec74047f19b021fc617687f18bfa1fc2477cd1b11df1e7c68e48eb9c8623ae4828e4491cb35fc472cd470d151b0e78686c39e1e1b0e2a386c39dce1b0a451cf0911473c2c451ca1d1145237e53b88dc820b041456f485595be215632c88558f6e18aa423c84710ab215457b48cf8e2e1e2a462cae9118b2ad4462c15d118b0544462c6c71235042608488c5821e0d7a460c28d1183145c45ec093094922ee158862a8aab2ad42aa468395d61a0e0d786828d9302cc36447b58f6a22ee3db824e916b2b9445ac545116b018c1c148b38ec61902458c551116315fc53448ad9b4222b61588d9e82fb05f4456cd091a21228e78488a383123c2a44bcadf112f29e4315472595be1c963d8872594f61c9632f8725820a1c96426862a8e471c8c392c72504a5224e28b889385fa0d7a1d3caeb074f16541d3489195ae22462168891808a17ba006c0a300191ece3d98ade84230844448c20d15e9223e56f888f94f6223e3d4828e85132bac144c289111f1514447c317111f2d8432147d181c218fa312c86f0c4b1a8c312421f9d32087e74d821f8bf6087e74086bc842f085c10fc21f07391b7e57486df935e18fa36dc6df0db71b6c3e8cd730fa335d43e8cd6b0fa3357c3e8cb411ab91dde33a8777839e19f2387ca630e1f2e54535470d81c219aa2d5c7590b572b6c2d5c5ab0e1b1d5c386c77703c90cde19b870e8be70cdc38645d58be61752171c2e31a5105f60be8d2a8e1f2244387432d91223bc213fc27f065b3a5c755432b86560cb63e8832d865a38aa432c32b1c4d218e1958e2484ff09fc44943359d5e0cd2158c86305632b7c158c86505630ac456b486395b6218e4318ade905720ac57544ed91e213b21c6c01f0719049e56b812782aa049e051812685770d1415dc24d0577182415d487790ee2baa35cc6590d711db62a8876c833f226c0cf443f887e2b8a073c55101cd1f163e28ae88e8f1d1c56d483390662b7a39fc73f15c521863d788618cb21ada393ca770e4f271c53145ed86821c9a14bcaeb052f16542f6400d801a0a5a3a5c551150900de02e803689b70cfc26dc46d0e9509f647d827d84da09f6482827c84533c24114cf0b0453136c114418989e606223b9c46f0ee50c6618c8ae289832bac260c0c90983035c26048498f5a21263a788498ef61902170c30905c118e630d8638907f2ba441fc999107f1a942a746cb8d962b5a41ccad9107302cc0a542878f4e0a1a411ca9314d5203e53d8a668fd32a5c53347d581de2bd23e9c46d0fa711bc126478d8f62298a3bcc6650499185655a86148ed30de43aec5170a09)) (q (ReplayFast.packedGroup 6 0x1c9424e46e1865a1b8678086e188921b8678886e18e2a27ca008cae7002310b4400400d80220036009800c86571b8419542ab85560caa193c2ab0dc50a0e1418326863b0a0c18e46f193161bc2354c98b1cf5168e4c58e7885c70b8c4c7417d82fa263a17ccd9905f11686693898c8af716842bdcaeb0af72a742bdc5a315c10ba636b82e88af315ec2bc43b795be0ede32383b78d520ede1db882990522b9a4c1c9b313b9253e147899a89ef13dc571454b8a962b92347c9c90d1d24464a78ae0921f260c5754387935a0e1e572838788760e1e4d7838792220e1a312c62515b124063588901921e2b5a1c6c01d07191586232856085670ac415946a38d462b8a234c46913d1085e0708216910f0bdc480462d910e2b720cac105032917ee03285fb95aa18b210fc21f054913ae01f84eb82aa13ae10784eb80ae0212085c15702170564085c89d0217042c275c5fb09d713ac4b34895933e3c2a160c3730581174644a85d0915b22b47844a2d94263c2a4fcc6d113f33a744fc48df9b1227fa344c2590d1301c413045b18b6223922eac44111bd0a5614a85d483ef07dc34447c78e221f1a515c4b70d0d28962f48a259dd628967808a259dfa28967888a259e1a11ee2dc847a83cf079c512cb0903c90a6614c898c9323393c4c846a38d46289643784f6942f0dcc39546078f7e181a22cc15908b3116450bc5fb075d16c62d88d7c93c32b744f0cd0913c3084c00349a792f2269e1b989a786221a72303c5fb12cd11ee223847b8b5a11ee141847b8c0e11ee193847b88f60bba4b3c4a512cf2cc424f448195d212064c98481934e193a0c5c18b04a10a162bd8285855e0a12085c15702170564085c10b06e505de240817782ee094a164c2c915b116c62fe8d5e892f3c2424bcf0b092f125c2d8c4f30b6313c42d841bb83762b62455c9e115b1152e455896688a735cc229cd75020309bc08043d383f2096a0ddc0bf03770b3c22941b78a9606de0dd81b6807700ec1b1416d82f205b60b683d382ea0f4a4fbc6c113ef0cb42a3cf010a8f207c2a3c7150a8f3bac2a3cee70a8f151c4fb49ef9ae627be6ba89ef84e627be137833c841b08344f7494d808e19f216ec06505b922e672188b99c8a22e6475894c8387070c33e410b8322042a0c4ca1d0311175e56e85d79a12175e10985d68f4f33d43d3cadb0f4f2b743d3cd090f4f084c3d345d9932217662ec88b8942b38dc5064a119b2e0be227bc7a309ef2134339405580aa13da507cd25131925261df89488cef196433b4a0d9c9a2642164c2cf05911e9e19184b686930d2457446778f4e19da505c1a90c0122b64568f0a8b6f39442dbc6f30b6f262c2dbc6d10b6f39e42dbc7110b6f3a2c2db4a05896e354a1ffc58107ff0ffc16cc31b05b1280e25b868a88130e7420448578c0e11ea359c6b310af174442bc6b510af24bc35d47098d16256a297ce4d0a5f264473a43918a5e26421c5c47714d90c36572830d861a0e2e1c8838a8b6f215c3844583800a16da204c4090b0710142c1c30d0b0528066b38a01926238824ffcd930ba923ce20488f391e6019a4fec04313fb0e5c1b149fb9d1627ee37f89fb8da627ee36889f98eb627e638889f98bd227e678089f79e2227ce2dc88408fff1ffc4c847c78f8e1c22456c4f1115b13cc1284233877a08ca10fce77043f3a1c10fc21f115b22b474c457995b615e62bc89f38bf627ce10889ef855a078a4f5c0b50e55037602e80dd81ba17b24cdc69713371a544cdc2b1133527a611d87328ec32bac3b0c76113d3287434447d58faa09324f3c0bb0499278605f845293b703844edc6bf13b7030c4edc9db15b1277656c89dd887627764d689dd829627761b989dd92f227724efc06502612776064840093b70dcc4edc109113d21864258ade8cf3093c33cc67910c1275e35a86ba92cf23ec4b349d588a62b623c6ca7b0f19170e56f85c39502170a4e6cd73139b25ac6ba49cb9c86229e3cb8e449027229c40949c58aca127215cc4a50573128415cc5510571270e15082609383150456e49bd8d622b8a4ddc9b30c89070e0e1837e8fff38bc3ffcae50fff38643ffc3990ffd26de4cc867c820325ac12840fd820203f242dc7f910b7094442dce9310b7105c74a452f9c5e14be572852f9c4614be71b885a81fb03f40f043c99d260f2674a83c98ff20f261e4852e8d1f226c347c8af0d1d26ae13d8252934329ec56f4987930e0dfa019c0350065267e509899f94322bda4cdc10503cd259e572896786aa259e5b98656929b23ec12948ad882639aa3eac35b01711b0e57586c39dee1b0e77e86c28d9b1b3423d40e986be03a61b180e981d21f522fdc5790bf715ec57a44e589ca17ea19cc4e50671207e272881e8553396c154c4e505512176272885d9cb6217243ac96710eb253443a470989ca1c2235dce5b0d750a564a6829592ce0a52378ce5b0de1120e72d848285eb253417a42e59cb60b964a682e592ce0b9645682e48d5f2534357c9670d5d175e4a685d792ce175a313c94d0c4d22564a6889592ce2252194c94d0653259c194413d929a04f2174c4e505d3396c17444b792ce12da1a8c96706a325341a846d792ce1b5a005c9670017002c4cdcd431ab50a0e272828288f7139423d49919cb6398a4c7c9671a7d26364b38d3a9317396c732498981ca) (q (ReplayFast.packedGroup 6 0x42e4d0810b956a042e2aa810b93a2042e4e9810b899e042e079810b8876042a142cae3050b2ba4142cad7050b2ad4308410f867e043e2a0810f95ca043e29f810f8a6a043e56d810f8a32043e22f810f8876043e4d9810f821e0a1656c828581460a1605d810b8e56042e142810a865f2b6c197c045065f0634197c1e5065f07bc197437587021552197c18d065f271432442d395b60b4e0c882d389420b4e05281e4855f08f4157c23b0ed1088e55a8223833a088e362854e81d3105c07440df81be2b620fac43b01bd07ce4328e3a812f08f404b4187855e15f20bbca771315037e2cb80de82231a944dd41098a7a042656d81098a4204261ba810995c604261978109808a0426574810995be0426084811189fa044619d811195ca044656e81118a76044657581118d1e04460f98111869a04460fa811184f204460bb81118a760446575811195ca0446540811195d20446111811195b6044602281118b2e04461678111817e044611d8111835204460c3811184b204461328111820a04463d18111901204462cd81118d2a044608884288447262c570417795b205de4d981778f8a05de2958177956605de556817782ee088e11d873282ef2b640bbc54b02ef2b940bbc9b302ef133c0bbca8102ef2b840bbc7a302ef19dc0bbc86f02ef14740bbc24f02ef18a40bbc39302ef18140bbc90502ef16ac0bbc90302ef05dc111c59b04472a3411141f5867607d657281f5867e07d61a081f595d207d61bc81f583ea0b4e1ad82d38f620b4e29d82d395d60b4e56d82d395020b4e57482d3808a0b4e29082d381460b4e4c582d395c20b4e2cb82d3847a0b4e35582d38c020b4e3b382d383de0b4e46882d391ae225a0facad903eb2ad43e241f38a7e07ce29a81f395b607ce19d81f395ca07ce57481f3808a07ce29081f386ba07ce16981f38a5607ce21d81f3935a07ce4d981f3821e07ce13c81f3899e07ce55a864c82232b6c088c04502231484088cae902232664088c65f02232134088c52b022318ac088c9b302230414088c8d7022314c4088c0fd022307d4088c1f302230444098443595c210d62cb84358476282a087cad9021f10d4087c33f021f0d04087cadb021f0114087c521021f0de4087c35b021f028c087c0bb021f1cac087c10f0a9305542a4c1530a9322742a4c89f0a9309442a4c5890b0112a634385b088e720c4239c67108530ac4214c7670bdd042656d8109865e04265748109808a0426571810986ea042629081098f1604262f58109919e04262148109886a04262958109887604262548109935a04264d9810995b204262a4810988e2042623981098146042656e81098a7e042606e81098aae04261ad8109817604263aa810982121caa2a4cadb0a93030c4b244a995ca12a62a08adc865f0cbc57444158f4610563dd87d6865f2b5c197c999065f2b8c197c6b1065f0dd4197cab50c990c7618e832e86eb117c1ba43d391ae18aa1bac34906eb2b6c1bac0c312c90dc606e8ad686d72ad41b5ca770bed0af627189fe836f32640dbc723192d062e09e8322826f39442d1412b941a04ae4c8812b91d604ae35a812b83f6256a077cadf01df351c077c5fd0e1103a620e80e9882a062a061cadb018713ec061c4f501870f4c061c6e301872b84061cae301872ba4061c5b5018714f4061c4ff018704dc061c56901871dc4061c8cf01871e2c061c5eb01870114061c429018703bc061c5670187157c061c56f018715b4061c96701871274061c8c101870634061c0e9018717ac061c0d7018703bc061cadb01870114061cae9018727f4061c37101870dd4061c36b0187276c061c8f301871994061c54f018726bc061cad90187042c061c0a3018503a657280e9859a03a649680e98d7e03a656c80e9821603a6074812b95b604ae303812b895204ae156812b922604ae06281e281d302fc074c0e9025706dc095c1f9091103a657080e9922603a612c80e9825603a615e80e8836f06dc2a447718ad21dc64148ad68bab3bb42eacefd0bab3c4c2eac5b90bab111c2eac2830bab0bbc2eac8570bab16b42eac4491e190f4e4c683d395d60f4e37183d395c20f4e57183d395d20f4e2da83d389ea0f4e27f83d3826e0f4e2b483d395b60f4e4c783d3919e0f4e3c583d38bd60f4e02283d388520f4e56f83d393360f4e3b883d3859a0f4e49683d3899e0f4e35f83d38d8e0f4e13c83d38f5a0f4e3a983d395b20f4e56e83d3859e0f4e06e83d387a617562ea8aea87a7165c1e9c35b07a702fc1e9c75507a70ac41e9c2ad07a704241e9c69b07a703a41e9c13107a709d41e9499b95ca266e2a08adc931f2b8c4c7c569131f2b5c4c7c611131f2b944c7c54115b9263629d8adc8dc72b8c371cae90dc713ec371c4f50dc713fc371c5690dc72b6c371c6e3131b2ba44c6cae3131b29dc4c6c98b131b2bac4c6c53b15b91b8e371898d9342263656b898d919e26364c6898f8a762b724c6caeb131b15544c6c9d3131b27444c6c4cf131b0b344c6cae5131b150456e498b938e15523aacad90eab2b6c3aac1e30eab227c3aac2110eab07cc3aac1f50eab16243aac1310eab0dcc3aac9790ea920a657188298c2220a64e08ae490031aa44fd4779806e1de222cc0bf0e55055e0a9815782ae11660aa84588e4b09cc12842e99df20ba2371c55f0dc7) (ReplayFast.packedGroup 6 0x27de57089f7817e27de16789f7917a0a72361c077025111ee77b847b9dda11ee77e847b8d8611ee789847a93e72b7c4f9ca8113e7215438e4891856222464258891909a22464488ada8b7f16fc33949eb92d60e3205cc471017127a62d189e99d1627a674e89e98de627a63ad89e9866e27a673a89e99d0e27a674c89f693bb01e44eec06d08090f1e57383c7878e0f6a347c61b0d1f2b74347cd090d1f344434749db9aa2276e44589db9ada1fc24e4c01d1393005c4e4c0b513930e7420249c580da271603983da86ff2b5c1bfc65f06ff26641bf49c180fe270603b83da937b10444dec0b5137b054c06c47f78d461fde56b87f795c61fde43787f78f521fde35f87f789b21fde18c87f785621fde56d87f78fee26f628c874693770c1c1f149b590622b7234fc1ab0c9101f656c807d816a01f634f807d80fa051a479c8f30a3d243e18f890f8c36243e688890f941e243e6a9890f86a2243e2d88ade841b083456d446d95d611b618a846d88da243a4d0cf11063b16e418e499f95ba267e102899f86a61cc24cdcad91337054c4f54895912a3c220f3c1e715b5263e02e824c90830c1439846cf95b21b3e64186cf9076189a337c4570cdf14ec285431d8d9e0c76420831d8d9a0c76297831c844319bc31142199a36086668e821995ba08661108218931b03044c6c705028923ae05388eb811a096a45ecae1117b068c30048a58f7a229245dc0891177023c10148439526210a459c39d0e3d22ae20288ab8876174a44ec2cd113b193c446c8c9099d1b8677c86e18dc22baa435ca7b06e920c6418886b95be21ae435888d88ca22361d08ae890d71504198484788ba152241cca7710710b9e57082e7835e0b9a41cc71d14c520c622f8882905322f424e468d94261a32406c3811165105e42984168fd306bc57042c5858a2ba223cca0908f3281c23ccae908f321ac23cc87308f1082639882088f7719642e147638ec621221d0c7b107432ad41d047718f621da653d851c88f30df423c4761952e1d862738761859e2b823abc7bd0fd1190e5758643835e14ca10cc21904a1034e0698643818e190a3aac7b1101d1cce710873389aa1cce71e87338b461cce37287339d161cce37887338dfe27e2391c03d068919e657486798d7e19e633c8723844e03ca143c6c5050d0b164af82c48e130234384c0a504051b8e4258ade8d931efc29946a595c21a9616786708d1f181c342c84f141d162656c858980c6162616785888cef0694299467195c219c62ca8671835e0962319cae10c6716544464629909618a63f1866a85af148416b46078c72181e40685a0853f21bc14f46058562047a160cad9058307f416045f795b217de0a986c88b571ef42d5c71d06d5162656c8589887222aa23bc67308ef29b423bc86b08ed152e740854b843e152e369854b8d82152e19a8a2488f3281c23cca0908f32ba423cc6bf08f3153c23cc9a908f326d423cc4790a97211c2a5457d945a3c222a5ca210c6515263d88549909611d2254cd4709533544254c4a915bd14be55c8ae88a3b299c28ecba914c5128656c84a182a620e223ac66b08eb2dfc3174429909a105e358866a845b38b4116cae5045b1bb4116c6e7045b390c116ce45045b23ac116ce3b045b23ec116c863045b08b420acd7d05f10ea609e83a9863e0ea664183a98d4631b21d1c68507472e2c23a416b82d60e8e3ab841481bf037c1d1cae107472b7c1d1cae307471ef41d1cadd074714ec1d1caeb07472a541d1cae9065f2ad4407401980320cbe00b832f80361fda177ce510de10b4e56f82d38d5e0b4e2fe895a850b07a4142c8d711750a0e22f8768821f181c087c2ad0245042e572810b9c5e042e1cc8a1481df3574077c0ef15c1042671b852e81cb0a0c17740df95ba037e2a080df95ca037e57480df85a6037e06180df95b6037e56e80df8212037e29d80df88be037e08580df88d2037e3b480df855e037e57480df8a32037e28280df8692037e2a080df95ca037e1a080df95d6037e29f80df8a6a037e29e80df808a037e57180df81be039645b80e5935a039632b80e58a56039638b80e586ba03961d180e58af20a1206fcadb01bf0d0406fcae301bf011406fc46901bf2ba406fc34901bf150406fcae501bf14fc06fc53501bf146406fc45f01bf043c06fc59701bf0d6c06fc52b01bf15dc06fcab501bf1c5c06fc57901bf1f1406fc35d01bf03ac06fc0e501bd0b4e56b82d393320b4e4de82d3859a0b4e55a8ae2850b165c142c35b0aed042e56e810b8a82042e572810b850a042e570810b8212042e56e810b8a76042e574810b8186042e56d810b8a32042e22f810b8a0a042e1a4810b95d6042e2a0810b95ca042e29f810b8a6a042e29e810b808a042e571810b85a6042e085832f916e0cbe4d6832f95360cbe32b832f8a560cbe38b832f86ba0cbe1d4832f87460cbe3b0832f8af2259a085c0c302170424085cadb02171464085c45f02172b74085c50502172b8c085cae902170d24085c32f02171da4085c10f021714ac085c0c302172b6c085c10902171464085c45f02172b74085c53b02171414085c53f02171504085cae902170d24085c32f02171da4085cae102170cfc085cae302172bac085c53502171c5c085c10b082f2ba420bcae5082f2ad43e2410b95b2042e051810b8176)))) (q (q (ReplayFast.packedGroup 6 0x13e412ac61104ab2b5c12aca7b04ab2b7412ac03104ab15b412ac55f04ab159c12ac56f04ab2d9c12ac71704ab24b412ac61f04ab0f0412ac2cd04ab27dc12ac99b04ab1b1c12ac6c504ab00f412ac2550773082c1dcc20f07731cc41dcc3750f21095656e82559336095656c825594f6095657482558406095612a83b995b20ee657483b995ba0ee63f083b9807e0ee602b83b9869a021212ac02704ab22ec12ac1a504ab127412ac98b15d5009e10180278362009e56e802784a2009e2c080278182009e05d802784aa009e1268027804e0ee61cd83b985420ee61dc879195d61d4e18888f28e9323443a4c7b10e930bcc3e74587817600321f5cadd07d72b8c1f5c56d07d7157c1f5c56707d715bc1f5cae907d72d9c1f5c56907d71d4c1f5c34907d713e41f5c4ff07d723dc1f5c94307d7161c1f5c56907d70d241f5c4ff07d72b9c1f5c03107d715b41f5c55f07d715bc1f5cae907d71c7c1f5c73d07d710441f5c74907d700f41f5c02707d709341f5c09d07d70f641f5c71707d7040c1f5c3eb0f2303b456c45878b0e1e46571879195d21e4635887918e2e0b322c3c3d90b0f247c2c3c3e10b0f1d9c2c3c94f0b0f2b8c2c3c7b10b0f21342c3c6b10b0f19cc2c3c2a10b0f2b742c3c7310b0f08142c3c1b10b0f2b9c2c3c5bd0b0f17042c3c2510b0f2bac2c3c8bd0b0f22ec2c3c6c30b0f2a542c3c5870f2312743c8ca790f23271c3c8c8890f231e4443bc1c310ed253e56c87c49287157c4a1c56d12871d4c4a1cae712872b5c4a1c71f128710444a1c03d12872b9c4a1c943129f02741bc4943885a0f6247bcae711ef23dc4a1cae712872b8c4a1cae912871ac44a1c40d129d23de56b88f7881a1c7a3a9cae70ea72b8c3a9c56d0ea7157c3a9cae90ea715a43a9c75311ef23dc4a1cae7128715b44a1c55f1287103438f48f795ae23de35888f7881a253a3a9c8f70ea715a43a9c75312872b5c4a1cae912872b8c4a1c6b112872b9c4a1c9430599253e574894f87c2253e38b82cc92871c5c3a1479195d61e4638b87918f22250e1ec8943895e250e3b389438fb2253a47bc56911ef2d9c47bc5bb11ef16d447bc56f11ef159c47bc55f11ef15b447bc03111ef2b7447bc75311ef2b5c47bc8f712872b644a1cae912872b8c4a1c7b1128721344a1c47f12870a844a1c6b112872b9c4a1c2cd12871c5c4a1c3d91287247c4a1c3e112871d9c4a1c03d128717044a1c521128709344a1caeb1287012c4a1c55b128701644a1c39d128729e44a1c98b12871cb40d948f795d223de57188f78f6223de42688f788fe23de15088f78d6223de57388f78d4623de57088f78a4223de16688f78e2e23de28488f7923e23de1f088f7809623de29a88f784a223de20588f78346099a3a9c90b15cd12c648f855a87db00f412640318ea600c601883ed95d60fb619f823285970a84165c86f0597170456c4031867e00c62b4803196ce00c62af80318ada00c601882cb95be0b2e3a982cb8ade0b2e2b382ca85e71ec4179c8d105e718ac179c5c511ad0b2e47b82cb95c60b2e33282cb8f620b2e57482cb85960bce48f82f387c20bce1f682f385e612c64858ae685e72b5c179c6b105e72134179cadd05e719cc179c2a105e71484179c55b05e70bcc258ca790963262c258cae10963068c12c430b91a2085a165c66505970b2c185c31506170c2c258c00109632ba4258c717096324b4258c2cd09631ac4258c6bf0963133c258cad709632b64258cadd09631c7c258c3e709630fb4258c9f9096327dc258c72b096329e4258c4b112870dcc4a1c4f312cd0b2e57482cb87de0b2e38f82cb87c20b2e56b82cb8d620b2a47bc01511ef003c47bc01311ef1f5457248dd8a8223da453ca7911b91d4e018875385f62b9a1c6c38d0ea709a43a9c27115e91d2657187498f621d2642688c68e4b2b8c392c8450e4b21a433946c390e20e521afc8a7141900c617e8030817314ec43640318ad200c6571803195d200c62b68031817200c657280318c2200c656b803195be00c653d8031802a00c60008031802600c62af80318ace00c62b7803196ce00c6290803186f200c6022803186be00c64678031861600c63a48031925a00c6166803195d600c635f8031899e00c656c803193a600c62aa803195c200c605f803193f600c6571803195d200c62b68031817200c657280318ad200c6308803195ae00c600a8031802600c61bc8031919e00c616680318d7e00c656c803195be00c653d803196ce00c63a4803195d600c60008031899e00c64e980318aaa00c65708031817e00c602280318a4200c61af8031925a00c6361803195ba00c6018872592861222361cae30d8715a4361cb670d8715bc361c56d0d872b5c361cadf0d871ec4361c0b90d872b94361cae90d8705dc361cae10d8729dc361c0150d870004361c0130d87159c361c6c30e4b0de4392c2b10e4b233c392c30b0e4b0b34392c6bf0e4b133c392cad90e4b1d4c392cadd0e4b02fc392c59b0e4b22f4392c7250cf51b0e56b86c395c21b0e00a86c380261b0e57486c386f21b0e46786c38f161b0e18586c3859a1b0e49686c38d7e1b0e56c86c395ba1b0e05f86c3917a1b0e33d86c384a21b0e1b986c293f723044fdc37313f72b744fdc60113f712244fdc1f910d927e64e989f98aaa27e656e89f795b2) (ReplayFast.packedGroup 6 0x2ba41cac027072b0c241cac365072b0fd41cacad7072b2b9c1caca7b072b2bac1cac157072b2b941cacae3072b1ec41cac031072b15b41cac567072b15bc1cac6c7072b03841cac6bf072b1b141cac313072b2b641cac381072b0dd41cac279072b2b841cacadd072b18041cac1b1072b21241cac521072b01141cac0dd072b09341cac097072b02641cac76706d70c0c1b5c73105090d96183802686271b1c189c6c5018d0b1e4398394850f03e4143c56d050f159c143c569050f027c143c405050f10ec07940c78702031e12786ac810b031c34e403782ae00de5728037804e00de5718037806200de2b680378abe00de2b380378ade00de574803796ce00de2b48037918a00de56e8037858e00de56c8037806e0216358808581c202163628084833b0284092408595ae021656e808595c602163d880858a420216022808581ba0216042819d833a0a1e53d85e2810b2bac042c307010b2b9c042c085050f2b74143caeb050f14ec143c7b1050f043c143c71d050f0dac143c761050f2b84143cb11050f06bc143c671050f02cc4cf40858502021629280858606021634f8085849a021604c808584a20216398808580ae02160428287869602e201bc2c7006f2b6401bc8c5006f2ba401bc9ad006f1ec401bc63f006f0d2401bc0b9006f2bac01bc945006f0c1c01bcad7006f2b9c01bc037050f29ec143c19d050f09dc143c28706271cd457042c7918a0b1e57482c78f620b1e35f82c78dbe0b1e1a482c781720b1e57582c7860e0b1e57382c794f60b1e35c819c85370dcc14dc29b058f031c163c0cf058f13fc26442818a4a0a06181837284ab02cc12c42238cf218520abc15715b903a620d80e883a70ccc23d415796ce04720a7c0bd029f02dc391413995ce04e62908139808a04e646881398e7a0042057c20b015d04762a0811d867621b2013c027023b2b9408ec33b023b009c08ecae5023b2b7408ec541023b2d9c436411b8236047608e81e2815f068c1024099815e026209ac5191241043e53c810f8e3a29b207cc0b501f302ec1f640eb831a0a3206bc7b101af212c2e240c981760032061c0bb0c8d027e2b7809f8b0e027e20883ec804f15a4013cae3004f0fac013cae9004f1844013cad7004f009c04fcadd013f233c04fc2cd013f1b1404fc6c7013f29ec04fcb67013f027c061c375018702e4575409f96ce027e571809f8f62027e56e809f95d2027e1f5809f94f6027e013809f8ad2027e308809f95ae027e467809f859a027e363809f813e030e35f80c395b2030e36280c381c2030e2b680c38ace030e2b780c393ee030e30080c38f3a030e21d80c38362030e57580c3913a030e1c080c390da030e42480c2813f2ba404fc9ad013f088c04fc0b915d5009e2b4802795d2009e1f5802795c6009e1a480278f8a009e56c80278902009e27f802789f2009e308802795ae009e56e80278f62009e01880278ada009e2af80278ace009e2b780278b6a009e2dd802796ce009e12a8027804e027e070809f8146027e079809f858e027e166809f807a027e21d809f9362027e4cb809f816a027e4ee809f808a027e202809f8bde027e1b2809f81d6027e20c809f80fe027e156809f8422027e33d809f95ea027e101809f8502027e07c809f8102027e34c809f92ce027e2d381e6804f0954013c569004f2ba4013c3eb004f2b8c013c349004f1f14013cad9004f13fc013c611004f2b5c013ca7b004f2b74013c7b1004f15b4013c567004f15bc013c0c9004f0954013c569004f2ba4013c3eb004f2b8c013c349004f1f14013cad9004f13e4013c611004f2b5c013ca7b004f2b74013c7b1004f15b4013c55f004f15bc013cb67004f009c04fc177013f259c04fc49d013f041404fc18d013f011404fc379013f0d9404fc0b1013f03b404fc09f01af035c0ab402784aa009e2b4802795d2009e1f5802795c6009e1a480278f8a009e56c802789fe009e27c80278c22009e56b802795ba009e2b680278abe009e2b380278ade009e2da80278b76009e5b3802795d6009e013810f8876043e21b810f81e6043e289810f8d8e043e022810f86ca043e08781358b5604d60a78135827204d609a81d383fa269a0a7c71d029f2b5c0a7c045029f29ec0a7c7b1029f048c0a7c125029f15640a7c767029f0bcc0a7c14f03a7082c0e9c1d30627093c189c7730627226c189c37906270adc189c0b100a9009e575802784aa009e2b4802795d2009e1f5802795c6009e1a480278f8a009e56c802789fe009e27c80278c22009e56b802794f6009e56e80278062009e2b680278abe009e2b3802796ce009e4cd8027807a009e0138313918a0c4e163831386260ee614383b98e3a0ee61d783b9841e1d22013caeb004f2b5c013cadd004f2b8c013c7b1004f0ee4013c203004f0694013c0270a4f00fc293c5bd0a4f0a84293c7490a4f234433940c995c2032630080c9917a03263ce80c9859e032605f80c98352032657580c98b7a032602280c986f203261b280c984ee032605880c99306032612880c981e60326064852781aa149e3638527833a1a720abc73111a1043e56b810f8a4e043e0ab810e8e932b5c3a4c03f0e9324043a4c7670e910ee657583b984160ee610783b98ea61cc212ac56904ab2ba412ac3eb04ab2b8c12ac34904ab1f1412ac4ff04ab)) (q (ReplayFast.packedGroup 6 0xd24029c0cf00a7232c029cb6700a72b74029c9b300a7150c029caeb00a71ec4029c03100a715b4029c55f00a7159c029c56f00a7014c035cae900d70d94035cae700d715a4035c15700d72b94035c39500d70b34035c71700d7009c035c30900d70fd4035cad700d70114035c52100d72b8c035c0e900d72b64035c7c500d70d24035c36100d7033c035cadd00d72d9c035c9b300d7150c035c53500d714f4035c8cb00d72bac035c2c700d71ec4035c73f00d7264c035c99700d729ec035c03700d715b4035c56700d715bc035c5b500d716ec035c0b100d709dc035c06b0243017c090c0c702430dd4090c67b024304840ebc26903af01ec302412195c20486573812194f6048657181218f620486398812191a20486185812191e20486335812186de04860eb81218d3604860ed81218346048640b8121897223b2058cae901630d94058cae7016315a4058c15701632b94058c39501630b34058c7170163009c058c30901630fd4058cad701630114058c52101632b8c058c0e901632b64058c7c501630d24058c3610163033c058cadd01632d9c058c9b30163150c058c535016314f4058cf1901632bac058c99301630b1c058c99701631ec4058c73f01632254058cc8101633864058cd89016331b4058c31f0163186c058c17d0163002c058cd0901633444058c2130163283c058cd5701631b6c058c327016329ec058ce6b01633bdc058c03701633a04058ce2d016300c4058c56d0163159c058c56f01633a94058c5b5016316ec058c0b102433624090c31f0243186c090c17d0243002c090cd0902433444090cadd0243084c090ca0f0243355c090c6db02430c9c090ce8102432b8c090c7b1024309ec090c7f9024317c4090c9810243354c090cd6d02430bb4090ca110243218c090ce3b02431b94090c48302431bcc090c26902430ac4090c84b024333d4090c5310243351c090c4a902430d44090c5d702431264090c9ff02430804090cee702433884090c5a302431b44090ce3702433a2c090c71102433a74090c75b024317a4090cf0102433c44090c5b90243111c090c0e50243215c090c5ad02433c34090cefd02433bac090c6c102433a64090ce87024339d4090ca0d024304ac090c179117102c601e80b18e6202c63fb80b1849a02c646880b1861602c657080b19abe02c644580b1804a02c66a380b1942202c630580b1918602c66a880b190c602c60b880b184a202c613680b1836202c66b380b19c7602c64c080b1800602c672280b1897202c62d880b1840202c637280b18d1602c60fd80b193fe02c637880b18b4602c64ad80b19c4202c674580b18d6a02c671b80b18dfe02c64c880b18d7602c636980b1843e02c635e80b18eb602c636080b1866e02c619680b18e2202c678080b18a9602c623d80b19dce02c619980b185e602c649a8e9480a7014c058cad701630114058c121016302c40f5c2b103d71ce40f5c4d903d70a840f5cae103d71e3c0f5c73503d707e42f64053807a014e39880538fee014e468805395c2014e33580538eca014e138805395c2014e3988053808a014e29080538bda014e02981eb83f207ae12881eb84c207ae4ac81eb832207ae13781eb894607ae0f381eb8b4e07aa138c24d04e309dc138c0bd04e3191c138c0c704e307641d54269842e09a626c826995c209a605b826984be09a603f826984e209a6134836b93121012074c36501d32b9c074cae901d315a4074c15701d32b94074c39501d30b34074ce1901d33624074c02701d30c24074c3f501d331b4074c31f01d3186c074c17d01d3002c074cd0901d33444074cadd01d3084c074ca0f01d3355c074c6db01d30c9c074cad701d30114074c52101d3264c074c99701d339ac074cef701d32bac074c03701d33a04074ce2d01d32b8c074c7b101d300c4074c56d01d3159c074c56f01d33a94074c5b501d316ec074c83b01d30374074c0e906d73b9c1b5c36b0773036c1dcc0a307731cd41dcc03d077306341dccae1077335741dcc7f907730e941dcc5fd077313641dcc6c307731c941dccd6b0773320c1dccf19077322541dccd81077326041dcca110773354c1dcc8e50773218c1dccd67077327fc1dcce3b077308b41dcc201077338841dcc4830773168c1dcce3707731bcc1dcce8b07731b441dcce9d07731c441dcc75b077317a41dccf0107733c441dcc5b90773111c1dcc0e50773215c1dcc5ad07733c341dccefd07733bac1dcc6c107733a641dcce87077339d41dcc991077303bc35a436b95d20dae571836b8ade0dae2b6836b80620dae013836b95d60dae1b2836b95ce0dae2b4836b82ae0dae572836b872a0dae166836b8a420dae184836b87ea0dae56b836b808a0dae06e836b81f20dae38b836b94f60dae3d8836b96ce0dae1dc836b86060dae022836b86120dae571836b8f620dae13b836b81da0dae04c836b8ece0dae398836b86d60fae46883eb88860fae27480c6877309341dcc735077300f41dcc649077306341dccae1077304841dcc15307730e941dcc4d907731ce41dcc72b07730a841dcc43b077304c41dcc1f90a8503a618480e987ea03a656b80e995ce03a653d80e982ee03a657080e98c0203a645e80e9835203a605180e9849a03a604b80e9813203a63b380e98cce03a617980e98e6203a60748084872b) (q (ReplayFast.packedGroup 6 0x2d9c029cae300a7157c029c02700a7014c04fcadb013f0bec04fc0b1013f15a404fcae3013f15bc04fc567013f014c04fc09f01df0a84077c00101df2ba4077c6bf01df133c077c82101df2094077cad901df1904077ca6d01df06c4077c7e701df2b84077c0bf04b102c619f80b195d202c616680b18e2e02c628b80b18c2202c656b80b1914202c602080b1928202c606780b081d31f5457240cf81ae2b7a058c8c10163248c058c0a112a5027e53d8ade80a70bfc029cb6700a7004c029c01500a7014c04fc00f0fa9021656e80858a82021621d8085870e02161b6808589da02161ac891e80a72b94029cadd00a7014c042ca49010b0004042c027010b2b6c042c56d010b157c042c567010b15bc042cae3010b2ba4042c5b5010b16ec042cb67010b15a4042c085013f014c04fca49013f000404fc027013f2b6c04fc56d013f157c04fc567013f15bc04fcae3013f2ba404fc6b1013f1afc04fc6c5013f133c04fcad7013f2b6404fc45d013f190404fc1b1013f10b404fc3d9013f1d9c04fc6d5013f10fc04fc693013f1f6430040858632021616680858e2e02161f0808587b2021648f80858ece021636a80858cd6021622e80858c46021606080858ece021615080859492021651d8085930a021634980858fb602160e6808595c2021633d80858ce202162c6808584d602165758085895e02160c4808585720216287812c80a7009c029cadb00a72b8c029c053010b212c56f405395ba014e013805395b6014e17d80538002014e2b680538abe014e2b380538ade014e571805395d2014e5b380538ad2014e042805380a6027e536809f813e02c635f80b18d8a02c626780b195b202c622e80b18c8202c621f80b1836202c63f38600813f02c404fc3d9013f10cc04f408585f60216571808595d2021656b80858d62021604280cf8162033e1ec80cf8e2e033e166809f813e2b92058c7670c55027e00a809f801e027e00987d4810b2b8c042c7b115bd014e3d88ade806f2b6401bc0a3006f093401bc05d0261009e56f80278a42009a018c56d0063159c018cae300632ba4018c2870063027c018c2b7099d009e0298027806e009e01380318ada00c62b3803195c600c65748031816200c635880318d7e00c656b803195b200c656e80318a7600c6018808582aa02160a9808581d2021606880848063014c018c56f00632b8c018c0b100632b74018c031019f15b4067cb67019f033c077cae901df1afc077cad901df1ac4077cad701df0384077c09901df0374077c69f0499033e57180cf95d2033e05880cf8d62033e63680cf863e033e30d80cf82fa033e35f80cf9906033e56c80cf95ae033e41d80cf85ea033e56e80cf8426033e50780cf9aae033e68480cf9302033e6a980cf9ada033e17680cf8016033e36d80cf9b12033e50880cf8656033e02980cf806e033e2b780cf8f3a033e36280cf81c2033e36380cf9d02033e0ab80cf9c5a033e57280cf804e033e18480cf8f62033e01880cf8ada033e2af80cf8ace033e75280cf8b6a033e2dd80cf96ce033e2b480cf807a033e06780ef95c603be57480ef816203be35f80ef95b203be56e80ef8d6203be06e8ad6819f03e4067c24d019f1cac067c587019f03b4067c437019f2b9c067ce6b019f351c067c4a9019f1d9c067ca7b019f1a1c067c9ff019f154c067c375019f3864067c22d019f2194067ce21019f1c5c067cef9019f0114067c559019f120c067c4d5019f38dc067c123019f0edc067c5ff019f07c4067c5a3019f0ab4067c809019f22e4067ce8b019f08a4067ca0d019f1bfc067c6d3019f39d4067c75b019f3a1c067c337019f1c44067c0cf01df03bc08fc6b5023f1aec08fc6bd023f047c090c5250243082c179411f94f6047e571811f8f62047e0f8811f8792047e74c811f8d82047e196811f9e02047e199811f9e321752074cadd01d31cc4074c25101d3069410140cf835e033e16782648163033c058c02701630c24058cae9016303a4058cadd0163033c058cad90163014c058c0370163055c058cae5016300c4058c56d0163159c058cae3016315a4058c84d01632b5c058c0b1023f213408fcad7023f0ac408fcadd023f14ec08fcae9023f054c08fc2cd023f1c5c08fc045023f156408fc11f0243028c090c9dd024306ac090c13f0243050415140b1807a02c605180b1859a02c657180b180a602c62b780b1819e02c656c80b18f3a02c601380b18ada02c62af80b18ace02c657480b18b6a02c62dd80b196ce02c638b80b1909a02c656b80b1909602c615880b1808a02c605881218ab2048644f8121850204860bb829a81d303a4090cadd0243014c090c53b02432b8c090c7b1024315a4090c67302430a84090c4bf024319ac090c037024315bc090cad90243055c090cae5024300c4090c56d0243159c090c0dd024303e4090c12102732b7409cc18d0ee504860518121849a048614e812184ee04860768121887604861d5812183b206b2074cad701d30c1c1fa40cf80a6033e0ab80cf95ca033e57180cf96ce033e56e80cf8a7601aa058c84d016304e456b406b95d201ae4d9854280a70d94029cae900a715a4029c15700a72b94029c39500a70b34029c02700a70c24029c3f500a72b5c029c04500a71c5c029c52100a72b8c029c0e900a72b64029c7c500a7) (ReplayFast.packedGroup 6 0x81c074c21501d31a74074c77505b1031657480c58ad2031657180c595be03163d880c5804e031656d80c59096031656e80c58a82031657280c5859a031638b80c58a76031618c80c589d2031627a80c589fe031603580c5811e031600980c5801e03162b680c58abe03162b380c58ade03165b380c5835a031613b80c581d2031613b80c58542031656d80c595be031642580c58f62031604080c5832a031612680c5832e031606e80c58372031656b80c5836a03163d580c58caa031605f80c58fda031606b80c58d260316062825e81d303a4077cad701df0374077c24d01df00f4077c307123d03a615080e995be03a63d580e98caa03a606080e98d2603a63ed8258818b09cc491409395c6024e56f80939096024e3d8809395d2024e35f809389d2024e18c809389b2024e56e80938e16024e38280938a2e024e2a180938a82024e5728093835a024e300809384ee024e3d580938102024e1b8824c80d7023c035c02700d72b6c035cae300d72b7c035c84b00d715a4035c7b100d72ba4035c44300d7004c035c00f00d7159c035c56f00d72d9c035cad900d71afc035c4e900d71364035cadd00d72b84035c0c500d70204035c06b0127009c049c08f0127004c049c0c501270204049cadf01272b8c049cae901272b6c049cad901272b74049c84b012715a4049c6bf01271364049cae101271ec4049c31901270a84049c4e90127110c049c56d0127157c049c5b5012716ec049cb670127092c049c09301d32b74074cae301d32ba4074c6bf01d315b4074c55f01d3159c074c5b501d316ec074cb6701d315a4074c0e901df2ba4077c4ff01df13d4077c54101df2b94077c2cd01df123c077c49101df1c5c077c9c10ab503a624380e8812703bc049c4f501271504049c09301e32b94078c70301e306b4078c1c901e316bc31540ef95be03be57180ef95d203be01380ef95b603be56c80ef909603be2b480ef8d7e03be26c80ef95c203be00980ef811e03be06280ef810203be3d880ef863203be15080ef8ada03be2b380ef8b6a03be2dd80ef96ce03be28b80e880d719ec035c06b01df0304077cae901df1afc077c7b101df13fc077c54101df2b94077c67f01df0b34077c24f01df1c5c077c0bd01df1eac077c24d01df2b5c077c039114101ae28b806b95d201ae35f806b80d603be28480ef95ca03be05e834481d32b74074cae901d31afc074c06b01d3150c074c50901d32b94074c43b01d326bc074c34501d32524074c61701d30ddc1cd40c5804e031656d80c595c6031656f80c59096031656c80c58ad2031657480c58d7e031626c80c595c203163d880c58632031615080c595ba031627480c5888603162b680c58abe03162b380c58ade03162da80c58b7603165b380c584b2031613080c58182031603880c5807a03160ca80c5832e031611880c5818a03a627f80e989ea03a62a080e995ca03a616680e9812603a638b80e98922248a062c027018b2b6c062cae3018b2b7c062c84b018b2b64062c569018b2ba4062c6bf018b1364062c7b1018b0c64062c2a1018b15bc062c567018b0964062c261018b01c4062c0c1018b21cc062c73f018b0a8c062c205018b0194062c02d018b0314074c25101d30014074c0e901df03c4077c22f01df1e84077c79b01df1e7c077c81901df094c077c59b01df1a4c077c57101df073c077c9a90c4103a657180e995d203a635f80e996ce03a603580e98a1203a619d8ae481272ba4049c6bf01272b7c049c7b1012713d4049c541012714d4049cae5012719fc049c2cd0127093c049c71701271adc049c767012716bc049c3dd0127166c049c26b0259023e013808f95b6023e571808f95be023e425808f8f62023e2b3808f8ade023e574808f8ad2023e044808f8122023e077808f8ace023e5b3808f8112023e049808f804e023e56d808f95be023e2b7808f8ad2023e048808f95c6023e3d8808f95ba023e299808f803a023e01e808f811e03a642580e995d203a622180e9801e03a62af80e9922603a62aa80e98ec603a653c80e981d2047e27a88ba81d31294074c30901d322ec074c54101d32b94074c0c701d30c4c074c27701d103be56c80ef8d7e03be18c80ef89b2270a074c98f1185027e18388c080630224018c08f040d004e5718013802600c63d88ade8027003c009c56900270054009cad70027004c018c0e90063027c018c031016103a657280e995c603a64188adc80632b8c018c569006319fc018cad900632ba4018c8c9006305a4018c9410063251c018c3c1006300c4074c0dd15b902c64708ade813f2b8c04fc027013f1b5456d40538a2e248a00acae3002b184400ac9b515c9004e013801395b6004e2b480138026005618c801595c6005600a80538cd6014e4258ade802b207400acadd002b20c400acae5002b0b3400ac941002b24fc3154013804e004e56d80138ace004e2b7801395c6004e57480138d7e004e3628013899e004e56c801388ba004e32080138362004e56f80139096004e30a8013887e004e3f380138542004e5708013817e0962007c027001f2b6c007cae3001f2ba4007c569001f0004007c00f0027004c00acae3002b1ec456f40138632004e362801388ba004e317801390962b7a007c2fb001f0054007c00f0027004c029cb6700a703a4029c56900a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1424042c357010903be2b480ef8abe03be2b680ef804e03be56d80ef801e03be5b380ef802a03be077811f8ace047e48f811f87c2047e01e811f86f2035628b80d5924603561b380d5809603564e380d581aa02a2078c56901e3157c078c56d01e3009c078cadb01e3003c078cb6701e32974078c01501e303bc078cae301e32ba4078c41701e31df4078c38101e312f4078caeb01e3089c078c53b01e30c1c078c51701e31934078c50901e31c5c078c37901e3247c01e40ef95c603be52e80ef95d203be20b80ef8efa03be42980ef948a03be13b80ef8e3a03be25e80ef92ba03be11380ef820a03be32680ef832603be3b3862a81930e04064caeb01931efc28f40a995d602a612880a9846a19da049c2bf0f7d003e0078093820a024e013809395b6024e2af809392ba024e3ac8ade806b2ba401ac95f0f89003e007803595ca00d656e803596ce220a009c1a300270814009c09504c5003e013800f95b6003e2b4800f95c6003e009800f95b2003e00780358ada00d62af803592ba00d656e8035806a024e29d809395d6024e04980a995c602a656c80a995d202a633f80a98f8a02a646580a9888202a63b380a98daa1712049c6e301272b8c049cae901271afc049c67f01271f14049c8cb01271104049c31901270b34049c7170127024c054ca77015311e4054c9930153265c054c93d0153278c054ca1f08ed024e18383d8806b2b8c01ac013006b2b6401ac569006b1f1401ac349006b2d9c01ac5170a11004e009803595ae00d6013803595b600d62b380358ade00d65718035812600d651d803594a600d60648035819600d601a80a9937a02a601e80a9815203be56e80e995c203a605f867a81971d9c065c6d50c5500d62b78035802600d656b8035812600d6064803594a600d651d8035885a00d6013803595b600d62b680358abe00d6571803595d200d62dd803596ce00d62b4803595be00d642580358b3600d64b58035901200d601e803595c200d61bc803584de00d613a803584d600d601a80cb90aa032e07780cb87c6032e07480cb8002032e33280cb88ba032e06580f180d619aa074cad701d310b4074c0a301d30934074c0e901e325e43a640ef95ae03be17d80ef860203be05180ef84a203be1b9890881d30de4074cad701d310b4074c0a301d30934074c74d01d300e4074c15901d30dcc074c51101d30c041b440a9952a02a657580a989b602a612680a981ba2b72049c55f0127003c049c95d01272b8c049c56901272b7c047c7b1123900d656b8035885a00d61ec803585f600d2035c91704a1004e5718013802601ae3d88ade80671c4c019cf0108f5004e57180138ad2004e013801395b6004e4298013801e004e2b680138abe004e00a80138066004e5748013804e004e56d801395c6004e429801388fe004e15080138ad2004e00780138ada004e2af801380a2004e009895c80672574019c03300d71d9c2e2403388220f1a009c5c500271d9c0c9400f95d2003e2b4800f95c6003e035800f81d2003e009800f95ae003e013800f95b6003e56f800f9096003e3d8800f95ba003e358800f8066003e047800f801e024e2b680938ace024e2da80938b76024e5b380938a2e024e28480938a86024e1a080938686024e21d809381f2024e2c080938c2e024e128809380ae231a028cadd00a32ba4028c6b100a3113c028c2cd00a31934028c43b00a32b94028c3491219004e0748013807a004e01980138ad2004e5b380138ade004e2b380138abe004e2b68013804e004e56d8013801e004e009805180d601460498051811e0146571805195be014642580518f620146574805181460146077805184a2014602880a98d6202a623f80a995ba02a615080a980ae02a616080a9887602a628b854280a303a4028c08f00a315a4028cb6700a3159c028c55f00a315b4028c02700a32b6c028c01300a32b7c028cae300a31ec4028c06b00a303bc028c25100a30dcc028c00f00a300f4028c0a300a30654028c19900a30ad4028c56f00a3024c028c84b00a316d4028c42d00a30104028c90900a3048c028c3ab00a30acc028c24d00a302a402840ef860203be206871e80a30944028c37300a301440984035812e00d61ee803587b200d6126803581a200d61288035806a049a074c55f01d315b4074c01301d301ac074c0e901df01fc077c077078d03a657180e98ada03a62af80e995d203a65b380e98ad203a656e80e981d203be05089bc81d32b5c074c6b101d30c1c074c88301d3247c074cae5018b1c5c1664033802600ce571803395d200ce06280338d6200ce077803395c600ce5748033818a00ce358803395ae00ce070803389ea00ce27f803380d600ce0478033802600ce00780338ada00ce2af80338ade00ce01e803381d200ce1288033806603c62c3824c81df2b5c077c0a101df15b4077c55f01df10b4077c41107b903a618080e982e61c7a062c06b018b023c062c027018b2b6c062cae3018b2b7c062c7b1018b004c062c00f018b15b4062c55f018b159c062cae9018b16d4062c5bb018b15a4062c319018b0a84062cadd018b1504062c53b018b2b94062c2cd018b1c5c062c0c501d310ec074c9ad01d32724074c03d01d30654074c19b01d3065c074c32101d306e4074c3ff01d302fc074c0f901d306d4074c05d01d3) (ReplayFast.packedGroup 6 0x3be06580ef8ace03be2b780ef95d203be57180ef95be03be14780ef909603be22180ef92d603be31580ef8e9e03be06380ef862603be16180ef863203be060812081af2bac06bcadf01af212c06bca7b01af18ac06bc10501af1dcc06bc24d01af028c04c40d1851a0346082809395be024e42580b0810b0c24042c569010b2b8c042c051010b2b9c042cb67010b009c042cadb010b20c4042cae5010b1844042cad7010b0374042c0cb010b01e4042c56d010b157c042c567010b15bc042cae9010b16d4042c5bb010b00f4042c24d010b09dc042c0850127024c068c61101a32b5c068c0e715bd024e56f80939096024e22180938c56024e3a780c6810b2b8c042cae7010b20c4042cae5010b1844042cad7010b0c0c042c0a9010b0104042caeb010b0374042c24d010b0c24042c517010b2ba4042c0850127039c56f408580ae021656b808582aa021605180858aa6021638b8085824e0216091808580b20216158808595be021635280858c5602163fb8085820a02163958085829202162518085886e024a03cc56900f32b8c03cc05100f32b9c03ccb6700f3009c03ccadb00f320c403ccae500f3184403ccad700f3037403cc55f00f3159c03ccae900f3021403cc76700f301e4068c03d01a3034406bc08501af1d9c06bc56901af014406bcae701af009c06bcadb01af157c06bc0e315d1034606580d1849a034613b80d195be034606b80d1909603461d580d18886034653d80d183e2034608280d18e9e034614680d18612034606880ef8cce03be06380ef92e203be4b780ef897602a2071c00101c72b8c071cadf01c7047c071c7b101c7212c071c4cf01c71d3c05840858ad20216571808580a202165738085804e021656d80859062021657280858c22021656b80858ada02162af80858ade02165748085810a038e07880e3823e038e01380e395b6038e2b480e3810a038e57180e380a2038e57380e39062038e57280e38c22038e56b80e381ba038e06580e38632038e67980e39132038e0be80e38016038e63680e3863e038e30380e39aae038e36d80e39b12038e70c80e3864e038e57480e3859a038e4cb80e39326038e43e80e39076038e71680e39cd6038e2af80e38ace038e2b780e39d4a038e12680e384f2038e01e80e3803a038e3fc80e380fe038e03980e39ae6038e33d80e3906e038e43880e39906038e68480e3883a038e43a80e39aa6038e6b680e385da038e50880e390c6038e71d80e38dca038e24180e395be038e6a380e38952038e42580e38886038e53d80e38d0e038e4ff80e39e32038e10080e39c42038e2d180e39c6e038e37b80e381c603be08280ef810203be2cd80ef90aa03be13280ef8fba03be40380ef900603be16280ef86ea03be6ae80ef821e03be27780ef910a03be74080ef95d603be77c80ef9dce03be00380ef941a03be74580ef889203ba071cae701c729ec071c77301c72bac071c17701c70dd4071c28d01c719640714139800204e657181398f6204e64258139888604e653d813989d204e612781398cb204e63e68139820a04e63ac810682431f6c33d411f8002047e571811f95be047e3d8811f9096047e221811f94f6047e274811f849e047e32c811f90aa047e2e18119820a041e17e828c81e3036c07640ef8da203be388854a81c70c2433340cb95c6032e3d88ade810b0144042cae7010b0214065ca7b15bd021657480858ade02162b6808580a20216573808596ce0216571808590620216572808581c2021607680858ad20216308808595ae021606e80858ace02162da80858b760216077808595c6021636280858d7e021607080858d8e021656b808581ba02160a980858132021603f808580e6021609480858e56021633d808581c602161ba808595d602160658085810a0932077c03d01df0934077c37901df1b14077c6bf01df0384077c6c701df0bf4077c66501df08cc077c3e701df0fbc077caeb01df0dd44fb40d585fa1992042c2fd0109032e57580cb8a76032e0d580cb8a66032e10180cb8232032e08380cb815a2bd2042c24d010b0de41194051804e014656d80518ada01462af805195c60146574805196ce01460078051948a014652e805180a2021636380858d620216362808595ae021638e8085885a02160658085813e021648b8085873a26ea028c00f00a32974028ca4500a3009c028cadb00a3157c028cae300a30144042c0cb010b021406ac0ef01ab00f406ac05101ab10b406ac0dd01ab003c06ac55f01ab159c06acb6701ab03c406ac27701ab093406ac37901ab0bec06a40f181de03c601e80f180a203c621680f1801e03c62af80f18ace03c65b380f181e2047e08f8121801e048652e8121804e048656d812195d204862b4812188862b7a08fc381023f1c7408fcaeb023f027c08fc307023f145c08fc0d5023f24dc08fc33f023f010409340cb8ece032e36a80cb8196047e082811f917e2572077c05101df0284077c411010b10b4042c56d010b157c4dd4051804e014656d80518ad2014643e80518ada01462af80518ace0146571805195d201465b3805195ae014600a805181e20146028808595ae021657480858e2e021618380ee80a3113c028c4df00a30b34028c051010b10ec042c349010b2b94042c185010b2724042c541010b018c042c383010b)) (q (ReplayFast.packedGroup 6 0x2b9c02dc02700b72b6c02dc56900b72b8c02dcae900b7014402dcad900b71afc02dc7b100b70c6402dc2a100b72b7402dc84b00b713a402dc08500b700f402dc83700b72b8402dc56d00b7157c02dcb6700b7035c02dc0c100b7092c02dc0bd00b7016c030cae900c31afc030c03500c30b34030c6b700c31c5c064405b95ca016e2a0805b868a016e151805b840a016e02d806180c2025604a80cb8196094206bcae701af2b8c06bcae901af014406bcad901af1afc06bc56d01af157c06bc56701af15a406bc59101af2b9406bc2cd01af1c5c06bc30707c1035657580d58a7603560d780d0814f2b74053caeb014f14ec053c1af014f0eb4053c297014f0d4c053c205014f029c33640d1875a034610280d1805a20aa007c085001f0144007cad9001f157c007cae3001f2d9c007c569001f1f14007c349001f003c068c9c700a5032e443824c81931d9c1ee401595c6005657480158d7e005656f80158f62005618c801590e6005656e80159096005627480158e7e00562a48015906e0056418801594f6005600a80c995ca032656b80c98f8a03264d980c9806a032616680c9827203261a480c984ee032616180c98cb2032642a80c98e2e032612680c98182032645f80c98d2e032608280c98efe03263c280c98072032639680c99036032634880c98a2e03261c480c984da032625180c9944e1a32042c027010b2b6c042c569010b2b8c042cae9010b0144042cad9010b1afc042c837010b2b84042c56d010b157c042c567010b15bc042cadf010b1ec4042c84b010b110c042c319010b13a4042cadd010b0a84042c0c9010b01fc042c273010b01c4042c077010b19c4042caeb010b0214065cae9019726bc065ca930197088c1e340858b2202165728085806a021616680858e2e02161ee808594f60212064cae1019302dc33d40858cb20a3a01ec027007b2b6c01ec569007b2b8c01ecae9007b014401ecad9007b1afc01ec837007b159c01ec56f007b00f4042cadf010b2b84042cae3010b1ec4042c319010b2b74042c2a1010b06a4344405180a22b72020cad700830104042c155024501e648789fe80a3014403ccae700f315a403cc02700f32b6c03cc0c900f3157c03ccae900f3047c03ccae900f32b8c03cc05100f32b9c03cc83100f32b9403cc08500f315a403cc0c900f31d9c03cc07901971844065cad701970374065c56d0197159c065c0f90197032c068c0cf01a309e4068c1ad01a3196456f40cf8876033e4d68404819715b4065c56f01970934065c0f90197028c32340c9810a032603c80c98ad2032657180c980a2032657380c996ce032641880c995ca03262b680c98ace032657480c98b6a03262dd80c98d8e032607080c98d7e032636280c98196032606880c98192033e04280cf8ece033e2b480cf95c6033e02880cf95ce033e5b380cf804e033e56d80cf9062033e57280cf8c22033e57480cf81c2033e56b80cf81a2033e0a980cf8252033e06580cf8d8a033e35f80cf8d8e033e03c80cf81ba033e2b680cf8abe033e2b380cf8ade033e2da80cf8b76033e05a80cf9336033e06780d581b2035621d80d5886e035613c80d58156035644e80d59276035606380d595d603560d586c881931a74064ca9701931d9c064c61101932b5c064c153019304a4064cae9019302d4064c99b01930364064c437019302ac064c0c901ab185456f40d18196034604280d18ad2034602880d195ce03465b380d1804e034656d80d18ada03462af80d18ade034601e80d195c6034657480d181c203463b380d19062034657280d18c22034656b80d181ba034606880d58ece035606e80ce81a303b4068c24d01a30de406a40cf8f7a033e36280cf81c2033e36380cf81da033e12680cf8002033e18a80cf899e033e22e80cf95d6033e0bb80cf82322032065cae901972b8c065c08501971d9c065c079019715a4065c05101972b9c065cb670197009c065cadb019720c4065cae501971844065cad701970374065c56d0197157c065c567019715bc065cae10197025c065c0cf01970934065c0010197032c068c4cf01a3034406bcae301af2b6c06bc83101af2b9406bc61101af2ba406bc4cf01af09e406bc0d701c712b4071c1b10c01035e56b80d795c2035e04b80d786f2035e06e80d7849a035e08280d7859e035e57180d795d2035e35f80d781c2035e28b80d785fa035e25280d78cca035e46080d7819a035e1b980d78252035e15880d795be035e34d80d793d6035e12880d780ae04c2068c10701a312b4068c1b10c01033e57080cf859e033e2b380cf8ade033e01e80cf83520952042c569010b0144042cae7010b009c042cadb010b157c042cae9010b038c04240cb95d2032e3e180cb8f82032e3de80cb899e032e48d80cb835a032e0fa8ae0810b009c042cadb010b2b8c042c0cf010b2b8c042c051010b2b9c042c027010b2b6c042c0cb010b157c042c0d1010b15a4042cae3010b0144042cae7010b009c042cadb010b20c4042cae5010b1844042cad7010b0374042c0cb010b15b4042c56f010b021406bc0d701df15a4077cae301df0144077cae701df20c4077cae501df1844077cad701df01e4077c56d01df03bc078c0e715bd03be2b480ef95c603be02880ef95ce03be01380ef95b603be41880ef95ca03be04280ef8612) (q (ReplayFast.packedGroup 6 0xb1657582c58a761422160cf0105831c4c4d041218d1e0486571812195be0486472812182421e9a15cce190573388415cce370573135415cc9e905730d7c02d42b79a120ade11182b78d1e0ade6ab82b792e60ade44582b79aa60ade41b87a6856b2e3431d42b38e2e05e2068cadd01a32bac068c1af01a314ec068c0b701a10a8e57382a39cda0a8e209873281f715a407dcae301f70c6407dc6bf15d1007e294801f81f6007e00f819c853f038431f426f84de1a6a14dc9c712fd000e2fe800383f6000e570800380060a6e4a8825083872b740e1c20503872c54103407b95c601ee3d9807b90c2070a037c06f00f701ec12d41338ffa04ce4d58218821b0e8c57540ab81560436086813382662bd209cc1390537069412842958e3a25fa143c38110850a061d98a6281f714a407d427b8aa209ee2bf875684eb2bac13ac45704eb14ec13ac81104eb2b6413ac52304eb02a413ac37304e7015c09842718af61dba135c5190cdd09a629a82698a7e2bd2133cae504cf10e4133c31711690996575826588ae0f0a130c26104cb2ad457141b983722212130c26104cb0574132c1511235098e304892284c31b1c571425f9526097e411825f97222982095ca0d025704ac12fc8fb1c85096629e85d280a339d4028425585c209563a582558b962a1a08cc63f0233125408cc64f0233038408cc717033903ee12880fb846a046207ac0f501f703ec1ec424f86f20322125c53b049711ac2854233836224420abcae702af2b5c0abc6b102af26640abc84d02af197c0abc1570c190026514800884631464294419d95ae06761b9819d833a0942004c9b9001108be56e822f8a76219a116c31b045b22dc203422b808e0dea0dbc3410e85064656d8191832206de10581e6836b0c5c0da41758ce605d656e8175854205d603182a282df05d40b7c16f036f20ec0dbc1b715b108a638482299176126a111c2e30447346c111c17d04472264111ccf5044733cc111cb3b1a390886573822195ae088621689a2842b146c5114211808e0b6a104c83308e507d60fa82948407261c56b41f58652243a03cc32900f105e644e8ae882d705e40b540958daa0252057c0af15b907c629d88fc83d7152457141db853e2b620ecc42915c5075e19d82d6830f10c40c3411182222ba204bc3bb012d026606d8098839f02844de41cd854226320e4c52f0e19070e23a8ae2802f006c00bc017043106e601081b9803a08620dac59f0801066e150819b90de09620ccc45915b1065e57581978b3e148a0cac2cf032b239c3b2418f8af6063e2cb880e830b16740c2c58f042105ce2b8838a82b319441104157838608aa0a7c5170095052e28b8508828318a4571413f8f0204fe3c1867c8273081409cc02d125104a61a481298a2e1412093c34912c9048e571812188ba18a208fcaeb023f132408fcb39098901fe02b820880db01dc036c06d04b501ce03f807380e6096a08cc30512cd0426572810991520426329810991f60d9a083c7b1020f29e453440f98ece03e605080f9846a0ae2078c48f01e30644078c48b01e31c7c078c91f00cd03be0a986ca81db0bfc24f40e39c42038e0848050805b0814016c02d0545035e57480d78d7e035e4d980f280ab247c02ac05507c1035657180d5956a03563d880d5888618a2065cab501971d5c065cba71101029e0538ae88193145c064c45f0a09025e04e8096814f2ad430840958ece22fa042cad9010b10e40a34061972a01863f2859a80b7145c4ab40538a5e2b8a028ce8d00a31bfc028c6d100a31c44028c5cf00a30394028c6cd00a316e4028cf1100a33c04028c5e900a31d6c028c4131d3900f63dd8ade805f10ec3254029863600a645b8402804f1ea4013ca9514c9005656c801582b2005621b814a801f009c007cadb001f15a4007cae3001f2ba4007c051001f2b64007c6bf001f20dc007cae1001f159c007c56f001f2d9c007cadd001f0054007c67b001f00bc007c569001f2b8c007c027001f2b6c007c051001f2b64007cadf001f2ba4007c6bf001f212c007c4e9001f2b74007c56f001f159c007c837001f0054007c67b001f0304007c029001f2b9c007c7b1001f0c64007c2a1001f18cc007caeb001f0b34007c717001d00be572802f8a8200be0a7802f8a2e1422014cae9005320c4014c2c3005300d45724015804e005656d80158ad20056571801595d20056028801595b2005635f801595be00563d88015863200561508015810a005601e8015906e005657080158abe00562b380158ade00565b380158052005636f8015935e00561a480158a9e005638b8015814e005600a802f914e00be0298ae68053009c014cadb005315a4014cae300532ba4014c05100532b64014c6bf00532b7c014c7b100530c64014c2a100532b74014c085005320dc014cae10053159c014cb6700530354014c02700532b6c014c56900532b8c014cae900530144014cad900531afc014cadf00531ec4014c31900530a84014cadd00530214014c03d005320dc014cae10053157c014c567005315bc014c5b5005316ec014cb6700530054014cae70053016c014c2150053102c014c40d005300a4017c1a3005f0e74017c18f005f1c5c017c00f092500a656e8029840e00a6102802989fe00a627a80298a6a00a61338029805e00a601481a080b7) (ReplayFast.packedGroup 6 0xe63d9803995be00e66a380399cda00e616c80399e8600e6773803995c600e655a803995ba00e656d80398a2e00e6162803994ea00e6538803983d600e64508039808e00e6183803980b600e62a880399e3200e635f8039906e00e66af8039863200e64398039909600e667980399a1200e611180399aaa00e66c480399c3200e620980398f9600e63b3803980d200e67528039807207d656b81f598d607d620f81f5845607d60fa8227863e089e4ca82278df2089e38c82278e36089e37782279d02089e34782278646089e2778227892a089e2f282278f56089e6a88227896e089e4af822785b6089e6b3822795ca089e7178227844e0ade1cc82b793de0ade42182e883eb3a940facee703eb2b8c0facab503eb2b6c0facf1903eb1afc0fac83703eb357c0fac31903eb21cc0fac84b03eb33cc0facd8903eb1b5c0facd0903eb088c0facd5503eb1b6c0fac32703eb2b5c0facc6b03eb107c0fac22b03eb21ec0fac31f03eb26540fac6f903eb1bbc0fac6fb03eb0adc0fac4ef03eb1eac0facc8103eb28440fac1f505e71744179c86305e73884179c4d505e738f4179c5a305e71b94179ce8b05e7120c179ce9d05e71bfc179c5f305e706b442e42b990862baa131c45715d500e645080398a2e00e601c82638142098a0f5cae303d72ad40f5cadb03d73c640f5c6bf03d720dc0f5cd5f03d70c640f5c87303d7212c0f5ccf303d738640f5cd8903d71b5c0f5cd0903d7088c0f5cd5503d71b6c0f5c32703d72b740f5c71703d710b40f5c85903d73a940f5c2cd03d71e540f5cad703d731ac0f5c9a903d726bc0f5c70b03d71be40f5cae503d738bc0f5c87b03d70c7c0f5c4ef03d73a040f5cc8103d7119c0f5c39903d7220c0f5c2b703d707d40f5c5d103d718640f5c6ed03d7115c0f5ca1103d738840f5c39103d717940f5c48303d73bdc0f5c86303d7135440041dd858e077657381dd85b2077656e81dd95be077657181dd8d7e077655a81dd8f66077629081dd8572077618c81dd83d6077642581dd858a07763c481dd860e077648581dd83ba0bce38b82f390b20bce37c867483bb15440eec52103bb2b9c0eec8a103bb0bcc0ee42b9858e0ae657382b985b20ae656e82b984260ae670c82b99b120ae66a382b98dae0ae668482b984460ae66aa82b98db60ae619382b995be0ae63d982b995c60ae655a82b98d7e0ae673682b98e7e0ae667a82b991320ae668882b9941e0ae64ed82b994220ae643182b9860e0ae648582b995ae0ae663582b9909a0ae618f82b98ce60ae63d382b990e60ae625482b993fe0ae671082b99c7a0ae637282b989060ae6182823683bb07742814237956a08de3d9823794c608de53a823794c208de11b82b995ce0ae63af82b99c320ae671082b989aa0ae67a182b99cda0ae635f82b99e320ae60f882b995d60ae677b82b984be0ae674082b988260ae615c831585e60c5638b83159d4a0c561668315821627a215ccae70573104c15cc1f105733bdc15ccaeb05733c6415cce6d0573237415ccae5057338b415cc9b305730acc15ccea505710bce57382f3860e0bca182c307060b242c182cad7060b2134182c6bf060b2ad4182c465060b02e4182c8dd060b2bac182cae5060b0e04182c9b3060b0acc182c7ab060b1954182c30511410c0e4bf830385360c0e232830381722baa043c08715b90b5e19d82d785ae2b9217ecadb05fb2b7c17ec7b305fb076417ecad705fb0c1c48542f3836e0bce3e582f380d21822043c2fd010f0bcc043c0870607115c57542fd86162b92100ce3702572834095c12b1c89021e163808795ce021e179808788ca021e56f808795c6021e55a808785b2021e12f80878826021e74080878f66021e4d98087810e080678c82019e86080673682019a8e08066c482019c32080622b82019dee080617e82019dce08061008303956a19fa100c20106071184181cae706070c1c181cae306071afc181cab5060709dc181c37906070934181c85906071584181c8a106071d0c181c03906071f2c181cadb06072b5c181c76706070c64181c84b06070c143d5420185b6080656d820199ea080668482018426080644c82018446080668882019aaa08065078201861608064ed82019aa2080671682019422080643182019d4a080671d82019a8e080636b820195be08065718201956a08066c482019c32080616d820185da0806684820184020c0e111830389060c0e6aa830386061b9a185c33b09550c16377822a86071b6c19342fd95be0bf657182fd956a0a6a179cae305e72ad4179c4c305e71504179cae505e70b5c179c5170a090bb66a382ed95be0bb66b382ed8d0e0bb66af82e387521e9a100c6f304031b44100ce3b04033864100c20105c7168c171c9e905c73a2c171ce9d05c71d6c171c5e905c71f1c171cf0905c73c2c171ca1b05c713cc171c4f105c72874171c88505c72834171ce3705c73884171c9ff05c735f4001c9cd00050b6e4238ae285b308ec16cc23d05b30de416cc56f01910b1e57182c7956a0b1e16382d995ca0b6616b82d985b20b6e57182db956a0b6e16382db95ca0b6e4d982db8d7e0b6e56f82db95c60b6e3b882db95d60b6e3c682db88ca0b6e56e82db8a760b6e28b854285b315bc06442d786921f12163cae3058f20c456e42c594c60b1628e82c588ca)))) (q (q (ReplayFast.packedGroup 6 0x8ce5d48233952a08ce424823384662b72137ca5304df28ec137cadd04df04a4137ca9304df2a54137cae104df1624137cae504df2b64137c2cf04df02fc137cba904df2a3c137ca8904df15ec137cadf04df1d3c137c84904df212c137c2a304df06c4137c9f104df27d4137c25b04df09bc142c815050b0a74142c43b050b14ac142c657050b265c142c37d050b23e42c5416382c60a1654a828594960a16529828594760a16547828595be0a163a7828590960a16315828583a20a1615182858c5e0a1616f828583fe0a163348285894e1a9a141c0dd15b107be56e81ef801e07be54a81ef871207be56c81ef94a607be51d81ef975207be07081ef8a3207be22f81ef8a1607be13c81ef95c207be06e81ef855e07be14181ef808a07be1ad81ef922207be35581ef836207be0f7828595be0a163b3828590920a121c5c27907172b841c5cad9071702fc1c5c77b07172b6c1c5cadd071714641c5c2cf0717003c1c5c45f0717142c1c5c015071714fc1c5c535071703741c5c2af071701141c5c35b071715e42bb43898d7e2ba21c3c00f070f14bc3b8438385420c621bbc3490c890dc65738371876622ca1b7ce81054907060e085d286db084c56e410b82160db62ec8a0c86d7003c1684033865a00ca0f1cadd03c7018c0f1c54503c50ad615a863c865f2b8c197c6b109ad0a2e1d0828b97520cba013c551004f15fc013c381004d069e57581a7834e0a2e269828a86d3025c2ab415b9932056e64b815b8be2056e0ad892e86cf0c1c1b3c51706cf115c1b3c82906cf0ebc1b3c33d12a90d9656f836590be1662160c5e905810d8e28c8514860b2b5c182c6b106090d862bd83618ace29821afc5690a9d033657080cd95d6033623580cc868b0b3c1a242c7858e0d7e5b3811c86b310ec1acc9b313a9004e56e801380262b82066cadd019b2bac066c297019b0e9c066c0cd00e10c3e4e3808e823f2bac08fc30f023f134408f42f78dca0bde37582f792ea38ea00dcae700370bdc00d4323863e0c8a089c11302610d5e35884f686a3148428441e395ba078e0d788e88237218c08dc6ed023738ec08dc4830b6d008638f802195ce008656d80218036008639e80218236078a00dc0210037006c1a8c8b315cd078e56d81e3923e078e1ec81e38e62078e08b81e2868b138c46f432995ce0ca6096871e86430d04178425384a60c86482805a856f29e415bc59f056f2bac15bc9c7056d0c56016831590560812182c9b715ad0c0e6b58d8085fb2ba417ecab504350576574815d956a0576053815d82ba086a17dc3b312f504ce477813285e70bec3c542e98cbe1ba216ccae905b31c5c2a742c78a820b1e19d8636858b2ba439040c181820b1605b82c58c4a2b8215bc57b056f165c53441e1820a078209ccae902732ad436f407195c201c60d78071805a01c631980718ce201c603881388383070432b42a395be0a8e3d8859a84c71194131c84304c5055e56f815795ce055e53d8156846f2b6c11bc52d046d07ee4a881fb8bea07ea11bc23715b5099e5738267873a0f1a11bc747046f1cf411bc39d046f010c0f442278a7a142a0b3cad902cf015c0b342198be208663fe82198b060862101c42d040701143974173932a05ca0fac7670c0507c628b81f18a8214320efc36703bf10bc0ef41eb8456080a0e1c0a5038702340e141df86c6077e02381df8bd619d20b9c99d02e507761c0825e83531d6c0d4c6c103530cdc370415d8692099a015c2a100572b74015c057005700ac0aec62d02bb279c2fc4151801e092a090cae1024306a4488408795ce021e2a88087860e1f2a01ccae300732ad401cc2d70073386401ccd890073351c01cc6d700730b1c01ccae700730b6401ccd090073088c01ccd5500731b6c01cc32700732b7c01cc7b300732b8c01ccab500731afc01ccadd00733d0c01cce6d00731cfc01cc039010f0574043c163010f05a4043c2db010f2b6c043ccf5010f0bf4043c213010f2264043c303010f077c043cd11010f3c64043cee7010f2984043ca63010f283c043c307010f07c4043ca75010f276c043c90b010f2bac043cef7010f2844043cad7010f31ac043c425010f210c043ca8f010f218c043c31f010f357c043ce81010f0484043c413010f27fc043ce21010f1354043ce3d010f1b94043c483010f3a94043c2a3010f27a4043c895010f042c043c995059900e670c80399b1200e66a380398dae00e6163803995ce00e616c80399a1200e611180399aaa00e636d8039864e00e656e80399cda00e63d9803995c600e655a80398d7e00e656f80398e7e00e601c808782a2021e330808795b6021e67a80878426021e44c80879a22021e5078087860e021e4ed80879216021e508808795ae021e635808790c6021e4268087863e021e33980878f4e021e43980878952021e4ff80879c42021e71e80878dca021e2418087846e021e232808791ba021e01a8ae480730b6401ccadf00731ecc01ccae300732ad401cc6bf00732b7401cc0870073077401ccadb00730c6401cc8370073212c01cc2a1007300e40f5ca7903d725fc0f5c29b03d71d640f5ca6703d70b140f5c46503d72bac0f5c59b03d715ec0f5c4f503d706bc0f5c22f03d70d4c0f5c53303d700b40f5c0a503d709440f5c96b03d702dc12d403983ba00e6163803995ce) (ReplayFast.packedGroup 6 0x213c09e431f865a151a189cad906270b3c466430395ca0c0e18b84dc85f32b8417cc7450d4908161028ae285ef09e4445420588ba0cba0d2cadd034b08140d2c39b034b069417bc05707390bd657482f5935a18fa033cae300cf1afc26c40498092019e414806685e3359c20a41d383a62baa09ec13d05e31684178cd0903150b8e13482e3940a0b8e1b68cf2844309bc110c27904431b6c110c1a304410b8613782e184f20b8636d82e19116088208cc11915d10b7e0f782f485ab394c2d142c99ca61aa215fce530de10ad672886a88567219417b42ab90ca38f2144c86305ed0a166bf82f8850735fc4ff42238446355a005c223001505f60be8d5484f305f46ab426f82fa002a136c8750d0d09a643a8d5284b70c7c31c4241863e186a09ec13d0c7108e619d8366804b13ec012c609004b00941cd407180e22b720f8c33b03e108ce29782b283af0d5c57140c1816a0302043ca7b010d03be0778ad6830f15ec11c41799b1205e618f81798c3605e60be81798d1e05e60c38179855605e6508817982f2075a0cfce19033d05e6684817995ba05e656c8179990605e641d898082c736240b1cd0902c7088c0b1cae102c735740b1c16302f30ea40bcc2ab02f31a3c0bc420d9a120836111820d853208360c3820d9b120836155820d94220836106823385c6075a110ca11055505e60bc8a10841b355c44541fb86f2224a0f7c13d0c35075e6ab81d79aa625ca0cfcd89033f0c9c0cfc19f03af342411141d3835e0a220d1cae1034735740d1c5fd0605005e4e68017802e068e47781fa833f002c0cfc6db033f351c6aa41878016061e6ab86da82f3355c0bccd6b0fe1058e6ae816395c2058e00581638dba058e36d81638bfa058e6a48d54829b0ad456d410f9c5a043e71b810a81d32d8c074c0e90c1103b617080ed844203b62e589a481d30c1c178400d801a03a656c80e98d7e2ba2049cadb01270634049c921012721040f3408f811e2b9a048c19106e50036006809181222b5a047c40d08f9020e15f808385aa0ca200dc6c103a50036047800d95ce00361d9800d801e003600d800d95d2003656e800d81ba003656f800d801a020e56e808381ba020e047808395ce020e57480838d8a020e36380838702020e35f8083956a020e21680838766020e00780838036020e3de80838126020e07080838ec6020e26780838002020e2aa8083821e020e2a880838eda020e1c280838eea020e4ae8083813a020e1e7808388be020e28b8083849a020e4148083810603a61b880e986e603a62bb80e980ae03a61f480e987e20532006cadb001b1484006c045001b061c006c20d001b03a4006c0bb001b0034076c09d01db15cc076c56501db0f1c076c40f01db102c076c269098503a629080e9801e03a604980e98aae03a60eb80e995ca03a607480ed86f21412074c6c501d31b1c074c38101d32ad4074c7bd01d309e4074c31301d31554074c10f01d30c24074c551026902463588ae8811f023c048c6c515d1023e00d808f95be023e574808f8d8e21aa00dcadd00372ba400dc09300371b1400dc6c700370e0400dc0910037024c00dc6c700371b1400dc3810037006c047c08f01d32b84074c12101d31ac4074cad701d3025c074c0dd0499024657380918c2a2b7a047cae1011f165c047c6c7011f2ad4047c00f011f0004047c3bd011f11c4047c441011f15dc047c55114d9006e358801b95ae006e363801b8d8a006e1c0801b8d7e006e570801b859e006e05f801b8b2e006e049801b81c2006e2b9801b8aca006e2ba801b95be006e30a801b95ce006e0b1801b8036023e17f808f81d2023e363808f8d8a023e1c0808f95be023e30a808f95ce023e55a808f95c2023e475808f8346023e12d808f8122023e076808e82c72b840b1c6b102c72b5c0b1c0dd0e8903a605f80e986e603a624480e980ae0dc2061cad90187018c16440938126030e56b80c38d622ba2049c093018707bc061c3890187038404cca9501332b6404cc0990187030c074c12115b9030e1ad80c385062b7204cca9501332a4c04cc57b013327dc56e409382c6024e1c4809395b2024e525809394a6024e21d80938872024e574809395ca024e2678093911a024e189809382f2024e30f80938612024e04c80938766024e2b18093877e024e5738093833e024e49d8093820a024e47a80938126030e1bc826e81330e2404ccad901332ba404cc163013310e404ccae501330c4c04cc3090133292c04cc88d0133187c04cc43b013305e404cc4cf013322bc04cc1ef01332b7c04cca9501332b8404cca53013328ec04ccba901332a3c04cca89013315ec04cc0e101330264061ca950187048456e4099850a026604b80998132030e06180e995ce03a63b380e9902603a64cb80e98a2e03a656e80e981d208ce45e82338466090656f82418b1609061368241851e0906120835c8467195c119ca27046708cc1be428587120a1656c828595d20a160b18285899e0a160008285849a0a1606e8adc84df1e2c56d4233908a08ce40a869683df2ba40f7c16303df2a540f7cae103df0e240f7c4cf03df00040f7c74503df2b740f7c0dd15b1058e0708163952a058e1c4816395b2058e0f7816395b6058e2bd81638716058e007816388be058e57481638d62058e0b1823384de08ce2ba823395be)) (q (ReplayFast.packedGroup 6 0x764008c78900230f4c008ca3b00232914008c68100232364008c8e3092900160d980058d6200164268005822e00163b3800583b200160c080058062001600880058aa200163158005820a00163c38005813e0012018c04900630a84018c065006312cc018caeb00630a6c018c06500630a84018c4b300632bac018c20700630e6c018c84d0063045c018cae700631ac4018c96d00632b9c018c307006314b4018c2a100630194018c23f006300c4021c307008714b4021c76700870a84021c0650087010c025c04b009f0d74027c4fd009f013c046c135011b0de4046c05f025900c61ce803180620236046849a825b04c4096c09d025b1bd41bd411795ce045e08b812d8e7a113208bc049022f021c08bc2a1022f019408bc4b3022f2bac28e40eb9c5a03ae57280eb841a03ae14c80eb99ea03ae74080eb9b1203ae57380eb882603ae73680eb842603ae68480eb9dce03ae22680eb846e03ae2c280eb9a8e03ae0e880eb882203ae20580eb825a03ae1e680eb9aa203ae45180eb925e03ae15680eb85da03ae37680eb98d603ae49880eb890603ae19180eb83e603ae37980eb940603ae09b80eb92b603ae74580eb9c4603ae08780eb9d3a03ae1b782b8800b1d9c002c1ff000b19f4002c37b000b2654002c1bf000b1bd4002c1d5000b0f54002c2dd000b0014075c63101d71cc4075c44501d701d439b409f822e14c2024cae70093012404fc57f00232b9c008c73d002306cc008c1ff00231ac4008c84d00230f74008c3e10023004404fc767013f0c0404fc67d013f0dec04fc731013f265404fc1bf013f1bd404fc1d5013f058404fc737013f1cec04fc1d9013f172404fc18105b90126024809f8d62027e426809f876e027e3b3809f8542027e032809f8736027e29e809f8966027e575809f840e027e0d8809f8896027e572809f8a42027e4e3809f82da027e44b809f820a027e3ac809f9712027e46b809f83ce027e115809f837e25a2024c52100932b9c024c6b100930a84024c84d00930c1c024c57f00930edc024c45f009308fc024c775009303ac024c91f0093027c024c767009312c4024c04905230de4148c0430523017c148c09d052301a4148c059052325dc148c37b05231bd404d41b380ca06ce15081b38d6206ce0ec81b3877206ce57581b3852206ce14d81b380ca06ce15081b383b206ce35881b3877206ce57581b3852206ce42681b383660eee3b383b685231484148cae705231ac4148c84d05230c1c148c14905230a441ddc4650777117c1ddc153077704141ddc78707771ca41ddc39d077722941ddc60b15c10a46290829195ce0a46426829182a60a463c3829087732b9c1dcc2a1077312cc1dcc73d07730c1c0a443b795ce0ede18383b78afe0f62148cae705232134148c3070523054c148c14905230414148c41105231034148c73d05231ca4148c3d105230944148c08d040d054e34981538546054e3b38384829321340a4c23f02930a440a4c5510d2d02ce56c80b3816605260a9814883c32b7c0f0ca8103c306cc0f0c28f03c3078434a4375801e0dd622f8375825218fa162c43b05890c266b3828285d33a2c174c6f705d33a74174c6d105831d6c16042b9866a0ae62f982c0851b1194146c457057109566c4825595ba095656d82558426095614c8255940a09561768282847f0f8411fc71f047f0f6c11fcad7047f1d9c11fc42f047f213433e4189801a14720b4cadb02d314640c841658692059621d863e82bf0d240afc7170c99055e33d8adc8243249418f410d909a0ba2076c45f03e1031e2b4863e813320bc04cc82d0c7d00d655a8066800f0c8c003ca03000f256c003ce2d000f2b94003c9d7000f056c003400195c60006063800195ca000656e800188be00060078001855e000656f80018f6200060b4800182be00065748001801a00064648001956a000631f8001887600060b28001806a000656c800193a20006007800180020266168809995ce02660ab80998c2a02664358099813203b609080a2818f2ba4063cae1018f2a54063cae3018f2ad4063c0c701db0c3c56f40c795ca031e0af80c782ca031e0b480c795d2031e06380ed861203b657080ed95c603b61ba80ed801a03b655a80ed859a03b649c80ed8aa203b638b80ed95ce03b61d980ed923e03b63e580ed919203b62ee80ed8f7a03b61db80ed952a03b64e880ed915e03b600780ed88be03b63b380ed927203b611f80ed8aa203b618480ed8a2e03b614680ed844e03b625280ed820a03b608680ed8b2603b650c80ed831203b6076825584aa0ee640283b9909a1a4a1dbcadd076f14ec1dbc46b076f003c26143af885a021a0d5c1ab01170ed449540898116022604481e4875714bc31f43a98a120ea65b38506874711941d1c9c70747184c26143958a76132a1c8ce81043d0afe17782bf87160afa16ac13705ab0b541c5c9751c6d0e26722838987320e264698ae482732ba409cc6bf0271068628b81a180b606860d083898e2e25321bec24d06fb182409a414b88ae052e29c814b8676052a1b6c0d105cd0d9e08283678eb20d9e2bf895c84e72b64139c15504e50d5e23288dc865f1c3c197ca63065f1ecc3ce425b84b60cbe2d0832f9a120c8a141cd4705072b7c141c93105070a0c197c5fd065f357c50141e185620782194ca0f0653) (q (ReplayFast.packedGroup 6 0x40e57381038826040e736810395b6040e6c481038a3a040e538810394ea040e1668103932a040e7528103896a040e31f81039c32040e7408103848a040e46a8103864e040e27781039c8a040e50281038dda040e4b981038906040e50881038de6040e4a581038da2040e09b81039d16040e74e81038eb6040e19c81038bd2040e36081038f8e040e1b781039e12040e7858103912a040e50681039436040e278810390d2040e71b81038006040e6af8a0081db008c45040eb8876125206cc5170a0901be55a806e81ab386406acc8301ab2b6406accf301ab2b6c06aca0d01ab04ac06ace4301ab391406ac15b01ab1abc06ac39f01ab23ec099408d9c320236641808d827a02360468ad8813729e44c5408d85aa023609b808d9c4202360ad808d84d20af2044c46b0bbd01be007806f80d201be573806f876601be002806f95b601be02c806f81da01be28b806f95c201be337806f95d601be000806f88be01be3ae806f86ce01be358806f909a01be25e806f8f5601be0af806f8fb6054a034c6b100d32ad410d400580d20016002806f8e0e01be55a806f8d620b62002c069000b1ac4002c00500df2664037c08900df197c037c2a100df2134037c06500df01bc046c305011b05ec046c2dd011b18c4046c2a7011b0844046c789011b023404dc83101372b9404dc8c901a90236002808d8d62023655a821a80d32ad4034c00500d301a4046c707107d02260df8089837a0432034c09b00d30d24034cad900d31484034c84d00d30014034c65f00d30224034c6b100d30a84034c06500d301a4046c005011b1ac4162406980d20236105808d811a0972034c00500d32664034c6b100d30a84034c06500d3112c034c06915c9023605a808d93aa02360468146813f14ec47f409b800a026e35882fc811b05841bf4089808a02260238304809f18b41bc40058d620016426800580ca00165738005956a00160278005800a0226216808990b20226217808982be022621d80898e0e022616680898c9a0226186808995b2022657280898306022639880898bf6022605a80898c6202262df8089854e02260ec808982c2022633a8089837a02263c48210800b2b9c002c00501132ad4044c2a101130194040c3b101030ed4040c3b301030204044c3b50113115c044c62d01130de405c408195d6020614d80818a3a02062a8804a809f2b9c027c005009f0ecc027cab5009f1ac4027c2a1009f0194027c4b3009f2bac027c29b009f1474027c551009f013c040c42f01030b34040c44b15c9013e1d8804f876a012e183804b836e0df2002cab5000b1484002c00500972b9c025cb470097013c025c20b009710bc025c6b100972134025c06500970204025cae1009721bc025cad900970224025c3490097012c046c3030599012e575804b859a012e025896c81130014044c42f01131ac43264081800a020621780818d62020604080898a82022657282cc81031ac4040c005010310bc040cae70103013c040c73d0103109c040c42b01030614040c64d01030d24040c0810113003c044c2a101130194044c3ad01132bac044c20b01130b34044cae501130a4c044c33d011302dc044c59101130d5c4214081800a020621780818d6202063268081810202262a0808995ca0b32040c3490c6d01be081811280d32ad4166405988be016615782d080972b94025cad9009710e4025c04b15cd013e150804f80ca013e55a804f800a013e217804f8d62013e225804f95ca0b32025c96300970c34025c26700970944025c9c5009701d42e34049837a0dea002cab50009010e4e3810680632b84018c0b7006325ac018c06f01b1009e46b869280431e4c010cb670a1100465738011860e00462bf83e0800b2b9c002c00500231cf4008c84d00230194008c307002320d4008c3e100231544008c57f00230044010caeb12d900461508011875a004657085da800b0a84002c065000b12cc002caeb000b0044002c29b000b0044002cf43000b0a84002c065000b0e6c002c535000b14fc002c4b3000b3bdc002caeb000b112c002c521000b0014010c047004305ec010cae700433424010c84d00430c1c010c1d900431e24010cd8900430a64010c8d70043088c010c1530043351c010c9db00432844010c021004f1d9c013c655004f1f24013c7cb004f0a1c013c02700632b84018cd5f00633c64075402183b200866c48021800a00863c480218532008668480218446008602380218a4200866a3802193b600865088021909a008657380218022008646b802182a600860ff8021854200860328021840e00860f28021810200860448021841a008667a8021860e00867a180218736008625980219dee0086575802188960086716802195ca0086736802187a600862a88021870a008653a80218eea008648f8021804200c6499803198d600c63768031864600c6241803184aa00c60f98031926600c618380319dce00c63588031854200c670c8031914200c64bb80319c4200c61a4803189fe00c61a1803186f200c678c80319d4a00c671b80319d0200c602f803180d200c602c8031813600c6154803190e600c60888031932a2252008c3b700231d9c008c2a100230194008c39b002314f4008c4b30023081c008c1b10023112c008cae500231484008c0050023011c008c84d0023) (ReplayFast.packedGroup 6 0x2b840c3cad7030f06ec0c3c43b030f06040c3c45f030d064e56d81938eb2064e42581939502064e55a8193801a064e42a8193895a06b20c3c127030f2ad40c3c00d0c7d061604d818582ee06020c1c7db0fad06060448aea82f728140bdcd090c4d026e574809b813605ee1688ae68137022404d416d808a05b6216816d860e05b6101816d96a625da04dcae101372bac04d414795d2051e36282f4828b28ac1414133812e0de2096c1ed03ed02166af8084823709a408dc84f140902ee12d80bb9abe02ee57080bb8176005a08bc2f7022f0b8408bca11023504560028115909a045657481158f6211fa089ca79131502663d68098822303741b4409995d202663d7809992be0262086c7b1021b2ad445340058f62001200bcd67002d000e57280038732000e77b800395d6000e74080039cda000e09b80039d16000e74e80038eb6000e2f48003863e000e78080038d82000e38a800386de000e18e80038ffe000e78880039e12000e78580039436000e278800380060436498810d9ace04366a38d50820f24cc5064103860e040e2bf891e81db041434940e395ce038e21680e3813a0eda00bc931002f005c141400b9abe002e0058ae0816b386405a40c19c42017a05dca050177086413440b5816a02ee10080bb8ffa280a05ace19016b38dc05ac201016b283405ac1b914050216502830880eb01cc1284049837e0122037caeb00df167c0e9401195b600465738011831a0046008806f8e520e72034cad900d302d4034c161028d017e15582d48017351c005c7b9001500160028ae880ab214418e40259abe00966b3802595c2009620a8025850a009600b80259a8e280a005c2830017005c4984005801600160c180058d62001601280058e0200163d5800585420016032800590de0016002805595b6015638380558dea01563588055956a01565708055875a01565758055870201561a48055909a01562748055824601564af80558ed60156112805595ca015601c805587ea01562a0805590b201560fe80558526015619e8055818201560ab805580ee0156043805594c601560078058809f351c6a84025809e009602a80258d62009655a8025801600960c18025909a009628e80258a2e0096012805f914a017e212805f88ca017e32a805f8f56017e281805f8fb6017e0828692804b0014012cadb004b1ac4012c065004b013c012cab5004b009402fc94500bf015402fc51d00bf154402fc84d00bf13a402fc28b00bf2b9c02fcad900bf002c02fc18300bf0d2402fc2a100bf2b8402fc0bf00bf017c034c51700d32514034c55100d32ad4034c18300d30d24034c6b100d32134034c8db00d3257c034c85900d31954034c7ab00d32284034c08700d31d04034c11500d319f4034c1eb00d32654034c21d00d306fc034c1cb00d30b74034c63100d318d4034c44500d31534034c73700d3198c034c07500d3098c2ad405f95ca017e2fd805f8a82017e21c805f9106017e042805f8b9a017e2e4805f83fa017e149805f89da017e232805f84c6017e43f805f937e017e4bc805f80ea017e530805f87ae017e121805f90b2017e353805f849216ca02ac00b00ab0d2402acaeb00ab14ec02ac45700ab145c284404f8016013e007804f86920322015c99d00572654210400b801600ae383802b956a00ae358863e804b29e4012c759004b2ad4012c6b1004b0a84012c84d004b1984012ca67004b1474012c295004b090c012c4e7004b1954012c7ab004b061c3eb400b80de002e55a800b800a002e56d800b8d62002e150800b80ca002e330800b8016009614d8025852a0096575802584ee0432005cd8900173424005c00b004b0014012ccf3004b320c012c13d004b088c012c6db004b01bc012cadb004b1ac4012cab5004b0194012c661004b03ac012c0bb004b040c012ce19004b0c9c012c64d004b2654012c99d004b10bc012c84d004b1f44012c245004b3a94012c069004b2b9c012c307004b062c012cf43004b39b4012c2a1004b0094015c3b500570434015caeb00573bdc015c96d00571474015c7cb005729c4015c4ef00572814015c97300572844015c2890057120c015c02b009f1404027c0ed0c1100ae3b3802b9dce00ae122802b8a2e00ae183802b9e3200ae441802b893a00ae572802b9c5a00ae082802b91aa00ae4a5802b8d2600ae6a3802b9c8a00ae09b802b83fe00ae515802b912a00ae14180e2804b10bc012c0eb004b145c012cae7004b0c1c012c2a1004b00ac012c96d004b064c012c05f004b041c012c4fb004b1404012c025009f07f4027c05500b500ae28b802b95b200ae573802b854200ae575802b88ae00ae181802b89b600ae29d802b8a1200ae25a802b902200ae1a0802b809e00ae03e802b8056044602f8918821b145c086c457021b14ec086c04f0a11041e2588107893a041e27f81078bce0de205dc51701772b6405dc2a101771fcc05dc1450177073405dcae1017702ec083c7ab020f1094083caeb020f115c083c53b020f013c28441038a2e040e0378103956a040e337810395d6040e14d81039dce040e28b810380de040e55a81038d62040e33781039dee040e57581038616040e716810395ca040e68481038016040e002810399e6040e6418103827a040e11181038db6040e0c581039e32040e7a1810380d2))))) (q (q (q (ReplayFast.packedGroup 6 0x11e4ce8047912a011e752804780a2011e5738047860e011e6c4804798d6011e12080479a12011e688804782de011e13c804795b6011e109804799ea011e1918047940a011e4b980479422011e10680478826011e73680479d02011e023805b8b82016e77b805b84aa06ca028c08b00a325b4028c4630269013600d804d8f620136145804d95ce0136209804d9d020136736804d956a013656b804d841a01366c4804d98d60136120804d9a120136688804d82de013613c804d95b60136109804d99ea0136191804d940a01364b9804d9422013670c804d85120136241804d8de60136001804d9c5a01364a5804d80860136358804d909a013626c804d9906013656c804d9dce0136572804d857a0136046804d9c420136745804d9c6e013674e804d821601362f9804d854a013619a804d8bd2013655a804d80860136773804d9e86013678c804d903e0136775804d9d4a1b02023cad7008f2134023c67d008f10bc0a4401b956a006e001801b95ca006e56b801b808e006e026801b803601461b380518006014656b80518d62014642680518f4601460eb80518002014610280518f56014632a8026809b2b84026c36b009b08ec026c23d009b003c127404795ce1842013c7db0d25006e56b801b8036009e57380278006009e0538ae480372ad400dc413003731ac00dc2410037342400dcd11003705bc00dc27900372b6c00dc213003733d400dc3230037281400dc973003709bc00dc6db0037362400dca1100370cac00dce1900370a2400dc003003738b400dc52100372b5c00dc6b10037213400dce810037009c00dce6d0037120c00dc6f300373c6400dcea50037003c00dc1510037016400dcef700372b8400dc2bd0037136400dce210037060400dcad90037320c00dce3700373a2c00dc10b00373a7400dc2a500371d6c00dc6c100370cdc00dc32d00373c0400dc7150037351c00dcd5d0037062c00dca03003738b400dcae500372b8400dc5fd00373a0400dc0070037080400dc21f00371af400d40278006009e572802795ae1842011c10110f1004e2f28013900a004e56d801395ae004e24b80138bca004e10780138cb6004e3bb8013808e009a001c54100072b5c001c6b1000731ac001c24100072134001cd8900073a04001cd0900073444001c16f000720c4001cae7000739b4001c4130007072c001cf4300072ad4001c7b1000711fc001c2a100073c64001c51d00070a6c001c55100073b9c001c00300272ad4009c8a500271194198400395c2000e6af800385ee000e17080039422000e70c80039106000e19d80038616000e144800388ca000e22b800388c6000e1b080038906000e53080039dee000e3798003951e000e00180138e7e004e01c80138026008e011804d93de01361cb804d867a01361ce804d816e0136077804d9a8e0136752804d82ae0136059804d9aa2013603b804d8afa01366b3804d8c060136498804d859a0142011c3070047145c011c05b0047077c011c6f910b1000e418800395ce000e19d80039c32000e77380038826000e63580038482000e68480039a22000e0b780038186000e02680038116000e75280038046000e36880039142000e49680039c5e000e4a58002809b1504026cad9009b018c026c439009b0b3c026c1fd009b112c026c313009b013420441cb88be072e2a08330837f3a040dfc6d3037f06e474541bd9d0206f637e81bd8de606f674581bd882606f673580c083730ad40dcc38b0591014606080518ffe01420d9c2b3036706040d9c48305d1069e0a281a7909e09b20b9cd5f02e738b40b9cae502e73a040b9c08502e7280c0b9ce2102e708040b9ce3702e70b240b9ce8b0da5042e6ae810b95c2042e716810b95ca042e0858173941a05ce0ad82d281df02dc077c4110b2102ce57480b3850202ce2b880b382e602ce4d4854e80532b94014c029115502ae242880a80bb2b5c02ec42d00bb2b6402ec2cf00bb02fc02ec01500bb09cc02ecaeb00bb167c02ec1af00bb14dc02ec4c700bb204402ec0b300bb08d402ec39d00bb0174055c0ef01571284055c1cf01570284055c43d0157069c055c0ab1375069e57581a7876a069e04581a787e6069e22d8324832f11a41ad40b395b202ce16780b384e602ce0cb80b3817e02ce57580b38b3e02ce57280b38166069e1ac81a784a2069e0d381b3902206ce18d825883632ba40d8c6b102b9069639e81a58ce6069615081a48217388c085ce37021506b63ad81ad8bd206b607b881e83272b6c0c9c75103d103de152892681eb1f2c07ac0f501ef03dc0f4418795d6061e533818788ae061e2bd8352830b1fec13241819c320302021ca95008505be342825a80cb01940b7c16f030308ec0c0c23d049d05be574816e81c7038c127416f95c205be044816f95d6044a019c27f00670ccc019c3370065026e684809b98da026e56b809b8646026e4f0809b9406026e2f8809b82de1aca00eca81003b390c00ec01d01370d34104406580ca2ba200ec885003b007404dce43013724bc04dc34f0137197404dc80503c1019604d806580ca0606418818195ca06065b981818d7e060655a837480cb2b5c032cad900cb0614032cae100cb026c032c83100cb2b94032c18100cb01940c3c911030f06ec0c3c1b1030f10ec0c3c193030f01940c3c185030f) (ReplayFast.packedGroup 6 0x3b9c017c449005f0954017cf19036500a66af8029810a00a66a380299c4200a60b98029940600a61008029854a00a678c81a880372b6400dc6a300372b8400dc59f003706bc00dc0390037066c00dc02d0037178400dc0bd0037034400dc251003711bc00dc7d30037034c00dc4c100370de401d40138006004e57580138606004e56d801395ae004e29d80138f62004e426801388fe004e1508013897e004e55a80138d62004e18b80138676004e03180138872004e0f18013871e004e5708013867a004e26c801380d2004e175801380fa004e1bf8013925a004e0408ae680132bac004c52102a1001e297826a80072b5c001c6b100072134001cd890007000c003cae5000f006c003cf43000f2ad4003c7b1000f11fc003c28b000f0764003c005000f2b9c003c00700131874004c44300133c64004c51d00130a6c004c551001329d4004ca710013145c004c307001300bc004c76700130024009c76700271ec4009cab500271474009c6b100272134009c8a500271094009c46500271eac009c50300271f6c07640098012004e57380138826004e74080139cda004e63580138482004e13780139a12004e688801382de004e13c80138db6004e5728013956a004e70c8013864e004e17b80139422004e14480138906004e3798013860e004e28b80139dce004e56b80139c5a004e3588013909a004e75280138da2004e014801395ae004e3588013956a004e3d88013859a004e217801395ce004e18380138a2e004e70c80139cda004e1508013909a004e74080138f12004e009804d836e01361bd804d847e013610e804d8df601362e0804d9dee01360268055869201564af80558962015613b8608809b2b5c026c2cd009b2654026cea5009b2b84026c0bf009b3b9c026cc6b009b0904026cd09009b3444026c16f009b104c026c63f009b03ac026c9b1009b059c026c9cb009b2254026c39d009b045c026c829009b13ec1144029808e00a637d802985ae07aa004cad9001326cc004c00900531cfc014c2d700530684014c1eb00531e5c014c6ef00530e4c014c7ab12bd001e00d80078f62001e145800795ce001e20980079d02001e00180079cda001e6c4800798d6001e12080079a12001e688800782de001e13c800795b6001e109800799ea001e1918007940a001e4b980079422001e0038029810a00a60c080299d1600a674e8029956a00a61068029856600a624180298de600a66af80299e8600a671680299c3200a671080299c6e00a614d80299c3200a656d8029842600a6716802995ca00a66c480299d0200a677380298be600a6014804d854a013619a804d8bd2013655a804d9dce0136752804d8d820136775804d9e32207a023cc6b008f33cc023c323008f357c023ce19008f2b9c023c413008f39b4023ce2d008f2b94023cad7008f3a04023cc83008f02ec023c181008f3884023ce8b008f38dc023ce9d008f03540d6402f818a021a014c12b0053351c5014013876a004e1d88013859a004e4b68013885e012a003cad7000f006c003cadb000f1ec4003c28b000f2b9c003cab5000f010c003c047000f0c1c003c055000f095c003c051000f3a04003c003000f2b94003ce2d000f006c003cf43000f2ad4003cad7000f1ec4003c28b000f31ac003cd09000f33d4003c323000f3624003c241000f3444003c16f000f09e4003cadb000f084c003ca05000f25cc003ca11000f010c003c6b1000f2134003c4d9000f2b64003c047000f3864003cae7000f104c003ce6d000f0834003c289000f120c003c6f3000f1464003c94b000f001c009c05500273a94009c8cb002702fc009cc8300272a54009c47f00270014009c2a10027004c014cae70053104c014ce81005339b4014c20d00530a24014c48300531bcc014c76700532b6c014c6b1005314f4014c5bd005302bc014c39d0053099c014c835005322c4014c71700532794014c9ed0053192c014cf0b00533bdc014c3890099004e014801395ae004e32d80139146004e2088013906a004e38b801395ca004e0178013802601de3cc8077845a0d52014c05b00533bdc014c59f00530b2c01440079c32001e56b80078d62001e4268007956a001e26c80079906001e56c80078086001e77380078bfa001e3d880078516001e57380078826001e73680079a12001e7a180079c5a001e572800798d6001e6c480079aba001e15e8007811a001e71080079d16001e71b80079d3a001e08580078be6001e1528007866a001e2f480079e32001e40f80079dd6001e13f80078d7a001e6a3800680b73c6402dcae700b7104c02dce6d00b7362402dc24100b7342402dcd1100b705bc02dc27900b72b6c02dc21300b733d402dc32300b7281402dc97300b7284402dc28900b7120c02dc6f300b73b9c02dce2d00b72b9402dc04d00b706cc02dc15b00f1015632a8055956a01563d88424809b3c64026cee7009b2b9c026c413009b39b4026c94b009b04dc026ce8b009b3a74026c5f3009b1c44026cea500a9011e56b80478036011e3d880478d62011e426804788fe011e02680478fda011e3d580478fbe011e55a804783b2011e26c80478e4a011e145804795ce011e56d80478086011e183804795b2011e773804790e2011e15080479e86011e212804784ae011e0bf80478cfa011e78c8047932a)) (q (ReplayFast.packedGroup 6 0xb5c3a1406395c2018e54a8063901e018e5738063846e018e56d8063808a018e4be8063860e018e216806387be018e04e806386f2241a004caeb001314bc004cae10013003c004c00300130024031c51700c72ba4013c84b004f2a54013c7b1004f203c013c443004f2b9c013c42d004f0c1c013c8a5004f1474013c76f004f1094013c7cb004f1194013c503004f1b14013c767004f2454013c105004f009c18c40099b120026641800983de002667a8009827a002613c80098346002650880098442002657580098a5e00265708009801e00260218009800600266a380099aa2002615e80098566002656d8009808a002610980099dce002654a80098bfa00266ae80098f6200267408009901e0026018800995ce00267368009940600262098009890600264ad80098de60026711800980be002674580099d3a00262f980098012018e3d8806395d6018e54a80638a5e018e0078063901e018e57380638006018e280890680131ec4004caeb00132a54004c52f0013003c004c80f001317f4004c00f00133d0c004c52f00133624004ce810013220c004cea50011005e28b8017860e005e190801680ab20c402acae500ab15a402ac0d700ab0d2402ac5170a11013618c804d8cb201360c182c2808f069c498403b8f4600ee43780fa806f14bc1254031990600c6684818a80332b6400cc2cf003100be21a813280573c64090401995ce00661d9801995b2006656d80198a3200660b480198afe006604780198122006601b801985fe00661b88019803200ae107802b84e600ae07f80f48053025c014c42d00530de4014c2f30499006e1bc8202802f1d141b5400380062ba2009c24100273444009c16f0027189c009c11b002d002657380098826002673680099dee0026575800992b60026711800980be002674580099d3a00263ad8009821e002615280098d82002678c831e80072b5c001c84d0007000c004caeb00132ad4004c7b1001311fc004c2a10013115c004c029001331ac004c24100132b5c004cd0900133444004c16f00131ec4004c00300132bac004cab500130024009c6b10027115c009cf1900272134009c47f00270a84009c1d9002714ec009cd8900273a04009c01300373d0c00dc3030037006c015cae7005739b4015c413005700bc015c01300570024015cab500571ec4015c44300572b5c015c6b100572134015c47f005700ac018ca7900630a54018ca6700631fac3d5402b95ae00ae358802b909a00ae55a802b8f6200ae23f802b90e200ae392802b800600ae575802b801200ae0ec802b802600ae00d802b95ce00ae209802b9cda00ae181802b9e8600ae635802b848200ae137802b9a1200ae688802b82de00ae13c802b8db600ae22b802b9e3200ae77c802b9b1200ae740802b9dce00ae224802b910600ae716802b9d4a00ae166802b933a00ae01580319c3200c61238031864e00c64e580318dda00c624180318de600c636880318e2200c618e80319e2200c678080318bd200c63ad80319d3a00c67458031826e00c64a58031942200c66a389da805f2b84017cd5f005f1e74017c2f7005f0b84017c1e3005f167c017c1af005f351c017ca11005f16a4017c353005f0c54017c073005f3544017c453005f01b4017c031005f359c017cea5005f0b34017c931005f10bc017c2b3005f021c017c039005f120c017c2a3005f0d94017c6f3005f1e1c017cee7005f1b44023402995b200a6351802995c200a62cf802981a200a601c82e680372b5c00dc9990037197c00dc13f0161004e001801395d6004e00780888013000c004caeb001314ec004cad700132134004cadb00131484004cab500131ec4004c47f00130a84004c4bf0013006c004cad70013000c004cadb00130024009cf4300273624009cc6b00270904009c26f002733d4009c25b002709e4009c6db00273864009c3270027084c009cd0900270c8c009ca05002725cc009ca1100270a24009caeb002714ec009c7b100272134009c47f00270a84009c4bf00272ad4009c6b100273a04009c303002716f4009c85b0027004c014ce2d0053252c014cea500530574014ce6d0053120c014c6f3005300a4017cadb005f2b5c017c003005f2bac017c53b005f1ec4017c84d005f11fc017c2a1005f12fc017c5bd005f216c017ce81005f3624017cc6b005f0904017c26f005f33d4017c25b005f09e4017c6db005f3864017c327005f084c017cd09005f0c8c017ca05005f25cc017ca11005f0a24017c6b1005f0574017ce6d005f120c017c6f3005f2ad4017cae7005f0694017cea5005f004c017ce2d005f0c0c017c009005f3be4017c02f00771ec401dcab500772b6c01dc009007729e401dcf1900772b9c01dcf4300772bac01dc53b0077213401dc47f00770a8401dc4bf00771ac401dc457007723f401dc341007700ec026c1ab009b0b34026c281009b0bec026c4e1009b2764026c7dd009b1234026c1f50fad00ee736803b90b600ee426803b9d0200ee12a803b9c4200ee060803b9c6e00ee745803b9d3a00ee0d4803b854a00ee506803b9c8600ee442803b869a00ee41a816a805f2ad4017ce81005f3624017cc6b005f0904017c26f005f33d4017c25b005f09e4017c6db005f0c9c017cd09005f0c8c017ca05005f25cc017ca11005f39b4017cf43005f) (q (ReplayFast.packedGroup 6 0x18e6c480639906018e0f7806395c2018e00e80638a5e018e68480639a22018e194806384f2018e0d180639422018e0b18063801e018e7a180638826018e73680639d02018e77380638892018e28b8063804e018e6a380639df2018e6a88063857a018e75280639e3206ca026c009009b115c026c04d00c714ec261404d803a0136425804d95c201360268063806a2ba2026c00f009b14bc026ca7b009b0074026cae1009b1ec4026c78d009b018c026c6a1009b273c026c04d15d1018e6c480639906018e0f780638a5e018e68480639a22018e194806384f2018e0d180639422018e00780638006018e56c8063870e018e77c80638012018e41d806382c6018e7a180639062018e6ae80639dce018e224806380c6019e001806795b2019e1c38067801e019e29780678012019e22480679dce019e6c480679906019e0f78067803a019e68480679a22019e194806784f2019e0d180679422019e77c80679076019e0b180679e86019e41880679c5a019e57280679aba019e10980679d4a019e0d8806798da019e367806782f6019e15e80678566019e0f980679e32019e70c80679c42019e15f8067837a019e36880678e22019e18e80679e22019e78080678bd2019e3ad8067837e019e6a380b480c733cc031cea500c706c4031cc6d00c73c64031c26900c70af4031c2b3009501363ac804d90960136221804d90720136267804c809738b4025c1f300972b94025ce1900973884025c2bf009738dc025c1bd00970354025c6d1009706fc160401d803a012e025800880bf14ec02fc4570985012e56d804b8a3219ba00ecadb003b002400ec53b003b14bc00ec01d00670b5c019c45706a100766c4801d99ea007644c801d9906007609e801d84f200760d1801d94220076110801d95b60076109801d8a5e0076018801d940a007615e801d8566007600e80339cda00ce24180339d0200ce5738033882600ce3798033801e00ce7a180338066012e004804b8a76012e570804b8bfa012e6ae804b88ae012e6a3804b9406012e4ad804b9c46012e02f804b9d16012e74e804b9d4a012e78c804b8662012e0d4804b821e0a9200ec7b1003b002400ec52f003b000c00ecad9003b115c00ec00f003b362400eccf5003b226400ecc83003b04f400ec279003b068c00eca11003b088400ecadb003b084c00ec031003b281400ec2bd003b0acc00ec303003b011400ecf43003b00cc00ecef9003b14ec00ecae1003b17f400ecd5d003b3a0400ec449003b351c00eca03003b256c00ece23003b0aac00ec2bf003b3a9400ecf19003b0cc400ec351003b38b400ec10f003b06fc00ec1b9003b1d6c00ece8b003b1bf400ec1a9003b0cdc00ec21f003b1c4400ec31d003b3c4400ecf01003b17a400ecee7003b0074025ce1913ad00ce019804b95b6012e290804b8cde0022019c52f0067003c019c0330097018c574403395c200ce004803395b600ce1c3803395ce00ce20980339d0200ce73680339b1200ce67a8033913200ce00880339a8e00ce0be8033834600ce5088033833e00ce6418033827a00ce0278033857a00ce1598033890600ce379803388ae00ce7738033801e00ce7a180338a5e00ce10980338a7600ce2fe80339aba00ce0188033940600ce752803392b600ce36880339c4600ce02f80339d1600ce74e80338eb600ce2f480339e3200ce1988033903e00ce08780f6802314bc008c00f0085002657080098066002600480119096004601a8ae88013012c004cadb0013000c004c52100130024008c06700230644008cae700230ecc008406795d2019e019806795d6019e55a806280972bac025c83100972b94025c03300972ba4025c6bf00972ad4025c063009726cc1ba4033801200ce570803395d600ce54a80338f6200ce001803395d200ce55a80338066012e221804b9096012e28b804b804e012e006804b88be012e18c804b83e2012e3ae804b8002012e0af804b8246012e02580678cb2019e16180678fb6223a025cae700970d9c025c30700971dbc025c3b30097054c025c7cb00971f6c48a4033800600ce575803395c200ce54a803395d200ce55a803395b600ce019804b95ce012e216804b808a012e3d8804b861e012e183804b8ede012e397804b8f96012e19f804b813a012a008cae7002310b4008c01101c500ce6c48033990600ce0f7803399ea00ce09e803384f200ce0d18033942200ce0018033833e00ce56d8033842600ce004803395b200ce5748033956a00ce3d88033806200ce5028033857a00ce15980338a4200ce570803395d600ce54a80338bfa00ce6ae803394f600ce30a8033831200ce232803386c600ce78c8033906200ce39280339a8e00ce09380338a1600ce0b4803395ca00ce7168033940600ce70c80338c9a00ce17e803381be00ce3618033890200ce0f9803392b600ce7108033932e00ce1a580339a1200ce04d8033912a00ce0878033857e00ce721803389d600ce0df8033837a00ce77b803395ae00ce56c8033907600ce641803398da00ce7408033872200ce42d803385ca00ce19a80339d4a00ca004caeb001314bc004c00f00130024033cae900c72b84031c51700c72a54031c7b100c7000c031c80f00c7009c031c06700c72b9c031cadb00c70ac4031c42d00c70114031c97d00c7018c034c08b00d3) (ReplayFast.packedGroup 6 0x1274008cc6d00230f1402d400b95ce002e735800b8302002e008800b801e002e7a1800b9e32002e0d9800b80161392008c05f0001002e3fc8106800f001c005cab515d1001e003800b938e002e000800b809a002e007897e800f001c005cab515d1001e003800b9096002e004800b8002002e0d7800b8f62002e001800b8016004657380118a2e00462168011860e00465748011832a0046573801188ae004629d8011805a00464b6801181f21f2a005c00100171ec4005cae900170a2c005c00f0099001e000800795b6001e003800b8012002e000800b8f62002e001800b8016004629d8011835e0046008801d804a007656c801d95d2007635f801d95ce0076216801d95b60076022801d91fa007600e80278326009e3a880278562009e3b2822e804b2b9c012c307004b10b4012cadb004b05a4012c2cf004b0374012c051004b1fec012c07f04a100761a4801d95d2007635f801d95b6007628c801d88ae00765ad801d876a00763e2801d92da00760b2801d95ca00760da801d868e007615d801d816e024a008c4570023167c008c311002313441ca400b95b6002e000800b84d6002e3d8800b801e002e1458ae880030004005cab515d10006000800b80160046573801195d6004600e829a8003002c000cae700030004008caeb0023000c008c01d0023145c008c42d00231ec4008c2d700231474008c96d00230ebc008c09d00230284008c0e91245002e000800b95d6002e3b8800b801e002e16b80c880032ba4000c0110003212c000c0090003000c000c58900032b64000caeb00031ec4000cab50003110c000c00b0003044c000c04300030034000c001004b00bc012c123004b00f4573400b8022002e55a800b8f62002e221800b8012002e001800b8b12002e572800b95b2002e05f800b859e002e575800b80b2002e209800b9d02002e55a800b8f62002e014800b99e6002e018800b8022002e641800b83de002e001800b8032002e194800b8a2e002e575800b803a002e013800b85ee002e145800b809e002e012800b8012002e2c4800b9cda002e6c4800b801600ae0c0802b9d1600ae74e802b9d4a00ae3ad802b833e00ae159802b890600ae379802b9dce00ae2f9802b9a8e00ae6af802b9e8600ae716802b95ca00ae77b802b9c3200ae710802b816a00aa02ccae700b30a2c02cc18f00b3003c02cc00d00b3000402cc45f00b304a402cc31900b3048c02cc63f00b3130c02cc2af00b30b0c02cc35900b307e402cc7ed0c01010e55a829a805f000c017c009005f003c017c111005f00bc06c401d803a0022014c00300532ad4014c7b100530024014caeb00530074014c28b00530c1c014cad900530374014c051005310b4014c51700531474014c96d00530ebc014c0e700530274014c60900531274014c967005304d4014c0f100530de4014c7790053015c014c3e70375007600780588033320c00cc1ef00333424688401195d200465758011805200460048011800600462c4801195ca004656c8011817e004616780118f62004655a8011856e0046008801995ce00660bb80198e4e006621a8019801e00660068019859a006638b801995b2006606e801986b6006656d8019808a00660b4801988be00660948019803a18fa008caeb002300a4008c9c700231ec4008ca7900232ad4008c2810023104c008cc83002307bc008ccf5002304f4008c27900232b6c008c213002300c4008ca05002325cc008c26f00231b6c008cd8900232844008c32b00230024008c00300231624008ce2d00232b94008cef700233a04008c16900233a94008c42d00230064008cd4700231fec008ce6d00230044021c145008724cc021c18100873d0c021c04300c70acc031c1f300c70bbc031ce8b00c7357c031c6f300c73a74031ca0300c71d6c031c33700c73864031ce2100c70804031c2a500c71b04031cf19063d00a6574802995b600a60018029808a00a656c802981ba00a60b48029801200a62c4802995ca00a605f8029859e00a657580298f6200a655a80298052018e6c480639906018e0f7806399ea018e09e806384f2018e00180639a8e018e4ed80639422018e0cf806395b6018e10980638012018e6a88063956a018e3d880638062018e0a2806395b2018e06e80638a32018e7738063859e018e77b806395d6018e74080638826018e2168063860e018e00c80639cda018e00880639e86018e752806380a2018e03180678ff6019e56d80679e12019e45680678e52019e1398067841e019e24580f480c73c640d9402995ce00a653d8029851600a60c78029831200a61c3802988d200a60cb802988be00a61668029825200a638b802981e6007621d801d853a007606d801d83f6028a00cc00300332b6400cc0dd0033002400cc7b100330a2c00cc4690051004656d801195b200462348011812e0062004cae100130074004c84b00130024008c03515d1002600480118022013629d804d88ae130a008cae900232b64008c52f0023018c008ca7900230074008c75900232b84008c011009b0254026c00f009b1ec4026ca67009b15ec026c04d00cf2b9c033c01d00cf212c033c00900cf14ec033cae100cf1ec4033c00300cf115c033c81100cf148c033c59b00cf2024033c7dd00cf073c033c06b0631018e0018063809a018e57380638012)))) (q (q (ReplayFast.packedGroup 6 0x1ec00b400980020026574800995b200264d780098012006601d8019822a019200bc2a1019900560008015821a2ba2009c3490171004611385d2801738b4005cae50017351c05a400995b2002635f81da800f2b84003cd5d000f17f4178400395ca000e329800397360d52000c0010007115c001c001000714ec001c4c300070004001c45700070044001cae70007002c001c0090007001c001c001000706bc001c59f000714ec001c0030027190c009c0170027004c00aca79002b1d6400ac095004d004e00480138002004e2cf8013835e004e00380138a6e004e29d80139022004e307801395ca004e1a980138006004e56c801386e6004e0098015990600560f7801580060056574801580320056194801584f2005600080158a7600560038015902200560048015835e00562cf801586a6005656c801586e600560b880158892005677380158c1e005657280158d060056008801595ce005620980159cda005600780159e8600563d880158016005655a80159d4a005677c80159b120056740801587ca00561f98015837600560cc801580ae0056070801584ca00562298015859a005678c80159a8e005605080159a1200564ed80159aa200564f580159422005600a802398da008e30180238db2008a009cad900270044009cae700271ec4009c00b0027212c009c00900272ba4009cab500270654009c00700270004009c1af0027167c009c53b0027000c009c01300530384014c433005316a40c2402795b2009e1a980279096009e38480278b52009e1ce802784a200964f582a2802f002400bc007002f2ba400bcab5002f002c00bc84b002f000400bc7b1002d008e2a8828e802b320c00acd89002b05e400ac627002b011c0d9401395b2004e05f801395ce004e13a8013802a004e0a180138ff6004e20880138142004e218838c8023003c008c00b00232ba4008cab500231ec4008c44300230e84008c0110027004c011c7b100470004011cae900472ad4011c4570047002c011c84b0047001c011c0170011004e00380138f62004e00480138002004e0d7801394f6004e5748013956a004e00780138a76004e0c380138006004e22b80139022004e0b880138892004e77380138016004e418801395ca004e308801398da004e12080139e32004e2cf80138d06004e40780139e86004e4258013832a004e75280139df2004e6c4801395b2004e64180138032004e0bc8013817e004e1b980138652004e28b80138a12004e011801387e6004e0dd80138332004e02b801381c2004e0e480138632004e3f780139a12004e6af801385ee004e43c8013802600965088025820200961598025809600963c3859a80470d24011c00900472b64011c0bf00470004011c53b00471ec4011cae900472ad4011c4570047001c011c00b004720c4011cae500471844011cc6d0047167c011ca7b0047212c011c195004706bc011c023004b0d24012c009004b002c012cae9004b2ad4012c7b1004b0004012c457004b2b64012c831004b2b94012c611004b212c012c195004b001c012c1af004b167c012c53b004b0074012c0e1004b0594012c9c90629008e7358023804600960708025853e009618c8025819e00963f7802580e60c52011c2410047320c011c00300472ba4011c01900470ca4011c27900470024011cab5004705e4011c00100471124011c7b10047002c011c84b00470654011cea50047001c011cef90047167c011cd8900473a04011c27500471fe4011c9cd0047351c011c9db00473544011ca11004706cc011c931004709b4011cd67004733cc011cd5f00471fbc011c06100471e1c317401d93be017200bc59f002f065400bc035002f00e41b640118eb2004642589f28017002c008cab515d1002e00580118002004656d80118a7600ca005c0110017002c00bc001002f2b6400bc017003b0e8c00eca79065d005e00080178112004600780118002004629d801195b6004656c80118012004616780118b7a004600180118f62004605f80118016004653c8011800e00460d780118b3e00464bf801194ce00460c38011815600464ec8011874a00462cd801180c2008a005c00b00232ad4574400b95d2002e003800b8012002e037800b95ca002e56d800b8a32002e000800b88ae002e29d800b8016004635f80119366150a005c00700170024005c06f001738b4005c001001714ec005c45700172044005c44900173b9c005ccf500172264005c26f00172b6c005c21300173be4005cd8900173a04005cc83001700c4005c13d00172814005c279001725cc005cea500171b6c005ca1100170cac005ce1900170a24005c94b0017351c005c14500173884005c2bf001738dc005c00b0023000c008cad900232b6c008c04500233864008cd89002333d4008c8990023320c008c13d002309e4008c21300231ec4008c03100232814008c97300232844008c26f00231b6c008c32b0023001c008c00900230004008c59f0023115c008c523002314ec008c811002302fc008cea500230b3c008c06f00232b94008c51900231124008c46d00233be4008ce810023005c008c20300230c1c008c42d00233d0c008c349002325dc008c3cb002302a4008c39d00230284008c9eb00230ebc008c8910023166c008c11900230414008c9830023033c008c0fd0023) (ReplayFast.packedGroup 6 0x14642a1400995d6002622b80098012002e003800b823a2b6a004c7b100132ba4004c0010013001c004cad900132bac004cadb00132b9c004cae5001326b4004c42d0013002c004c53b00131464004c0130013002400ac03f002b083c00ac155002b015c00ac1e5002b234400ac8c7002b063400ac125002b027400d400995d2002656c8009956a00260008009935a002629d8009800e002656d80098012005628c8015802600565738015885a00563d88015802a00663588542802b08c400ac519002b14ec00ac001002b007c00ac19d002b154400ac27b002b1fa4013401381c2150a005caeb0017001c005cadb001714640a8400795d2001e00080078f62001e0118007800e002e2a08330800f0004003c00700172ba4005c0090017002c572400795d6001e22b8007800e004e28b801395d6004e29d801395d2004e0008013935e004e35f8542800f1ec4003cae9000f0004003c009000f001c009c00b00272b94009c02300270cec009c51700271504284400b95ce002e55a800b8f62002e4b6800b860e002e216800b84c2002e011800b8a2e002e016800b8686002e491800b81421f2a003caeb000f0024003cae7000f0c1c003c42d000f2b64003c7b1000f2ba4003c001000f2ad4003c84b000f008c003c53b000f001c005c195001706bc005c00b00270cec009c11f002705d4009c14f00270054009c239002709c4054400b95d6002e003800b835e002e3d8800b95d2002e55a800b9096002e0ca800b8a76002e28b800b8002002e011800b95b2002e573800b95ca002e4d6800b8a86002e285800b82a2002e284800b8d62002e070800b8692002e00580138aa2004e2cf8013804e004e321801389a6004e1b9801c80172ba4005c0e100171ac4005c1af00171ec4005cab50017212c005c195001714ec005c0090017145c005c0010017008c005cae700170c1c005c42d00172b64005c4a500171344005c82900170dcc005cae7001716a4005c22f0017004c005c0f900171284005c6cb00170f5c005c13b001704bc005c0ad104d001e57580078a76001e00480078a2e001e57480078002001e3d880078046001e6c480078892001e77c800795ce001e1838007833e001e21680079c32001e641800783de001e56c80079076001e55a80079096001e73680079dce001e57080079aba001e13d8007894a001e6848007899a001e01980078542001e10b800788fe001e78c80078662001e285800782a2001e63680079d4a001e00c80078d9e001e171800784f2001e4b98007800e002e1a2800b8512002e060800b9c42002e241800b801600a673a8029805200ae0158031810600c60188035825e0102019caeb00672ba4019c00100671ec4019c0230067145c019c53b006700cc01ac33b0a1100ce56c8033801200ce575803395ce00ce183803395d200ce00080338f6200ce01180338a2e00ce55a803395c200ce13d8033894a00ce2688033905200ce1b98033952e00ce29d8033885a00ce425803395ca00ce4d680338a8600ce0a8803381c200ce5338033826200ce02b803381f2021a016cab5005b1b140164031902220f2017c147005f18fc016c00d03b900ae56c802b87f600ae1fb802b87f200ae291802b9022285a00cc13d0033213c00c4029805e00a674380298da200a601680298e2200a63ad8029805600a64b0802981ca00a678880298b7200a2017ce8b0df900b67458e9e80573d0c2e740299e861b32013c51d030d008629e8020804b040c573402388be0a3200cc2df141d005e54b8754802b1afc00ac0e10bed002657480098002002600a800995d6002629d80098012005e00b8019819600663d8801994f2006655a801995c20066131801994c600663508019835e00662cf8019859e00663218019939e00662678019830e00661a180198172006656d8019909600663ac801980260066570801980da00660398024802f003c00bc015002f022457540138b52004e384825080130054004caeb001314ec004cae900130004004cad900131afc004c0130013005c004c01300130b1c004c01500132bac004c46b0013004c004cadb0013002400cc60f15c1005e06580178f62005e53c8017956a005e570801784c6005e2cf8017835e005e08e80178fea005e0c3801795b6005e1c18017805a005e0e1801880272ba4009cad900271afc009c01500272bac009c53b00270004009c02300270004009cae900272b64009c6bf00270054009caeb002711ac009c0170027004c013c521004f00dc36f40238196008e3d8802394f2008e55a80238dbe008e570802384c6008e2cf80238026008e0d780238a66008e56d8023830e008e1c18023845e008e0168023814a006612880198d1200e200bcadb002f002400bcae1002f005400bcaeb002f11ac00bcad9002f14ec00bc01700332b9c00cc0550111005e00a801795d6005e29d801788d6005e0d780178b2a005e1a98017852e005e56d80178012005e572801795d2005e56c80178d7e005e0008017935e005e2168017802e00663bd8019811200661d58019813200662b4801980aa00664af8019870600663d2801980e200661178019805a00663b380198aba00662b58019814a006603a83dc802f2b6c00bc84b002f2ba400bcad9002f1afc00bcaeb002f14ec00bc089002f15a400bc423002f)) (q (ReplayFast.packedGroup 5 0x2653a80098a2e002618380098342002600280098a1200262ad8009893a00260f580098e82002600c80098a7a002629d800982c200260828009843a00264ca8009800600260048029821200a639b802984a600a648180298e7600a609680298b4a00a610a814c804f0034013cae5004f0004013c9ad018d008e5718023802e008e56e802395c6008e00f8023801a008e572802388be008e0008023935a008e09480238a2e008e00a8023916e008e11385d2802f000400bcab5002f1ec400b401f95ae0452006c01f001b003456e401f8002007e571801f8f62007e56e801f9106007e1318ae8800f2b8c003c00715b9006e3b4801b84c2006a00ec2610701006e3db81dc80130004004cae5001326b4004c015001322dc004cad700130704004c009003719544af4019956a006656b80198d620b32000cadf00032b74000c00115c5002602480098ca600260e28008802f098c00bc3430eb9005600b801580a600565758015802a2b7200bc01700332bac00ccad70033052c00cc5170033115c00ccae5003312d400cc3490033142400cc53b15b9005e56e801795c6005e0008ade802b14ec00ac4570985004e228801385b6004e4e8825e801b0cec006c517001b15041d4400b8a5e1842004c1c706f5001e00380098012002e574800b80160036007800d88be0036094800d8002003609c800880170e84005cab500171194005c77100172bac005c51700170b5c005c53b0a11002600380098012002e4188ae480132ba4004c00700130024005c00b001b2ad43b8400b800e002e005800d870e0022005c00100172ba4005c009001726b4005c45f001704a4005c00b001b003431f400b956a2ba2004c00100132ba4004c00700132b64004caeb0013115c004c0170013002c004cab5001314ec004c51700131ec4004c013001329ec004c59f001306bc004c02700131d54004c4550013190c004c4d300130dcc004400b95d6002e28b800b95b2002e00a800b802e002e06e800b813e002e19f800a802b005c00ac007002b000400ac517002b2bac00ac457002b14ec00acae9002b2b6400ac01500330a5c00cc3a70033134c00cc4d100330dcc00cc0130011005e5758017800e005e00080178a2e005e574801795c2005e0a8801480272ba4009c001002726b40094015956a005a005c0bf05f100261fe8198800f001c004cadb00132b9c004c16d00132ba4004cae70013001c004cadb00132b94004c00b0013002400ac001002b26b400acab5002b0984017400b8692080a004caeb0013115c004cae900130004004c009001726bc005c6bf00172bac005c00700172b6c005c53b0017) (q (ReplayFast.packedGroup 4 0x2b8a002c00d000b2b94002c001000b26b4002c003000b2b9c002cad7000b2664002c35f000b0ddc064400395ae000e00180058d622b8a001c003000b1484002c00d000b2b94002c001000b26b4002c015000b0014004c05300130024005c00f0009002600d800984be0026130800986860026232800993a200264e3800990b200263da8009836e0026183800992da00264908009811612c2002c009000b0034002c003000b2b8c002cadd000b007c002c5210009002600b8ae2800b2b94002c001000b26b4002c015000b22dc002c45f000b04a400840038006001656b80058d622b8a001cae300070034001cae500072b5c001c0230007002c001c0230007014c001cadb00072b74001cae300072b5c001c85f00070034001cae500070004001c9ad00070054001c8b700070024001c0230007014c001cadb00072b74001cae300072b5c001c85f00070034001cae500070004001c9ad00070054001c8b70007009c001c34900072324001c8cb00070504001c12300071f8c001c77b00071954001c15900070c64001c23300070014001c51700070684001c0210007000c009c27d00270ecc012400984be00265498009821a00263d8800989d200261a1800988ca002600e800994ce0026119800988fe002600980098caa00260ac80098aa2) (ReplayFast.packedGroup 1 0xadf0003001c000cae900032b5c000c00100071ac457140018002000e001800595ce0016006800595ca001600a8005800a002600d8009956a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040000041000000040000000000000000820048020000410040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040000041000000040000000000000000820048020000410040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040000041000000040000000000000000820048020000410040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 58, 77, 87, 90, 101, 107, 174, 204, 210, 234, 243] 0x8040000041000000040000000000000000820048020000410040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j3.mp hpred)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
